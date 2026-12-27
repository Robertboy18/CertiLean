/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Certify.StringCall
public import CertiLean.Contract.IP
public import CertiLean.Contract.IntOfNat
public import CertiLean.Tactic.Certify.Fresh.Foreign
public import CertiLean.Tactic.Certify.PayloadTie

/-!
# Relating source and target address conversions

A borrowed argument retains its representation. Each allocation extends
the world at a fresh block, so an address returned by one call can be
read by the next. Neither an unboxed field nor a temporary buffer
appears as a source address.

`run` takes one outcome chosen by the runtime. `each` proves that every layout
admitted by the contract preserves the payload tie.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.IPCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Model (IP IPOp)
open CertiLean.Tactic.Certify.ByteArrayCall

/-- A payload readable as text or an address has the corresponding representation. -/
def Held (payload : CertiLean.Runtime.Payload) (m : Memory.State) (v : Value) : Prop :=
  ∀ op : IPOp, ∀ x : op.Input, op.Reads x payload → Contract.IP.Holds op x m v

/-- The two input layouts depend only on the argument block. -/
theorem agrees : HeldAgrees Held := by
  intro payload m out b held same op x read
  have rep := held op x read
  cases op with
  | parse p => exact StringCall.stringRep_holds_ofAgreesAt rep same
  | render p =>
    obtain ⟨_, eq, vec⟩ := rep
    cases eq
    exact ⟨_, rfl, vec.agrees same⟩

/-- A constructor cannot be read as an address or a string. -/
private theorem constructor (info : Lean.Compiler.LCNF.CtorInfo)
    (fields : List CertiLean.Runtime.Value) (m : Memory.State) (v : Value) :
    Held (CertiLean.Runtime.HeapObject.initialConstructor info fields).payload m v := by
  intro op x read
  cases op <;> simp [IPOp.Reads, CertiLean.Runtime.HeapObject.initialConstructor] at read

/-- The invariant survives every ordinary call frame operation. -/
theorem keeps (ids : ProjectionHeaderClight.Identifiers) : TieKeeps ids (PayloadTie Held) :=
  PayloadTie.keeps agrees constructor ids

/-- Any later parse reads exactly the freshly rendered bytes. -/
private theorem text {s : String} {m : Memory.State} {v : Value}
    (rep : Source.Claim.stringRep.holds m s v) :
    Held (CertiLean.Runtime.HeapObject.initialString s).payload m v := by
  intro op x read
  cases op with
  | parse p =>
    obtain rfl : x = s := IPOp.Reads.unique read ⟨_, _, _, rfl⟩
    exact rep
  | render => obtain ⟨_, h⟩ := read; cases h

/-- Only the payload of an inserted block matters to the standalone table. -/
private def New (_ : BlockAllocation) (o : CertiLean.Runtime.HeapObject) (m : Memory.State)
    (b : Block) := Held o.payload m (.pointer b Offset.zero)

/-- The related words of an address are precisely the tagged slots of the read contract. -/
private theorem array {w : BlockAllocation} {m : Memory.State} {b : Block}
    {capacity : Nat} {xs : List CertiLean.Runtime.Value} {vs : List Value}
    (block : ArrayCall.ArrayBlock m b (.singleThreaded 1) xs.length capacity vs)
    (related : w.ArgumentsRelation xs vs) :
    New w (Source.Model.arrayObject capacity xs) m b := by
  intro op x read
  cases op with
  | parse => obtain ⟨_, _, _, h⟩ := read; cases h
  | render p =>
    obtain ⟨_, h⟩ := read
    obtain ⟨_, _, rfl⟩ := CertiLean.Runtime.Payload.array.inj h
    obtain ⟨fields, len, values, -⟩ := block
    have eq : vs = Contract.IP.tags (p.words x) := by
      refine List.ext_getElem (by simp [Contract.IP.tags, len]) fun i hv hi => ?_
      have r := related.getElem (by simpa [Contract.IP.tags] using hi) hv
      simp only [List.getElem_map] at r
      simpa only [Contract.IP.tags, List.getElem_map] using r.bound_of_tagged.2
    exact ⟨_, rfl, by simpa using fields.2.1, eq ▸ values⟩

/-- Immediate fields add no objects to the heap. -/
private theorem slots (ghost : MpzGhost) : ∀ ns : List Nat,
    ForeignCalls.AcceptsAll ghost New (ns.map Source.Model.Answer.tagged)
  | [] => trivial
  | _ :: ns => ⟨trivial, slots ghost ns⟩

/-- Each possible address answer uses only text, immediate slots and an option wrapper. -/
private theorem accepts (ghost : MpzGhost) (op : IPOp) (x : op.Input) :
    ForeignCalls.Accepts ghost New (Contract.IP.answer op x) := by
  cases op with
  | render => exact fun block => text block.text
  | parse p =>
    simp only [Contract.IP.answer]
    cases p.read x with
    | none => trivial
    | some a =>
      refine ⟨⟨⟨slots ghost _, fun block _ related => array block related⟩, trivial⟩, ?_⟩
      intro w m b xs _
      exact constructor IPOp.someInfo xs m _

/-- Inserting the returned blocks preserves the payload tie for every runtime layout. -/
private theorem each {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {w : BlockAllocation} {s : CertiLean.Runtime.State} {m : Memory.State} {ghost : MpzGhost}
    {args : List Value} (rel : AllocationStateRelation ids reserved w s m) (tie : PayloadTie Held w s m)
    (live : ∀ b, reserved b → m.validBlock b)
    (op : IPOp) (x : op.Input) (fit : op.Fits x) :
    EachSteps (PayloadTie Held) ids reserved w m (op.run x s).1 (op.run x s).2
      (Contract.Returned ghost args (Contract.IP.answer op x) m) := by
  have insert : KeepsInsert (ForeignCalls.Counted New) (PayloadTie Held) :=
    fun _ _ _ _ _ _ eq h => PayloadTie.keepsInsert eq h.2
  have steps := ForeignCalls.eachAt (args := []) insert (KeepsJump.up (PayloadTie.keepsJump agrees))
    rel tie live (Contract.IP.answer_kept op x) (Contract.IP.answer_fits fit)
    (accepts ghost op x) (Contract.IP.exists_answer ghost m args fit)
  rw [Contract.IP.answer_run] at steps
  exact steps

/-- A fitting conversion has a concrete witness preserving the input invariant. -/
theorem execute {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {w : BlockAllocation} {s : CertiLean.Runtime.State} {m : Memory.State} {ghost : MpzGhost}
    {args : List Value} (rel : AllocationStateRelation ids reserved w s m) (tie : PayloadTie Held w s m)
    (live : ∀ b, reserved b → m.validBlock b)
    (op : IPOp) (x : op.Input) (fit : op.Fits x) :
    ∃ v out later, Contract.Returned ghost args (Contract.IP.answer op x) m v out ∧ w.Extends later ∧
      AllocationStateRelation ids reserved later (op.run x s).1 out ∧
      PayloadTie Held later (op.run x s).1 out ∧ later.ValueRelation (op.run x s).2 v := by
  obtain ⟨⟨v, out, returned⟩, all⟩ := each (ghost := ghost) (args := args) rel tie live op x fit
  obtain ⟨later, steps, result⟩ := all v out returned
  exact ⟨v, out, later, returned, steps.extension, steps.relation, steps.tied, result⟩

/-- One admitted outcome for a represented input suffices, regardless of its fresh blocks. -/
theorem run {program : CheckedProgram} {runtime : Runtime.Interface} {ghost : MpzGhost}
    {ids : ProjectionHeaderClight.Identifiers} {op : IPOp} {types : List Clight.CType}
    {args : List CertiLean.Runtime.Value} {s t : CertiLean.Runtime.State}
    {r : CertiLean.Runtime.Value} {resultTyped : CertiLean.Runtime.Value → Prop}
    (includes : ContractLayer.IncludesOf [Contract.IP.entry op] runtime ghost)
    (step : op.Step args s t r) (typed : resultTyped r) :
    ExternalCallRunAt (PayloadTie Held) program runtime ids (Contract.IP.entry op).external
      types resultTyped args s t r := by
  suffices h : EntryRefines (PayloadTie Held) ids (Contract.IP.entry op) ghost args s t r from
    h.externalCallRunAt includes (List.mem_singleton_self _) typed
  obtain ⟨a, o, x, rfl, found, read, fit, eq⟩ := step
  refine .of_part rfl fun reserved w m values rel tie live related => ?_
  cases related with
  | cons head tail =>
    cases tail
    obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
    have input := tie a o found op x read
    obtain ⟨⟨v, out, returned⟩, all⟩ := each (ghost := ghost)
      (args := [.pointer (w.embedding a) Offset.zero]) rel tie live op x fit
    rw [eq] at all
    refine ⟨⟨v, out, ⟨_, x, rfl, input, fit, returned⟩, trivial⟩, ?_⟩
    rintro v out ⟨⟨_, y, same, other, -, returned⟩, -⟩
    cases same
    obtain rfl := Option.some.inj ((Contract.IP.input_eq input).symm.trans (Contract.IP.input_eq other))
    exact all v out returned

end CertiLean.Tactic.Certify.IPCall
