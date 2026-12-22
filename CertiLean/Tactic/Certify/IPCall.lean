/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Runtime.Contract.IP
import CertiLean.Runtime.Contract.IntOfNat
import CertiLean.Tactic.Certify.PayloadTie
import CertiLean.Tactic.Certify.StringCall

/-!
# Relating source and target address conversions

A borrowed argument retains its representation. Each allocation extends
the world at a fresh block, so an address returned by one call can be
read by the next. Neither an unboxed field nor a temporary buffer
appears as a source address.
-/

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

/-- The fixed field count separates the two address families. -/
private theorem vector {p : IP} {a : p.Addr} {m : Memory.State} {b : Block}
    (rep : Contract.IP.VectorAt p a m b) :
    Held (IPOp.vector p a).payload m (.pointer b Offset.zero) := by
  intro op x read
  cases op with
  | parse => obtain ⟨_, _, _, h⟩ := read; cases h
  | render q =>
    have same : p = q := by
      obtain ⟨_, h⟩ := read
      have sizes : p.size = q.size := by
        simpa [IPOp.vector, Source.Model.arrayObject] using
          (CertiLean.Runtime.Payload.array.inj h).1
      cases p <;> cases q <;> first | rfl | contradiction
    subst q
    obtain rfl : x = a := IPOp.Reads.unique read ⟨p.size, by simp [IPOp.vector, Source.Model.arrayObject]⟩
    exact ⟨b, rfl, rep⟩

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

/-- A source conversion has a concrete execution preserving all existing
blocks and the input invariant. On success the array is allocated before
the wrapper, so the pointer store references an already live object. -/
theorem execute {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {w : BlockAllocation} {s : CertiLean.Runtime.State} {m : Memory.State}
    (rel : AllocationStateRelation ids reserved w s m) (tie : PayloadTie Held w s m)
    (live : ∀ b, reserved b → m.validBlock b)
    (op : IPOp) (x : op.Input) (fit : op.Fits x) :
    ∃ v out later, Contract.IP.output op x m = some (v, out) ∧ w.Extends later ∧
      m.PreservesExistingBlocks out ∧
      AllocationStateRelation ids reserved later (op.run x s).1 out ∧
      PayloadTie Held later (op.run x s).1 out ∧ later.ValueRelation (op.run x s).2 v := by
  have fresh : ∀ b : Block, m.nextBlock.toNat ≤ b.toNat → ¬ reserved b :=
    fun b above h => Nat.not_lt_of_ge above (live b h)
  cases op with
  | render p =>
    obtain ⟨b, out, _, eq, kept, above, below, held, same⟩ :=
      Contract.PrintBuffer.exists_run m (p.render x) fit
    obtain ⟨later, ext, _, mapped, next, result⟩ :=
      rel.allocateFresh kept above below (fresh b above)
        (.initialString (p.render x)) (CertiLean.Runtime.HeapObject.initialString_valid _)
        (fun _ _ _ => by simp [CertiLean.Runtime.HeapObject.initialString])
    refine ⟨_, _, later, eq, ext, kept, next, tie.allocate agrees rel kept ext ?_, result⟩
    rw [mapped]
    exact text (StringCall.stringRep_holds_ofAgreesAt held same)
  | parse p =>
    simp only [Contract.IP.output, IPOp.run]
    cases p.read x with
    | none =>
      exact ⟨_, m, w, rfl, BlockAllocation.Extends.refl _, Memory.State.PreservesExistingBlocks.refl _,
        rel, tie, .tagged _ (by decide), trivial⟩
    | some a =>
      obtain ⟨vec, eq, kept, below, rep⟩ := Contract.IP.exists_build p a m
      obtain ⟨mid, ext, _, mapped, next, ptr⟩ :=
        rel.allocateFresh kept (Nat.le_refl _) below (fresh _ (Nat.le_refl _))
          (IPOp.vector p a) (IPOp.valid_vector p a)
          (fun _ _ _ => by simp [IPOp.vector, Source.Model.arrayObject])
      have tied := tie.allocate agrees rel kept ext (object := IPOp.vector p a)
        (by rw [mapped]; exact vector rep)
      obtain ⟨final, result⟩ := next.allocateUnary (info := IPOp.someInfo)
        (fresh _ kept.frontierMonotone) ptr (by unfold CtorReady; decide) rfl rfl rfl
      have stored := (unaryImage IPOp.someInfo.cidx).preservesExistingBlocks_place
        [.pointer m.nextBlock Offset.zero] vec
      refine ⟨_, _, mid.extend, ?_, ext.trans mid.extend_extends, kept.trans stored, final,
        tied.allocate agrees next stored mid.extend_extends (constructor _ _ _ _), result⟩
      simp [Contract.IP.parsed, eq]

/-- A checked source step supplies a real call at the registered signature. -/
theorem run {program : CheckedProgram} {runtime : Runtime.Interface} {ghost : MpzGhost}
    {ids : ProjectionHeaderClight.Identifiers} {op : IPOp} {types : List Clight.CType}
    {args : List CertiLean.Runtime.Value} {s t : CertiLean.Runtime.State}
    {r : CertiLean.Runtime.Value} {resultTyped : CertiLean.Runtime.Value → Prop}
    (includes : ContractLayer.IncludesOf [Contract.IP.entry op] runtime ghost)
    (step : op.Step args s t r) (typed : resultTyped r) :
    ExternalCallRunAt (PayloadTie Held) program runtime ids (Contract.IP.entry op).external
      types resultTyped args s t r := by
  obtain ⟨a, o, x, rfl, found, read, fit, eq⟩ := step
  intro reserved w m values rel tie live related _
  cases related with
  | cons head tail =>
    cases tail
    obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
    obtain ⟨v, out, later, value, ext, kept, final, tied, result⟩ :=
      execute rel tie live op x fit
    rw [eq] at final tied result
    exact ⟨_, v, out, later, includes.call (.entry (List.mem_singleton_self _) rfl rfl
      ⟨_, x, rfl, tie a o found op x read, fit, value⟩), ext,
      kept.preservesReservedBlocks live, final, tied, result, typed⟩

end CertiLean.Tactic.Certify.IPCall
