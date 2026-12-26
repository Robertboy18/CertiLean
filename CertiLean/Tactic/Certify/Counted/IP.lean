/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.IP.Closing
import CertiLean.Tactic.Certify.CopiedString

/-! # Counted calls of the IPv4 and IPv6 conversions -/

namespace CertiLean.Tactic.Certify.CountedIP

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (IP IPOp)
open CertiLean.Source.Claim (stringObjectRep)
open CertiLean.Tactic.Certify.ArrayCall (ArrayBlock ArrayTieAt)

/-- The parsers in Lean 4.37.0, src/runtime/uv/net_addr.cpp:165-210, read the bytes of
a string independently of the compacted size in its header. Rendering reads the address slots. -/
def Input : (op : IPOp) → op.Input → Memory.State → Value → Prop
  | .parse _, text, m, v => stringObjectRep.holds m text v
  | .render p, a, m, v => Contract.IP.Holds (.render p) a m v

/-- The same ABI and output as the standalone contract, with compacted strings allowed
as parser inputs (Lean 4.37.0, src/runtime/uv/net_addr.cpp:165-210). -/
def entry (op : IPOp) : Contract.Entry where
  spec := (Contract.IP.entry op).spec
  rule _ args m v out := ∃ arg x, args = [arg] ∧ Input op x m arg ∧
    op.Fits x ∧ Contract.IP.output op x m = some (v, out)

/-- The standalone memory model executes every call in the larger domain. -/
theorem model_eq {op : IPOp} {args : List Value} {m out : Memory.State} {v : Value}
    {ghost : MpzGhost} (call : (entry op).rule ghost args m v out) :
    Contract.IP.model op m args = some (v, out) := by
  obtain ⟨arg, x, rfl, held, _, eq⟩ := call
  have read : Contract.IP.input op m arg = some x := by
    cases op with
    | render => exact Contract.IP.input_eq held
    | parse =>
      obtain ⟨_, rfl, _⟩ := show stringObjectRep.holds m x arg from held
      exact Contract.stringTextModel_of_holds held
  simp [Contract.IP.model, read, eq]

def entries := IPOp.all.map entry

variable {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

/-- The three kinds of new object that a conversion can leave behind. -/
structure Laws (fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop where
  keeps : KeepsAllocation fresh good
  text : AcceptsCopy fresh
  array : ∀ {w m b p} {a : IP.Addr p},
    ArrayBlock m b (.singleThreaded 1) (p.words a).length p.size (Contract.IP.tags (p.words a)) →
    SpecialHeader .array m b → fresh w (IPOp.vector p a) m b
  wrapper : ∀ {w m b addr},
    ConstructorScalarRelation [.heap addr] [] [] m b →
    fresh w (.initialConstructor IPOp.someInfo [.heap addr]) m b

/-- Each address slot is a small tagged word in every world. -/
private theorem slots (w : BlockAllocation) (p : IP) (a : p.Addr) :
    ∀ i (he : i < ((p.words a).map CertiLean.Runtime.Value.tagged).length)
      (hv : i < (Contract.IP.tags (p.words a)).length),
      w.ValueRelation ((p.words a).map CertiLean.Runtime.Value.tagged)[i]
        (Contract.IP.tags (p.words a))[i] := by
  intro i he hv
  simp only [Contract.IP.tags, List.getElem_map]
  exact ⟨.tagged _ (Nat.lt_trans (p.small a _ (List.getElem_mem _)) (by decide)), trivial⟩

/-- The counted route meets the allocation laws for every choice of switches. -/
theorem laws {ghost : MpzGhost} {need : RouteConfig} {code : Name → Value} {strings : Prop}
    {base : BlockAllocation} (framed : ghost.Framed) :
    Laws (fun w o m b => RouteTie.Fresh need code strings ghost w o m b true)
      (RouteTie need code strings ghost base) where
  keeps := RouteTie.keepsAllocationWith framed true
  text := RouteTie.acceptsCopy
  array := by
    intro w m b p a block header
    apply RouteTie.Fresh.countedArray _ header (slots w p a)
    simpa only [List.length_map] using block
  wrapper := by
    intro w m b addr scalar
    have h := RouteTie.Fresh.constructor (allocation := w) (need := need) (code := code)
      (strings := strings) (ghost := ghost) (object := unaryImage IPOp.someInfo.cidx)
      (fields := [.heap addr]) scalar
    exact { released := fun on => (h.released on).withContainers
            scalarHeap := h.scalarHeap }

/-- Reading an address requires only the size and the related slots. -/
theorem input {w : BlockAllocation} {s : CertiLean.Runtime.State} {m : Memory.State}
    (arrays : @ArrayTieAt .constant (fun _ => .uncounted) w s m)
    (op : IPOp) (strings : (match op with | .parse _ => True | _ => False) →
      @StringCall.StringTie .constant w s m)
    {a o} (found : s.heap a = some o) {x : op.Input} (read : op.Reads x o.payload) :
    Input op x m (.pointer (w.embedding a) Offset.zero) := by
  cases op with
  | parse p =>
    obtain ⟨_, _, _, payload⟩ := read
    obtain ⟨text, eq, held⟩ := strings trivial _ _ _ _ _ _ found payload
    cases CertiLean.Runtime.stringRuntimeBytes_inj.mp eq
    exact held
  | render p =>
    obtain ⟨_, payload⟩ := read
    obtain ⟨vs, ⟨fields, len, values, -⟩, rel⟩ := arrays _ _ _ _ _ found payload
    have eq : vs = Contract.IP.tags (p.words x) := by
      refine List.ext_getElem (by simp [Contract.IP.tags, len]) fun i hv hi => ?_
      have r := rel i (by simpa [Contract.IP.tags] using hi) hv
      simp only [List.getElem_map] at r
      simpa only [Contract.IP.tags, List.getElem_map] using r.bound_of_tagged.2
    exact ⟨_, rfl, fields.2.1, eq ▸ values⟩

/-- A failed parse leaves the heap alone. A successful one adds the vector before
its wrapper. Rendering retains the copied string after the temporary buffer is freed. -/
theorem execute {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {w : BlockAllocation} {s : CertiLean.Runtime.State} {m : Memory.State}
    (law : Laws fresh good)
    (rel : AllocationStateRelation ids reserved w s m) (tie : WithCounts 0 good w s m)
    (live : ∀ b, reserved b → m.validBlock b)
    (op : IPOp) (x : op.Input) (fit : op.Fits x) :
    ∃ v out later, Contract.IP.output op x m = some (v, out) ∧
      StepsTo (WithCounts 0 good) ids reserved w m later (op.run x s).1 out ∧
      later.ValueRelation (op.run x s).2 v := by
  have free : ∀ b : Block, m.nextBlock.toNat ≤ b.toNat → ¬ reserved b :=
    fun b above h => Nat.not_lt_of_ge above (live b h)
  have keeps := (CountsReady.keepsAllocation 0).and law.keeps
  cases op with
  | render p => exact AcceptsCopy.allocate law.keeps law.text rel tie live (p.render x) fit
  | parse p =>
    simp only [Contract.IP.output, IPOp.run]
    cases p.read x with
    | none =>
      exact ⟨_, m, w, rfl, ⟨.refl _, (Memory.State.PreservesExistingBlocks.refl m).preservesReservedBlocks
        live, rel, tie⟩, .tagged _ (by decide), trivial⟩
    | some a =>
      have len : (Contract.IP.tags (p.words a)).length = p.size := by simp [Contract.IP.tags]
      have fits : CertiLean.Source.Claim.arrayDataOffset +
          8 * (Contract.IP.tags (p.words a)).length < UInt64.size := by
        rw [len]; cases p <;> decide
      obtain ⟨empty, vec, alloc, pushes, rep, below, fields, exclusive, writable⟩ :=
        Contract.arrayLiteral_exists m _ fits
          (fun y hy => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; trivial)
      have kept := pushes.preservesExistingBlocks (by simp [Memory.State.validBlock])
        (Contract.arrayAllocationMemory_preservesExistingBlocks alloc)
      obtain ⟨mid, ext, _, mapped, next, ptr⟩ :=
        rel.allocateFresh kept (Nat.le_refl _) below (free _ (Nat.le_refl _))
          (IPOp.vector p a) (IPOp.valid_vector p a)
          (fun _ _ _ => by simp [IPOp.vector, CertiLean.Source.Model.arrayObject])
      have tied : WithCounts 0 good mid (s.allocate (IPOp.vector p a)).1 vec := by
        refine keeps rel rfl ext kept.frontierMonotone
          (fun _ _ h => kept.agrees _ (rel.heapBlockValid h)) ?_ tie
        rw [rel.sourceNext_eq, mapped]
        refine ⟨.one rfl ?_ ?_, law.array ?_
          (pushes.specialHeader.mpr (.arrayAllocation fits alloc))⟩
        · unfold DecRef.CountAt
          rw [show (1 : Int32).toUInt32 = Word32.one by decide]
          exact exclusive
        · rw [pushes.validAccess]
          exact Contract.arrayAllocationMemory_countWritable alloc
        · rw [IP.length_words, ← len]
          exact .of_rep rep fields writable exclusive
      obtain ⟨final, result⟩ := next.allocateUnary (info := IPOp.someInfo)
        (free _ kept.frontierMonotone) ptr (by unfold CtorReady; decide) rfl rfl rfl
      have stored := (unaryImage IPOp.someInfo.cidx).preservesExistingBlocks_place
        [.pointer m.nextBlock Offset.zero] vec
      have agrees := fun address found (h : (s.allocate (IPOp.vector p a)).1.heap address = some found) =>
        stored.agrees _ (next.heapBlockValid h)
      refine ⟨_, _, mid.extend, ?_, ⟨ext.trans mid.extend_extends,
        (kept.trans stored).preservesReservedBlocks live, final,
        tied.1.allocate_of_relation next mid.extend_extends agrees final rfl rfl
          (show 1 + 0 < 2 ^ 31 by decide),
        law.keeps next rfl mid.extend_extends stored.frontierMonotone agrees ?_ tied.2⟩, result⟩
      · rw [len] at alloc
        simp [Contract.IP.parsed, Contract.IP.build, IP.network_words, alloc, pushes.foldlM]
      · rw [next.sourceNext_eq, BlockAllocation.extend_new, ← next.targetNext_eq]
        exact law.wrapper ((unaryImage IPOp.someInfo.cidx).scalarRelation_place _ _ rfl)

/-- Every IP operation defined by `unit`, whose definitions pass the check, refines in every program at
any tie with the allocation laws and read access to its borrowed input. -/
theorem callsRefineAt {unit program : CheckedProgram} {ids : ProjectionHeaderClight.Identifiers}
    {ghost : MpzGhost} {runtime : Runtime.Interface} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {directContext : Direct.Context} {caller : Clight.Function}
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (law : Laws fresh good)
    (nodup : (unit.input.definitions.map Prod.fst).Nodup) (externals : IPCall.Externals unit)
    (available : ContractLayer.IncludesOf entries runtime ghost)
    (held : ∀ (op : IPOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ unit.input.definitions →
            ∀ {w s m}, good w s m → ∀ {a o}, s.heap a = some o →
              ∀ {x : op.Input}, op.Reads x o.payload → Input op x m (.pointer (w.embedding a) Offset.zero))
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable IPOp.table).call Source.Model.enter Source.Model.leave name
          arguments state finalState result) :
    TableCallsRefineAt IPOp.table (WithCounts 0 good) program runtime ids P primitives
      directContext caller R (definitions := unit.input.definitions) := by
  refine TableCallsRefineAt.of_runs (q := primitives) IPCall.callee
    (fun op => (entry op).spec.arguments) (fun _ => ⟨_, _, rfl⟩)
    (fun _ _ _ _ _ step => IPOp.Step.reads step) (fun _ _ _ _ _ => id)
    (EndToEnd.tableDefines .ip IPCall.callee nodup externals) closed ?_
  intro op identifier fundef named member _ values s t r step typed
  have refines : RuleRefines (WithCounts 0 good) ids ((entry op).rule ghost) values s t r := by
    obtain ⟨a, o, x, rfl, found, read, fit, eq⟩ := step
    intro reserved w m words rel tie live related
    cases related with
    | cons head tail =>
      cases tail
      obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
      obtain ⟨v, out, later, value, steps, result⟩ := execute law rel tie live op x fit
      rw [eq] at steps result
      exact ⟨v, later, out, ⟨_, x, rfl, held op _ _ named member tie.2 found read, fit, value⟩,
        steps, result⟩
  have idArgs : presentBy (IPOp.table.dropped op) values = values := by cases values <;> rfl
  rw [idArgs]
  have mem : entry op ∈ entries := List.mem_map_of_mem (IPOp.mem_all op)
  exact (refines.externalCallRunAt available mem typed).fundefCallRunAt _ _

end CertiLean.Tactic.Certify.CountedIP
