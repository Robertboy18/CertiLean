/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Built.Linear
import CertiLean.Tactic.Certify.ReadyReleases

/-! # The exclusive branch of counted array marking -/

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (ArrayHeaderOp arrayObject)
open CertiLean.Tactic.Header.Inline
open CertiLean.Tactic.Certify
open CertiLean.Runtime.Header.Inline
open CertiLean.Runtime (Heap State)
open Contract.ArrayLinear

namespace CertiLeanTest.Certify.ArrayLinear

/-- Both registrations call the same symbol with the same C signature.
Their masks retain the same arguments, including any past the mask. -/
theorem presentation :
    entry.spec.name = (Linear.markLinear .array).symbol ∧
    ArrayHeaderOp.linear.symbol = entry.spec.name ∧
    ClightSemantics.fundefType entry.fundef =
      ClightSemantics.fundefType (.internal (Linear.markLinear .array).function) ∧
    ∀ xs : List CertiLean.Runtime.Value, presentBy ArrayHeaderOp.linear.dropped xs =
      presentBy (Linear.markLinear .array).dropped xs := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rintro (_ | ⟨_, _ | _⟩) <;> rfl

private def switches : RouteConfig where
  drops := true
  closures := false
  tags := true
  scalars := false
  arrays := false

/-- The same exclusive allocation admits the source step and the counted
tie. The Clight body stores a marked byte on its block and returns the
original pointer. The resulting memory meets the counted tie again. -/
theorem inhabited (ids : ProjectionHeaderClight.Identifiers) (runtime : Runtime.Interface) :
    let first := BlockAllocation.entry Memory.empty.nextBlock
    let ghost := (MpzGhost.withMalloc first Heap.empty).headed
    let s := (State.empty.allocate (arrayObject 0 [])).1
    let a := State.empty.next
    let good := ArrayLinearCall.Tie switches (fun _ => .int 0) False ghost first
    let f := Linear.markLinear .array
    ∃ alloc m program later after,
      TieReady ids good alloc s m ∧
      ArrayHeaderOp.Mark [.tagged 0, .heap a] s s (.heap a) ∧
      Linear.markLinearCalls .array [.tagged 0, .heap a] s s (.heap a) ∧
      f.In program ∧
      let p := Value.pointer (alloc.embedding a) Offset.zero
      Call [p] m p after ∧
      Updates program runtime m f.function [p] after p ∧
      TieReady ids good later s after := by
  intro first ghost s a good f
  have framed := MpzGhost.withMalloc_framed first Heap.empty
  have base := RouteTie.ready_empty (projectionIds := ids) (need := switches)
    (code := fun _ => .int 0) (strings := False) (ghost := ghost) (digits := first.digits) Memory.empty
  have empty : TieReady ids good first State.empty Memory.empty :=
    ⟨base.1, base.2.1, base.2.2, fun _ _ found => by cases found⟩
  have keeps : KeepsAllocation ArrayLinearCall.Header (AtBlocks ArrayLinearCall.Header) :=
    fun _ _ _ _ _ _ _ _ _ relation eq ext _ agrees fresh old =>
      AtBlocks.allocate ArrayLinearCall.headerFact.transport old relation eq ext agrees fresh
  have fits : CertiLean.Source.Claim.arrayDataOffset + 8 * ([] : List Value).length <
      UInt64.size := by decide
  obtain ⟨_, m, alloc, pushes, _, valid, fields, exclusive, writable⟩ :=
    Contract.arrayLiteral_exists Memory.empty [] fits (by simp)
  have preserved := pushes.preservesExistingBlocks (by simp [Memory.State.validBlock])
    (Contract.arrayAllocationMemory_preservesExistingBlocks alloc)
  have access : m.validAccess .int32 Memory.empty.nextBlock 4 .writable = true := by
    rw [pushes.validAccess]
    simp only [CertiLean.Source.Claim.arrayAllocationMemory, Option.bind_eq_some_iff] at alloc
    obtain ⟨_, -, _, -, _, header, _, size, capacity⟩ := alloc
    rw [Memory.State.validAccess_store capacity, Memory.State.validAccess_store size,
      Memory.State.validAccess_store header]
    exact Memory.State.validAccess_of_store header
  obtain ⟨_, load⟩ := fields.1
  have ok := CertiLean.Source.Model.ArrayOp.arrayObject_valid (capacity := 0) (elements := [])
    (by decide) (by simp [CertiLean.Runtime.allObjectValues])
  obtain ⟨world, -, ready⟩ := empty.allocate
    ((RouteTie.keepsAllocationWith framed.headed true).and keeps)
    preserved (Nat.le_refl _) valid ok (by nofun) (rc := 1) exclusive
    (show CertiLean.Runtime.RefCount.Encodes (.singleThreaded 1) 1 from ⟨by decide, by decide⟩)
    (by rw [pushes.validAccess]; exact Contract.arrayAllocationMemory_countWritable alloc)
    (fun _ _ => ⟨.singleThreadedArray (elements := []) (targets := []) rfl rfl rfl
      (pushes.specialHeader.mpr (.arrayAllocation fits alloc)) fields (fun _ h => by cases h)
      writable .nil, fun _ _ _ _ _ => ⟨_, load,
        .inl (extractBitfield_otherByte_setHeaderTagOther _ _ _ (by decide)), access⟩⟩)
  have step : ArrayHeaderOp.Mark [.tagged 0, .heap a] s s (.heap a) :=
    ⟨_, _, _, 0, 0, [], rfl, State.empty.allocate_lookup (arrayObject 0 []), rfl, rfl, rfl, rfl⟩
  have ptr : world.ValueRelation (.heap a) (.pointer (world.embedding a) Offset.zero) :=
    EmbeddedValueRelation.heap_iff.mpr ⟨ready.1.sourceNext_eq ▸ Nat.lt_succ_self a, rfl⟩
  obtain ⟨_, later, after, call, kept, -⟩ :=
    ArrayLinearCall.refines (need := switches) framed.headed rfl rfl step
      ready.1 ready.2 (fun _ h => h.elim) (.cons ptr .nil)
  obtain ⟨program, _, _, _, _, _, _, _, _, _, _, _, within, _⟩ :=
    (Linear.markLinear_refines .array).covered
  obtain ⟨_, word, eq, live, header, one, read, write, rfl⟩ := call
  cases eq
  have ret : Call [.pointer (world.embedding a) Offset.zero] m
      (.pointer (world.embedding a) Offset.zero) after :=
    ⟨_, word, rfl, live, header, one, read, write, rfl⟩
  exact ⟨world, m, program, later, after, ready, step,
    ArrayLinearCall.within ready.1.sourceWellFormed step, within, ret, runs within ret,
    kept.relation, kept.tied⟩

/-- The source registration cannot be used on a shared array. -/
theorem shared_source {s t : State} {a o α r}
    (found : s.heap a = some o) (shared : o.header.references ≠ .singleThreaded 1) :
    ¬ ArrayHeaderOp.Mark [α, .heap a] s t r := by
  rintro ⟨_, _, _, _, _, _, same, lookup, -, one, -⟩
  cases same
  cases found.symm.trans lookup
  exact shared one

/-- The runtime contract independently rejects any count other than one. -/
theorem shared_target {m : Memory.State} {b : Block} {rc : UInt32}
    (count : m.load .int32 b 0 = some (.int rc)) (shared : rc ≠ 1) {result after} :
    ¬ Call [.pointer b Offset.zero] m result after := by
  rintro ⟨_, _, same, -, -, one, -⟩
  cases same
  cases count.symm.trans one
  exact shared rfl

#assert_axioms presentation inhabited shared_source shared_target
#assert_axioms ArrayHeaderOp.preserves ArrayHeaderOp.call_iff ArrayHeaderOp.extension_iff
  ArrayHeaderOp.unchanged ArrayHeaderOp.mark_iff ArrayHeaderOp.lookup_mark
  ArrayHeaderOp.lookup_unchanged
#assert_axioms ArrayLinearCall.refines CertiLean.EndToEnd.Closing.Input.linearModuleCallRefinesOver
  CertiLean.EndToEnd.LinearModuleCallRefinesOver.graphRuns
  CertiLean.EndToEnd.separateLinearMap_of_members

/-- A second mark starts with the carrier left by the first. Both writes
must use the same proof of exclusivity and preserve the updated tie. -/
def twice (xs : Array Nat) : Array Nat := xs.markLinear.markLinear

set_option certified.callerHeaps true in
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean twice

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms twice.certified.refines_graph

end CertiLeanTest.Certify.ArrayLinear
