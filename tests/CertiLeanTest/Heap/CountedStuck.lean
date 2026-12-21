/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Axioms
import CertiLeanTest.Heap.CountedCascade

/-!
# `lean_dec_ref` on a stuck count

`DecRef.exists_decRefColdExecution_of_certificate` has two branches: an object of single-threaded
count 1, whose release cascades (`CountedCascade.dropExport_cascade`), and a stuck object, whose
count word lies in the drop band, so that the cold call keeps the memory and the release keeps
the state. This module discharges every premise of the stuck branch on one program.

* `increments_related`: `k` source increments of the object at `address` by `LEAN_RC_INC_MAX`,
  each paired with the count write of the reference-count layer, from a related state with
  `CountsReady 0`, end in a related state with `CountsReady 0` whose object at `address` has the
  count `1 + k * LEAN_RC_INC_MAX` while that is below `2 ^ 31`, and the stuck count after (when it
  starts from count 1). It holds for every generated function, state and memory.
* `pair_stuck`: from the entry of `dropExport` on the pair `(some m, n)`, `2 ^ 15` such increments
  make the count of the pair stuck.
* `dropExport_stuck`: there the release of the pair keeps the state, and the call
  `lean_dec_ref(p)` has a complete cold execution from the memory of that state, whose count word
  is the stuck one, to a memory whose blocks the memory related to the state after the release
  preserves. It is the stuck branch of `DecRef.exists_decRefColdExecution_of_certificate` with
  every premise discharged; it covers this example, not all programs.

The cold path of `lean_dec_ref` is the external contract `RefCountRuntimeLayer.ColdRelease` of
`lean_dec_ref_cold`, a model of the loop of Lean 4.35 `object.cpp`, not a verified C++
implementation.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

namespace CertiLeanTest.Heap.CountedStuck

open CertiLeanTest.Heap.CountedCascade (pairObject pair_releaseReady dropExport_parameters)

/-- The count of an object of single-threaded count 1 after `k` increments by `LEAN_RC_INC_MAX`:
`1 + k * LEAN_RC_INC_MAX` while that is below `2 ^ 31`, stuck after. -/
def incrementedCount (k : Nat) : CertiLean.Runtime.RefCount :=
  if 1 + k * 0x10000 < 2 ^ 31 then .singleThreaded (1 + k * 0x10000) else .stuck

/--
`k` source increments of the object at `address` by `LEAN_RC_INC_MAX`, each paired with its count
write (`GeneratedFunctionStateRelation.increment`, `CountsReady.increment_zero`), from a state
related to `memory` with `CountsReady 0` whose object at `address` has single-threaded count 1, end
in a related state with `CountsReady 0` whose object at `address` has the count
`incrementedCount k`. For every generated function, state and memory.
-/
theorem increments_related {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment} {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation} {source : CertiLean.Runtime.State} {memory : Memory.State}
    {address : SourceAddress} {object : CertiLean.Runtime.HeapObject}
    (relation : GeneratedFunctionStateRelation ids composites locals allocation source memory)
    (counts : CountsReady 0 allocation source memory)
    (lookup : source.heap address = some object)
    (single : object.header.references = .singleThreaded 1) (k : Nat) :
    ∃ later laterMemory incremented,
      GeneratedFunctionStateRelation ids composites locals allocation later laterMemory ∧
        CountsReady 0 allocation later laterMemory ∧
        later.heap address = some incremented ∧
        incremented.header.references = incrementedCount k := by
  induction k with
  | zero =>
      exact ⟨source, memory, object, relation, counts, lookup, by
        rw [single]; rfl⟩
  | succ k ih =>
      obtain ⟨later, laterMemory, incremented, laterRelation, laterCounts, laterLookup,
        references⟩ := ih
      obtain ⟨⟨rc, read, encodes⟩, -, writable⟩ := laterCounts address incremented laterLookup
      obtain ⟨finalMemory, effect⟩ :=
        RefCountRuntimeLayer.exists_incrementMemory_of_encodes
          (n := CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX) read encodes writable
      have step :
          CertiLean.Runtime.Increment (.heap address)
            CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX.toNat false false later
            (later.replaceObject address
              (incremented.withReferences
                (incremented.header.references.increment
                  CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX.toNat))) :=
        .heap laterLookup
      refine ⟨_, finalMemory,
        incremented.withReferences
          (incremented.header.references.increment
            CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX.toNat),
        (laterRelation.increment (Nat.le_refl _) step effect).1,
        CountsReady.increment_zero laterCounts laterRelation.runtime (Nat.le_refl _) step effect,
        by simp [CertiLean.Runtime.State.replaceObject, CertiLean.Runtime.Heap.insert], ?_⟩
      show incremented.header.references.increment _ = _
      rw [references, CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]
      unfold incrementedCount
      by_cases below : 1 + k * 0x10000 < 2 ^ 31
      · rw [ite_eq_left below]
        by_cases next : 1 + (k + 1) * 0x10000 < 2 ^ 31
        · rw [ite_eq_left next]
          simp only [CertiLean.Runtime.RefCount.increment]
          rw [ite_eq_left (show 1 + k * 0x10000 + 0x10000 < 2 ^ 31 by omega)]
          congr 1
          omega
        · rw [ite_eq_right next]
          simp only [CertiLean.Runtime.RefCount.increment]
          rw [ite_eq_right (show ¬1 + k * 0x10000 + 0x10000 < 2 ^ 31 by omega)]
      · rw [ite_eq_right below, ite_eq_right (show ¬1 + (k + 1) * 0x10000 < 2 ^ 31 by
          rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]; omega)]
        rfl

open CertiLean.EndToEnd in
/-- From the entry of `dropExport` on `(some m, n)`, `2 ^ 15` increments of the pair by
`LEAN_RC_INC_MAX` make its count stuck: `1 + 2 ^ 15 * 2 ^ 16` is `2 ^ 31 + 1`. -/
theorem pair_stuck {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (ids : ProjectionHeaderClight.Identifiers) {function : Clight.Function}
    {arguments : List Value} {initialMemory entryMemory : Memory.State}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)} (m n : UInt32)
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel program runtime) (allocator program runtime)
        function arguments ((FirstExport.argumentImage (some m) n).1.target initialMemory).1
        locals temps entryMemory) :
    ∃ allocation stuckState stuckMemory stuckObject,
      GeneratedFunctionStateRelation ids program.composites locals allocation stuckState
          stuckMemory ∧
        CountsReady 0 allocation stuckState stuckMemory ∧
        stuckState.heap 1 = some stuckObject ∧
        stuckObject.header.references = .stuck := by
  obtain ⟨allocation, relation, -, counts, -⟩ :=
    FirstExport.exists_entryRelation ids (some m) n entry
  obtain ⟨stuckState, stuckMemory, stuckObject, stuckRelation, stuckCounts, lookup, references⟩ :=
    increments_related relation (counts.mono (Nat.zero_le _)) (address := 1)
      (object := pairObject n) rfl rfl (2 ^ 15)
  exact ⟨allocation, stuckState, stuckMemory, stuckObject, stuckRelation, stuckCounts, lookup,
    references⟩

open CertiLean.EndToEnd in
/--
**`lean_dec_ref` on a stuck count at a concrete generated-function state.** For every base
runtime `base`, every `m n : UInt32` and every initial memory: `dropExport` (`dec p; return 7`)
entered by `FunctionEntry1` over `RefCountRuntimeLayer.extend base` with the C argument of the
pair `(some m, n)`, after `2 ^ 15` increments of the pair (`pair_stuck`), has at once:

* a release certificate `ids` of its runtime header;
* a state `stuckState` related to a memory `stuckMemory` with `CountsReady 0`, whose pair at
  address 1 has the stuck count;
* the release of the pair, which keeps `stuckState`;
* a complete Clight1 call `lean_dec_ref(p)` from `stuckMemory` on its cold path, whose count word
  `rc` is the one `CountsReady` relates to the pair, and a memory `cascadeMemory`, related to
  `stuckState` with `CountsReady 0`, whose blocks the final memory of the call preserves.

This is the stuck branch of `DecRef.exists_decRefColdExecution_of_certificate` with every premise
discharged on one program; it covers this example, not all programs.
-/
theorem dropExport_stuck (base : Concrete.Runtime.Interface) (m n : UInt32)
    (initialMemory : Memory.State) :
    ∃ (ids : CtorReleaseHeaderClight.Identifiers)
      (locals :
        ClightSemantics.LocalEnvironment
          (clightModel DropExport.checked (RefCountRuntimeLayer.extend base)))
      (allocation : BlockAllocation) (stuckState : CertiLean.Runtime.State)
      (stuckMemory : Memory.State) (stuckObject : CertiLean.Runtime.HeapObject) (rc : Int32)
      (cascadeMemory finalMemory : Memory.State),
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
          LP64ClightContext.context DropExport.header ids ∧
        GeneratedFunctionStateRelation ids.projection DropExport.checked.composites locals
          allocation stuckState stuckMemory ∧
        CountsReady 0 allocation stuckState stuckMemory ∧
        stuckState.heap 1 = some stuckObject ∧ stuckObject.header.references = .stuck ∧
        CertiLean.Runtime.SynchronousRelease [.heap 1] stuckState [] stuckState ∧
        GeneratedFunctionStateRelation ids.projection DropExport.checked.composites locals
          allocation stuckState cascadeMemory ∧
        CountsReady 0 allocation stuckState cascadeMemory ∧
        Nonempty
          (Σ entryCallMemory, Σ countMemory, Σ innerCountMemory, Σ callMemory,
            GeneratedMain.Clight1Execution.RefCount.DecRefColdExecution
              (clightModel DropExport.checked (RefCountRuntimeLayer.extend base))
              (Laws.Clight1FunctionEntry DropExport.checked (RefCountRuntimeLayer.extend base))
              ids
              (ToClight.externalFunction LP64ClightContext.context "lean_dec_ref_cold"
                (ToClight.externalSignature [ids.projection.objectPointerType]
                  .void Clight.defaultCallingConvention))
              (.pointer (allocation.embedding 1) Offset.zero) (.int rc.toUInt32)
              (Scalar.valueOfBool false) (.int rc.toUInt32)
              (Scalar.valueOfBool true) .undefined stuckMemory entryCallMemory countMemory
              innerCountMemory callMemory finalMemory) ∧
        cascadeMemory.PreservesExistingBlocks finalMemory := by
  obtain ⟨ids, release, -⟩ := DropExport.releaseHeader
  obtain ⟨locals, temps, entryMemory, entry⟩ :=
    Laws.functionEntry_nonempty DropExport.checked (RefCountRuntimeLayer.extend base)
      DropExport.lowered.function
      [(FirstExport.argumentImage (some m) n).2.target
        ((FirstExport.argumentImage (some m) n).1.target initialMemory).2]
      ((FirstExport.argumentImage (some m) n).1.target initialMemory).1
      (by decide +kernel)
      (by
        rw [dropExport_parameters]
        intro parameter member
        simp only [List.mem_singleton] at member
        subst member
        exact .pointer _ _)
      (by rw [dropExport_parameters]; rfl)
  obtain ⟨allocation, stuckState, stuckMemory, stuckObject, relation, counts, lookup, stuck⟩ :=
    pair_stuck ids.projection m n entry
  have released :
      CertiLean.Runtime.SynchronousRelease [.heap 1] stuckState [] stuckState := by
    have step := CertiLean.Runtime.SynchronousReleaseStep.nonfinal (rest := [])
      (references := .stuck) lookup (by rw [stuck]; rfl)
    rw [← stuck, CertiLean.Runtime.State.replaceObject_withReferences_self lookup] at step
    exact .tail step (.refl _ _)
  obtain ⟨rc, cascadeMemory, finalMemory, laterRelation, laterCounts, -, -, -, -, execution,
      preservation⟩ :=
    DecRef.exists_decRefColdExecution_of_certificate (certified := DropExport.programCertificate)
      DropExport.checked_input release (RefCountRuntimeLayer.includes_extend base)
      (FirstExport.objectLayout_eq release) DropExport.programCertificate.definitionNamesNodup
      (closures := false) relation counts lookup (.inl stuck) released (fun freed => nomatch freed)
  exact ⟨ids, locals, allocation, stuckState, stuckMemory, stuckObject, rc, cascadeMemory,
    finalMemory, release, relation, counts, lookup, stuck, released, laterRelation, laterCounts,
    execution, preservation⟩

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms increments_related pair_stuck dropExport_stuck

end CertiLeanTest.Heap.CountedStuck
