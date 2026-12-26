/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Closure.Application
import CertiLean.Simulation.Concrete.Closure.Counts
import CertiLeanExamples.PairWith.ClosureRun

/-!
# The closure block of the application of the closure of `pairWith`

* `pairApplication`: in the source state holding the closure `pap pair 1` at address 0, its
  application to `0` is an exclusive saturating application (`exclusiveApplyClosure`) for the
  call relation `pairCall`, in which `pair` returns `0` and keeps the state.
* `pairWith_decode`: after the C construction of that closure from every memory
  (`PairWith.closure_stateRelation`), `decode_exclusiveApplyClosure` on `pairApplication` gives
  the exclusive saturating call of `lean_apply_1` on the fresh block and the tagged `0`, whose
  callee is the code pointer of `pair`.
* `pairWith_release`: in the same memory, the free of the exclusive case of `lean_apply_1`
  succeeds on the fresh block (`ApplyOneExclusiveRelease`), and
  `ApplyOneExclusiveRelease.release` with `EmbeddedClosureHeapRelation.keepsRelease` gives the
  world-indexed state relation and the closure heap relation of the source state with the closure
  erased.
* `pairWith_fixedIncrements`: in the same memory, `EmbeddedClosureHeapRelation.countsReady` gives
  `CountsReady 0` of the source state, whose heap holds the closure only, and `exists_fixedIncrements`
  runs the increment of the fixed argument, the tagged `1`, of `lean_apply_1` to a memory where the
  world-indexed state relation and `CountsReady 0` hold.
* `not_applied_of_tag`: neither rule of `lean_apply_n` applies to a block whose header has a tag
  other than the closure tag;
* `sharedApplication` and `pairWith_sharedDecode`: after one increment of the count of the closure
  (`EmbeddedClosureHeapRelation.increment`), its application to `0` is a shared saturating
  application (`sharedApplyClosure`), and `decode_sharedApplyClosure` gives the count word, other
  than `1`, and the code pointer of `pair` that `lean_apply_1` reads.
* `pairWith_sharedRelease`: after the same increment, `exists_nonfinalRelease` matches the release
  of the closure in `sharedApplication`, which takes the count back to 1, with
  `lean_dec_ref` on the fresh block, keeping the world-indexed state relation, `CountsReady 0` and
  the closure heap relation.
-/

namespace CertiLeanTest.Header.DecodeApply

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd.PairWith

/-- A call relation in which `pair` returns `.tagged 0` and keeps the state. -/
def pairCall (function : Lean.Name) (_ : List CertiLean.Runtime.Value)
    (state returnState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) :
    Prop :=
  function = ``pair ∧ returnState = state ∧ result = .tagged 0

/-- The source state holding the closure `pap pair 1` at address 0, and its address. -/
abbrev closureAllocation : CertiLean.Runtime.State × CertiLean.Runtime.Value :=
  CertiLean.Runtime.State.empty.allocateClosure ``pair 2 [.tagged 1]

/-- The application of `pap pair 1` to `0` is exclusive and saturating for `pairCall`. -/
theorem pairApplication :
    CertiLean.Runtime.exclusiveApplyClosure pairCall closureAllocation.2 [.tagged 0]
      closureAllocation.1 (closureAllocation.1.eraseObject 0) (.tagged 0) :=
  ⟨0, _, ``pair, [.tagged 1], rfl,
    CertiLean.Runtime.State.allocateClosure_lookup _ _ _ _, rfl, rfl, by decide, by decide,
    rfl, rfl, rfl⟩

/-- **The decoded closure block of `pairWith`.** For a code map `code` that sends `pair` to a
pointer, after the C construction of `pap pair 1` from every memory `memory`, `lean_apply_1` on
the fresh block and the tagged `0` reaches the exclusive saturating call of `code pair`. -/
theorem pairWith_decode {code : Lean.Name → Value} {functionBlock : Block}
    {functionOffset : Offset} (codePointer : code ``pair = .pointer functionBlock functionOffset)
    (ids : ProjectionHeaderClight.Identifiers) (composites : CompositeEnvironment)
    (memory : Memory.State) :
    ∃ finalMemory calleeArguments fixedCount,
      ApplyExclusiveCall finalMemory (.pointer memory.nextBlock Offset.zero)
        [.long (taggedWord 0)] (code ``pair) calleeArguments fixedCount := by
  obtain ⟨_, finalMemory, -, -, relation, closures, -, closureRelated⟩ :=
    closure_stateRelation codePointer ids composites memory (digits := .witness) (payload := 1)
      (by decide)
  obtain ⟨_, _, _, _, -, applyCall, -, rfl, -, -⟩ :=
    decode_exclusiveApplyClosure pairApplication relation.runtime.sourceWellFormed closures
      (.cons closureRelated (.cons ⟨.tagged 0 (by decide), trivial⟩ .nil))
  exact ⟨finalMemory, _, _, applyCall⟩

/-- **A block of another kind is not applied.** At a block whose header word has a tag other than
the closure tag, `lean_apply_n` has no rule at any arity, over every program and base runtime: the
exclusive rule frees no such block, and the shared rule does not read it as a closure. -/
theorem not_applied_of_tag {program : CheckedProgram} {base : Runtime.Interface}
    {external : Clight.ExternalFunction} {memory finalMemory : Memory.State} {block : Block}
    {carrier : UInt32} {tag other : Nat} (fits : tag < 256) (different : tag ≠ closureTag)
    (header : memory.load .int32 block 4 = some (.int (setHeaderTagOther carrier tag other)))
    {applied : List Value} {trace : base.Trace} {result : Value} :
    ¬ ClosureApplicationRuntimeLayer.Call program base external
        (.pointer block Offset.zero :: applied) memory trace result finalMemory := by
  have untagged : ¬ ClosureTagRead memory block := by
    rintro ⟨_, read, tagged⟩
    cases header.symm.trans read
    rw [extractBitfield_setHeaderTagOther _ _ _ fits] at tagged
    have same := congrArg UInt32.toNat tagged
    simp only [UInt32.toNat_ofNat', closureTag] at same
    exact different (by unfold closureTag; omega)
  intro call
  cases call with
  | exclusive _ arguments_eq _ call =>
    cases arguments_eq
    obtain ⟨_, _, _, same, _, tagRead, _⟩ := call
    cases same
    exact untagged tagRead
  | shared _ arguments_eq _ _ _ _ tagRead =>
    cases arguments_eq
    exact untagged tagRead

/-- **The free of the closure block of `pairWith` against the source erasure.** For a code map
`code` that sends `pair` to a pointer, after the C construction of `pap pair 1` from every memory
`memory`, the free of the exclusive case of `lean_apply_1` succeeds on the fresh block, and the
world-indexed state relation and the closure heap relation hold of the source state with the
closure at address 0 erased. -/
theorem pairWith_release {code : Lean.Name → Value} {functionBlock : Block}
    {functionOffset : Offset} (codePointer : code ``pair = .pointer functionBlock functionOffset)
    (ids : ProjectionHeaderClight.Identifiers) (composites : CompositeEnvironment)
    (memory : Memory.State) :
    ∃ finalMemory exitMemory,
      ApplyOneExclusiveRelease (.pointer memory.nextBlock Offset.zero) finalMemory exitMemory ∧
        AllocationStateRelation ids
          (LocalBlock
            (ClightSemantics.emptyLocalEnvironment
              (clightModel checked (CertiLean.EndToEnd.dispatcher checked))))
          (BlockAllocation.entry memory.nextBlock).extend (closureAllocation.1.eraseObject 0)
          exitMemory ∧
        EmbeddedClosureHeapRelation (BlockAllocation.entry memory.nextBlock).extend.embedding code
          (closureAllocation.1.eraseObject 0).heap exitMemory := by
  obtain ⟨_, finalMemory, -, -, relation, closures, -, closureRelated⟩ :=
    closure_stateRelation codePointer ids composites memory (digits := .witness) (payload := 1)
      (by decide)
  have lookup := CertiLean.Runtime.State.allocateClosure_lookup
    CertiLean.Runtime.State.empty ``pair 2 [.tagged 1]
  have block_eq := (EmbeddedValueRelation.heap_iff.mp closureRelated).2
  obtain ⟨exitMemory, freeing⟩ :=
    (closures 0 _ ``pair 2 [.tagged 1] lookup rfl).exists_applyOneExclusiveRelease
      nofun (show closureAllocationBytes 1 < 2 ^ 64 by decide) (Memory.State.AgreesAt.refl _ _)
  obtain ⟨erased, keeps⟩ := ApplyOneExclusiveRelease.release relation.runtime lookup freeing
  exact ⟨finalMemory, exitMemory, by rw [block_eq]; exact freeing, erased,
    keeps _ (EmbeddedClosureHeapRelation.keepsRelease code) closures⟩

/-- The heap of `closureAllocation` holds the closure at address 0 only. -/
private theorem closuresOnly :
    ∀ address object, closureAllocation.1.heap address = some object →
      ∃ function arity fixedArgs, object.payload = .closure function arity fixedArgs := by
  intro address object lookup
  by_cases zero : address = 0
  · subst zero
    have known := CertiLean.Runtime.State.allocateClosure_lookup
      CertiLean.Runtime.State.empty ``pair 2 [.tagged 1]
    obtain rfl := Option.some.inj (lookup.symm.trans known)
    exact ⟨``pair, 2, [.tagged 1], rfl⟩
  · simp [CertiLean.Runtime.State.allocateClosure, CertiLean.Runtime.State.allocate,
      CertiLean.Runtime.Heap.insert, zero, CertiLean.Runtime.State.empty,
      CertiLean.Runtime.Heap.empty] at lookup

/-- **The fixed-argument increments of the closure of `pairWith`.** For a code map `code` that
sends `pair` to a pointer, after the C construction of `pap pair 1` from every memory `memory`, the
increments of the fixed arguments of `lean_apply_1` (the tagged `1`) reach a memory where the
world-indexed state relation and `CountsReady 0` hold of the source state. -/
theorem pairWith_fixedIncrements {code : Lean.Name → Value} {functionBlock : Block}
    {functionOffset : Offset} (codePointer : code ``pair = .pointer functionBlock functionOffset)
    (ids : ProjectionHeaderClight.Identifiers) (composites : CompositeEnvironment)
    (memory : Memory.State) :
    ∃ finalMemory callMemory,
      ClosureApplicationRuntimeLayer.FixedIncrements finalMemory [.long (taggedWord 1)]
          callMemory ∧
        AllocationStateRelation ids
          (LocalBlock
            (ClightSemantics.emptyLocalEnvironment
              (clightModel checked (CertiLean.EndToEnd.dispatcher checked))))
          (BlockAllocation.entry memory.nextBlock).extend closureAllocation.1 callMemory ∧
        CountsReady 0 (BlockAllocation.entry memory.nextBlock).extend closureAllocation.1
          callMemory := by
  obtain ⟨_, finalMemory, -, -, relation, closures, -, -⟩ :=
    closure_stateRelation codePointer ids composites memory (digits := .witness) (payload := 1)
      (by decide)
  obtain ⟨callMemory, increments, incremented, counts, -, -⟩ :=
    exists_fixedIncrements relation.runtime (closures.countsReady closuresOnly)
      (.cons (.taggedChecked 1 1 _) (.nil _)) (.cons ⟨.tagged 1 (by decide), trivial⟩ .nil)
  exact ⟨finalMemory, callMemory, increments, incremented, counts⟩

/-- The closure `pap pair 1` at address 0 with count 2. -/
abbrev sharedClosure : CertiLean.Runtime.HeapObject :=
  (CertiLean.Runtime.HeapObject.initialClosure ``pair 2 [.tagged 1]).withReferences
    (.singleThreaded 2)

/-- The source state of `closureAllocation` with the closure count raised to 2. -/
abbrev sharedState : CertiLean.Runtime.State :=
  { closureAllocation.1 with heap := closureAllocation.1.heap.insert 0 sharedClosure }

/-- The application of the closure at address 0 of `sharedState` to `0` is shared and saturating
for `pairCall`: the release before the call takes the count back to 1. -/
theorem sharedApplication :
    CertiLean.Runtime.sharedApplyClosure pairCall (.heap 0) [.tagged 0] sharedState
      (sharedState.replaceObject 0 (sharedClosure.withReferences (.singleThreaded 1)))
      (.tagged 0) := by
  have lookup : sharedState.heap 0 = some sharedClosure :=
    CertiLean.Runtime.Heap.insert_self closureAllocation.1.heap 0 sharedClosure
  refine ⟨0, sharedClosure, ``pair, [.tagged 1], sharedState, _, rfl, lookup, ?_, rfl,
    by decide, by decide, .cons (.taggedChecked 1 1 _) (.nil _),
    .tail (.nonfinal lookup rfl) (.refl _ _), rfl, rfl, rfl⟩
  intro equal
  injection equal with equal
  omega

/-- **The decoded shared closure block of `pairWith`.** For a code map `code` that sends `pair` to
a pointer, after the C construction of `pap pair 1` from every memory `memory` and the C increment
of its count, `lean_apply_1` on the fresh block reads a count word other than `1` and the code
pointer of `pair`. -/
theorem pairWith_sharedDecode {code : Lean.Name → Value} {functionBlock : Block}
    {functionOffset : Offset} (codePointer : code ``pair = .pointer functionBlock functionOffset)
    (ids : ProjectionHeaderClight.Identifiers) (composites : CompositeEnvironment)
    (memory : Memory.State) :
    ∃ laterMemory : Memory.State, ∃ count,
      laterMemory.load .int32 memory.nextBlock 0 = some (.int count) ∧ count ≠ 1 ∧
        laterMemory.load .int64 memory.nextBlock 8 = some (code ``pair) := by
  obtain ⟨_, finalMemory, -, -, relation, closures, -, closureRelated⟩ :=
    closure_stateRelation codePointer ids composites memory (digits := .witness) (payload := 1)
      (by decide)
  have lookup := CertiLean.Runtime.State.allocateClosure_lookup
    CertiLean.Runtime.State.empty ``pair 2 [.tagged 1]
  have block := closures 0 _ ``pair 2 [.tagged 1] lookup rfl
  obtain ⟨_, read, -⟩ := block.rcRead
  obtain ⟨laterMemory, effect⟩ :=
    RefCountRuntimeLayer.exists_incrementMemory (n := 1) read (block.countWritable nofun)
  have one : (1 : USize).toNat = 1 := USize.toNat_one
  have small : (1 : USize) ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX := by
    rw [USize.le_iff_toNat_le, one, CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]
    decide
  have incremented := closures.increment
    (fun _ _ found => relation.runtime.heapAddressBelow found) lookup small effect
  rw [one] at incremented
  have sharedClosures :
      EmbeddedClosureHeapRelation (BlockAllocation.entry memory.nextBlock).extend.embedding code
        sharedState.heap laterMemory := incremented
  obtain ⟨_, function, _, _, _, _, count, closure_eq, countRead, notOne, -, -, -, -,
      functionRead, -, -, -, -, rfl, -, -⟩ :=
    decode_sharedApplyClosure sharedApplication sharedClosures
      (.cons closureRelated (.cons ⟨.tagged 0 (by decide), trivial⟩ .nil))
  injection closure_eq with block_eq
  rw [← block_eq] at countRead functionRead
  exact ⟨laterMemory, count, countRead, notOne, functionRead⟩

/-- **The release of the shared closure block of `pairWith`.** For a code map `code` that sends
`pair` to a pointer, after the C construction of `pap pair 1` from every memory `memory` and the C
increment of its count to 2, `exists_nonfinalRelease` matches the source release of the shared
application `sharedApplication` (the count goes back to 1) with `lean_dec_ref` on the fresh block.
The world-indexed state relation, `CountsReady 0` and the closure heap relation hold of the final
source state of `sharedApplication` in the memory after the release. -/
theorem pairWith_sharedRelease {code : Lean.Name → Value} {functionBlock : Block}
    {functionOffset : Offset} (codePointer : code ``pair = .pointer functionBlock functionOffset)
    (ids : ProjectionHeaderClight.Identifiers) (composites : CompositeEnvironment)
    (memory : Memory.State) :
    ∃ laterMemory finalMemory : Memory.State,
      DecRefRuntimeLayer.Release laterMemory memory.nextBlock finalMemory ∧
        AllocationStateRelation ids
          (LocalBlock
            (ClightSemantics.emptyLocalEnvironment
              (clightModel checked (CertiLean.EndToEnd.dispatcher checked))))
          (BlockAllocation.entry memory.nextBlock).extend
          (sharedState.replaceObject 0 (sharedClosure.withReferences (.singleThreaded 1)))
          finalMemory ∧
        CountsReady 0 (BlockAllocation.entry memory.nextBlock).extend
          (sharedState.replaceObject 0 (sharedClosure.withReferences (.singleThreaded 1)))
          finalMemory ∧
        EmbeddedClosureHeapRelation (BlockAllocation.entry memory.nextBlock).extend.embedding code
          (sharedState.replaceObject 0 (sharedClosure.withReferences (.singleThreaded 1))).heap
          finalMemory := by
  obtain ⟨_, constructedMemory, -, -, relation, closures, -, closureRelated⟩ :=
    closure_stateRelation codePointer ids composites memory (digits := .witness) (payload := 1)
      (by decide)
  have lookup := CertiLean.Runtime.State.allocateClosure_lookup
    CertiLean.Runtime.State.empty ``pair 2 [.tagged 1]
  have block := closures 0 _ ``pair 2 [.tagged 1] lookup rfl
  obtain ⟨_, read, -⟩ := block.rcRead
  obtain ⟨laterMemory, effect⟩ :=
    RefCountRuntimeLayer.exists_incrementMemory (n := 1) read (block.countWritable nofun)
  have one : (1 : USize).toNat = 1 := USize.toNat_one
  have small : (1 : USize) ≤ CertiLean.Runtime.RcModel.LEAN_RC_INC_MAX := by
    rw [USize.le_iff_toNat_le, one, CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]
    decide
  have step :
      CertiLean.Runtime.Increment (.heap 0) (1 : USize).toNat true false
        closureAllocation.1 sharedState := by
    rw [one]
    exact .heap lookup
  have target :
      IncrementTarget (BlockAllocation.entry memory.nextBlock).extend (.heap 0) 1
        constructedMemory laterMemory := effect
  have sharedRelation := relation.runtime.increment small step target
  have sharedCounts :=
    (closures.countsReady closuresOnly).increment_zero relation.runtime small step target
  have incremented := closures.increment
    (fun _ _ found => relation.runtime.heapAddressBelow found) lookup small effect
  rw [one] at incremented
  have sharedClosures :
      EmbeddedClosureHeapRelation (BlockAllocation.entry memory.nextBlock).extend.embedding code
        sharedState.heap laterMemory := incremented
  have sharedLookup : sharedState.heap 0 = some sharedClosure :=
    CertiLean.Runtime.Heap.insert_self closureAllocation.1.heap 0 sharedClosure
  obtain ⟨finalMemory, decRef, finalRelation, finalCounts, -, keeps⟩ :=
    exists_nonfinalRelease sharedRelation sharedCounts sharedLookup (fun final => nomatch final)
      (CertiLean.Runtime.ReferenceDecrement.nonfinal (check := false) sharedLookup rfl)
  have block_eq := (EmbeddedValueRelation.heap_iff.mp closureRelated).2
  injection block_eq with block_eq
  exact ⟨laterMemory, finalMemory, by rw [block_eq]; exact decRef, finalRelation, finalCounts,
    keeps _ (EmbeddedClosureHeapRelation.keepsDecrement code) sharedClosures⟩

/-- info: #assert_axioms: checked 7, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms pairApplication pairWith_decode pairWith_release pairWith_fixedIncrements
  sharedApplication pairWith_sharedDecode pairWith_sharedRelease

end CertiLeanTest.Header.DecodeApply
