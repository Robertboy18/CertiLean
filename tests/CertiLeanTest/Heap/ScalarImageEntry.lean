/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanTest.Heap.CoveredJoinsCheck

/-!
# The claim of `setCount` on a placed record with a scalar byte

`setCount f v` (`{ f with n := v }` on `Flagged`, whose `Bool` field Lean stores as a scalar
byte) compiles to a body that reads the byte of `f` (`sproj[1, 0] f`), declares a reset block of
`f`, and switches on `isShared f`. certify takes it by the covered route with scalar field reads
(`CoveredJoinsCheck`): `setCount.certified.refines` is `CoveredScalarJoinsEntryRefines` at the
layout `⟨0, 1, 0, 1⟩` of `Flagged` (tag 0, one object field, no `size_t` field, one scalar
byte), which holds for every program that passes the check of the route.

`flaggedArguments` is the record `{ n := 5, b := true }` placed by a heap image, with the layout
of the compiler: one object field (the tagged `5`) and the scalar byte `1`, and the tagged `7`
for `v`. `setCount_entry` discharges every premise of the claim at these arguments in every
initial memory and applies it to the terminating source run `setCount_sourceRun`: the byte read
finds `1` in the source heap, the record is unshared, so the fast arm stores `7` in the object
field and returns the record. It gives the world of the boundary, the relation of the scalar
fields of the source heap to the placed memory (`ScalarHeapReady`), whose byte at offset 16 of
the record block is `1`, and the Clight run of the generated function to the related result.

`sizedArguments` places a record with a `size_t` field and a scalar byte (the layout
`⟨0, 1, 1, 1⟩` of a structure with a `Nat`, a `USize` and a `Bool` field); `sized_placement`
reads the word `5` at offset 16 and the byte `1` at offset 24 of its block from the world of
the boundary of every placement (`HeapBoundary.of_imageArguments`).

These are examples: `CoveredScalarJoinsEntryRefines` comes from one proof for every body that
passes the check, and `HeapBoundary.of_imageArguments` holds for every well-formed image.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EndToEnd CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

namespace CertiLeanTest.Heap.ScalarImageEntry

open CertiLeanTest.Heap.CoveredJoinsCheck (setCount setCountCode setCountParams setCount_value
  setCount_params)

/-- The checked program of the claim of `setCount`. -/
noncomputable abbrev setCountProgram :=
  setCount.certified.input.headerProgram setCount.certified.inline_closure

/-- The runtime interface of the claim of `setCount`. -/
noncomputable abbrev setCountRuntime :=
  setCount.certified.input.headerRuntime setCount.certified.inline_closure

/-- The C parameter types of the generated function: two object pointers. -/
theorem setCount_parameterTypes :
    setCount.certified.input.function.parameters.map Prod.snd = [objectType, objectType] := by
  kernel_rfl

/-- The record `{ n := 5, b := true }` at the layout of `Flagged` (the object field `5`, no
`size_t` field, the scalar byte `1`), and the arguments `f` (the record) and `v` (the tagged
`7`). -/
def flaggedArguments : ImageArguments where
  image := [⟨0, [.tagged 5], [], [1]⟩]
  values := [.ref 0, .tagged 7]
  wellFormed := by
    simp [HeapImage.WellFormed, HeapImage.WellFormedFrom, ConstructorImage.WellFormed,
      ImageValue.WellFormed, CertiLean.Runtime.smallNatBound, CertiLean.RuntimeLimits.lean64]
  valuesWellFormed := by
    simp [ImageValue.WellFormed, CertiLean.Runtime.smallNatBound,
      CertiLean.RuntimeLimits.lean64]

/-- The source primitives of the claim of `setCount`. -/
noncomputable abbrev setCountPrimitives : CertiLean.Runtime.Primitives :=
  CertiLean.Source.Model.prims.withPartialApply
    (CertiLean.GlobalInfo.ofDecls [setCount.certified.input.declaration])

/-- The model of the body of `setCount` in the claim: the calls are the closed calls of the
module of `setCount`. -/
noncomputable abbrev setCountModel : RuntimeModel :=
  Source.withCall (CertiLean.Runtime.model setCountPrimitives)
    (Source.closedCall [setCount.certified.input.declaration] setCountPrimitives.call
      Source.Model.enter Source.Model.leave)

/-- **A source run of the body of `setCount` on the placed record.** Entered with the record
and the tagged `7` in the source state of the image, the body reads the scalar byte `1` of the
record, finds the record unshared, releases its object field `5`, jumps to the reset block,
stores `7` in the object field and returns the record. -/
theorem setCount_sourceRun :
    ∃ entryState bodyState,
      bindParams (CertiLean.Runtime.model setCountPrimitives)
          setCount.certified.input.declaration.params.toList flaggedArguments.sources
          (Source.Model.enter flaggedArguments.image.source) = some entryState ∧
        Exec setCountModel .empty entryState setCountCode (.returned (.heap 0) bodyState) := by
  rw [setCount_params]
  exact ⟨_, _, rfl,
    .letStep
      (.scalarProjection rfl
        (CertiLean.Runtime.ScalarProjection.constructor (scalar := .uint8 1) rfl rfl rfl rfl
          rfl (by decide) rfl))
      (.joinPoint
        (.letStep (.isShared rfl (CertiLean.Runtime.IsShared.heap rfl))
          (.cases rfl rfl rfl
            (.letStep
              (.objectProjection rfl
                (CertiLean.Runtime.ObjectProjection.constructor rfl rfl rfl))
              (.decrement rfl (CertiLean.Runtime.ReferenceDecrement.taggedChecked _ _ rfl _)
                (.jump rfl (.cons (.fvar rfl) (.cons (.fvar rfl) .nil)) rfl
                  (.joinPoint
                    (.cases rfl rfl rfl
                      (.objectSet rfl (.fvar rfl)
                        (CertiLean.Runtime.ObjectSet.constructor rfl rfl (by decide) trivial)
                        (.jump rfl (.cons (.fvar rfl) .nil) rfl (.return rfl)))))))))))⟩

/-- The run of `setCount_sourceRun` is a closed call of `setCount` in its module. -/
theorem setCount_closedCall :
    ∃ finalState,
      Source.closedCall (rt := CertiLean.Runtime.model setCountPrimitives)
        [setCount.certified.input.declaration] setCountPrimitives.call Source.Model.enter
        Source.Model.leave setCount.certified.input.declaration.name flaggedArguments.sources
        flaggedArguments.image.source finalState (.heap 0) := by
  obtain ⟨_, _, bound, run⟩ := setCount_sourceRun
  exact ⟨_, Source.closedCall_body (List.mem_singleton_self _) setCount_value bound run⟩

/--
**The claim of `setCount` on the placed record (compiler IR → C refinement).** In every initial memory, the
premises of `setCount.certified.refines` hold at `flaggedArguments` and headroom 0, and the claim
gives a world of the boundary of the placed image, in which the scalar fields of the source heap
are related to the placed memory (`ScalarHeapReady`) and the scalar byte of the record reads `1`
at offset 16 of its block; the source run `setCount_closedCall` returns the record, and from
every call continuation the generated function steps on Clight from its entry on the placed
arguments to a return of a value related to the record, in a world extending that one.
-/
theorem setCount_entry (initialMemory : Memory.State) :
    ∃ allocation,
      HeapBoundary Program.GeneratedMainInlineHeader.identifiers.projection
          (LocalBlock HeapImage.noLocals) (fun _ => none) 0 allocation
          flaggedArguments.image.source (flaggedArguments.image.target initialMemory).1 ∧
        ScalarHeapReady allocation flaggedArguments.image.source
          (flaggedArguments.image.target initialMemory).1 ∧
        (flaggedArguments.image.target initialMemory).1.load .int8Unsigned
            (allocation.embedding 0) 16 = some (.int (1 : UInt8).toUInt32) ∧
        ∀ {continuation : ClightSemantics.Continuation
            (clightModel setCountProgram setCountRuntime)},
          continuation.IsCall →
          ∃ resultValue finalMemory finalAllocation traces,
            ClightSemantics.Steps
                (clightModel setCountProgram setCountRuntime)
                (Clight1FunctionEntry setCountProgram setCountRuntime)
                (.calling (.internal setCount.certified.input.function)
                  (flaggedArguments.targets initialMemory) continuation
                  (flaggedArguments.image.target initialMemory).1)
                traces
                (.returning resultValue continuation.callContinuation finalMemory) ∧
              allocation.Extends finalAllocation ∧
              finalAllocation.ValueRelation (.heap 0) resultValue := by
  have typed :
      ParametersTyped setCount.certified.input.declaration.params.toList
        flaggedArguments.sources := by
    rw [setCount_params]
    exact .cons (.heap _ _ (by kernel_rfl)) (.cons (.tagged 7 _ (by kernel_rfl)) .nil)
  have fits : ∀ payload, ImageValue.tagged payload ∈ flaggedArguments.values →
      payload < UInt32.size := by
    intro payload member
    simp [flaggedArguments] at member
    subst member
    decide
  have fieldsFit : ∀ object ∈ flaggedArguments.image, ∀ payload,
      ImageValue.tagged payload ∈ object.objectFields → payload < UInt32.size := by
    intro object member payload field
    simp [flaggedArguments] at member
    subst member
    simp at field
    subst field
    decide
  have shapes : ∀ parameter argument,
      (parameter, argument) ∈
          setCount.certified.input.declaration.params.toList.zip flaggedArguments.sources →
        ∀ layouts, setCount.certified.layouts parameter.fvarId = some layouts →
          ObjectShape.Holds flaggedArguments.image.source.heap (.constructor layouts)
            argument := by
    rw [setCount_params]
    intro parameter argument member layouts found
    simp only [flaggedArguments, ImageArguments.sources, List.map, List.zip, List.zipWith,
      List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
    rcases member with ⟨first, rfl⟩ | ⟨-, rfl⟩
    · have known : setCount.certified.layouts parameter.fvarId = some [⟨0, 1, 0, 1⟩] := by
        rw [first]
        kernel_rfl
      rw [known] at found
      cases found
      exact .constructorHeap _ 0 _ rfl ⟨0, 1, 0, 1⟩ (List.mem_singleton_self _)
        ⟨rfl, _, _, _, rfl, rfl, rfl, rfl⟩
    · exact .constructorTagged _ 7 (by decide)
  have unshared :
      Source.Ownership.Invariant.ImageUnshared flaggedArguments.image
        (CertiLean.Runtime.ownedArguments
          (setCount.certified.input.declaration.params.toList.map (·.borrow))
          flaggedArguments.values) := by
    rw [setCount_params]
    unfold Source.Ownership.Invariant.ImageUnshared
    decide +kernel
  have casted :
      ArgumentsCasted setCountProgram
        setCountRuntime
        (flaggedArguments.image.target initialMemory).1
        (setCount.certified.input.function.parameters.map Prod.snd)
        (flaggedArguments.targets initialMemory) := by
    rw [setCount_parameterTypes]
    exact
      .cons
        (Scalar.cast_canonical (Memory.scalarContext setCountProgram.composites)
          (memory := (flaggedArguments.image.target initialMemory).1)
          (show Scalar.CanonicalFor objectType (.pointer initialMemory.nextBlock Offset.zero)
            from trivial))
        (.cons
          (Scalar.cast_canonical (Memory.scalarContext setCountProgram.composites)
            (memory := (flaggedArguments.image.target initialMemory).1)
            (show Scalar.CanonicalFor objectType (.long (taggedWord 7)) from trivial))
          .nil)
  obtain ⟨allocation, boundary, scalarHeap, run⟩ :=
    setCount.certified.refines flaggedArguments initialMemory (headroom := 0) (by decide) typed
      fits fieldsFit shapes (fun _ _ _ _ found => nomatch found) unshared casted
  obtain ⟨_, call⟩ := setCount_closedCall
  exact ⟨allocation, boundary, scalarHeap,
    (scalarHeap 0 _ [.tagged 5] [] [1] rfl rfl).scalarRead 0 1 rfl,
    fun isCall => run call isCall⟩

/-- A record with a `Nat`, a `USize` and a `Bool` field at the layout `⟨0, 1, 1, 1⟩`: the
object field `3`, the `size_t` field `5` and the scalar byte `1`, as the argument of a call. -/
def sizedArguments : ImageArguments where
  image := [⟨0, [.tagged 3], [5], [1]⟩]
  values := [.ref 0]
  wellFormed := by
    simp [HeapImage.WellFormed, HeapImage.WellFormedFrom, ConstructorImage.WellFormed,
      ImageValue.WellFormed, CertiLean.Runtime.smallNatBound, CertiLean.RuntimeLimits.lean64]
  valuesWellFormed := by simp [ImageValue.WellFormed]

/-- **The `size_t` field and the scalar byte of a placed record.** For every identifier set,
every initial memory and every headroom with `1 + headroom < 2 ^ 31`, some world carries the
`HeapBoundary` of the image of `sizedArguments`, relates the argument to its C value, and the
block of the record reads the word `5` at offset 16 and the byte `1` at offset 24
(`HeapBoundary.of_imageArguments`). -/
theorem sized_placement (ids : ProjectionHeaderClight.Identifiers)
    (initialMemory : Memory.State) {headroom : Nat} (room : 1 + headroom < 2 ^ 31) :
    ∃ allocation,
      HeapBoundary ids (LocalBlock HeapImage.noLocals) (fun _ => none) headroom allocation
          sizedArguments.image.source (sizedArguments.image.target initialMemory).1 ∧
        allocation.ArgumentsRelation sizedArguments.sources
          (sizedArguments.targets initialMemory) ∧
        (sizedArguments.image.target initialMemory).1.load .int64 (allocation.embedding 0) 16 =
          some (.long 5) ∧
        (sizedArguments.image.target initialMemory).1.load .int8Unsigned
            (allocation.embedding 0) 24 = some (.int (1 : UInt8).toUInt32) := by
  obtain ⟨allocation, boundary, related, scalarHeap⟩ :=
    HeapBoundary.of_imageArguments ids sizedArguments initialMemory room
  have relation := scalarHeap 0 _ [.tagged 3] [5] [1] rfl rfl
  exact ⟨allocation, boundary, related, relation.usizeRead 0 5 rfl,
    relation.scalarRead 0 1 rfl⟩

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms setCount_sourceRun setCount_entry sized_placement

end CertiLeanTest.Heap.ScalarImageEntry
