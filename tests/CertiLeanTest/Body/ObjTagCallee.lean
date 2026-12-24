/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Body.ObjTagCallee
import CertiLean.EndToEnd.EntryCheck.Calls
import CertiLean.ToClight.Header.Inline.LP64ByteTag

/-!
# Instances of the premises of the tag callee run

`ObjectTagCalleeRuns.of_headers` assumes the header tag relation at every entry (`headers`) and a
discriminant of any kind in every state of the invariant (`discriminants`). The examples below give
`headers` when the relation is one of the entry premises, and on a heap of constructors and
closures from the closure heap relation among the entry premises (as in the closure simulations,
whose entry premises hold it); and `discriminants` for a local that reads the tagged scalar `0`, a
heap object of the state, or a constructor value. They hold for every program, runtime, invariant,
list of entry premises and local.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.GeneratedMain

variable {program : CheckedProgram} {base : Runtime.Interface}
  {ids : InlineHeaderClight.Identifiers} {projectionIds : ProjectionHeaderClight.Identifiers}
  {invariant : Runtime.State → Prop}
  {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
  {discriminant : FVarId}

/-- `headers` when the header tag relation is the first entry premise. -/
example (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (discriminants :
      ∀ (sourceState : Runtime.State) (value : Runtime.Value),
        invariant sourceState →
        sourceState.read discriminant = some value →
        ObjectHeaderDiscriminant sourceState value) :
    ObjectTagCalleeRuns program base ids projectionIds invariant
      ((fun allocation sourceState memory =>
        EmbeddedHeaderHeapRelation allocation.embedding sourceState.heap memory) :: premises)
      discriminant :=
  .of_headers slice (fun _ _ _ _ _ held _ => held _ (.head _)) discriminants

/-- `headers` on a heap of constructors and closures (`ConstructorClosureHeap`) in every state of
the invariant, when the closure heap relation at the code map `code` is the first entry premise:
the constructor heap relation of the world and the closure heap relation give it
(`EmbeddedHeaderHeapRelation.ofConstructorsClosures`). -/
example {code : Lean.Name → Value} (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (kinds : ∀ sourceState, invariant sourceState → ConstructorClosureHeap sourceState.heap)
    (discriminants :
      ∀ (sourceState : Runtime.State) (value : Runtime.Value),
        invariant sourceState →
        sourceState.read discriminant = some value →
        ObjectHeaderDiscriminant sourceState value) :
    ObjectTagCalleeRuns program base ids projectionIds invariant
      ((fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory) :: premises)
      discriminant :=
  .of_headers slice
    (fun _ _ sourceState _ holds held relation =>
      .ofConstructorsClosures relation.constructors (held _ (.head _)) (kinds sourceState holds))
    discriminants

/-- `kinds` at the invariant of an empty heap. -/
example : ∀ sourceState : Runtime.State, sourceState.heap = CertiLean.Runtime.Heap.empty →
    ConstructorClosureHeap sourceState.heap :=
  fun _ empty => empty ▸ ConstructorClosureHeap.empty

/-- `discriminants` at the invariant that `discriminant` reads the tagged scalar `0`. -/
example : ∀ (sourceState : Runtime.State) (value : Runtime.Value),
    sourceState.read discriminant = some (.tagged 0) →
    sourceState.read discriminant = some value →
    ObjectHeaderDiscriminant sourceState value := by
  intro _ _ fixed read
  rw [fixed] at read
  cases read
  exact .tagged 0 (by decide)

/-- `discriminants` at the invariant that `discriminant` reads a heap object of the state. -/
example : ∀ (sourceState : Runtime.State) (value : Runtime.Value),
    (∃ address object, sourceState.read discriminant = some (.heap address) ∧
      sourceState.heap address = some object) →
    sourceState.read discriminant = some value →
    ObjectHeaderDiscriminant sourceState value := by
  intro _ _ ⟨address, object, fixed, lookup⟩ read
  rw [fixed] at read
  cases read
  exact .heap address object lookup

/-- `discriminants` from a constructor value in every state of the invariant (the premise of
`ObjectTagCalleeRuns.of_shape`). -/
example
    (discriminantShape :
      ∀ (sourceState : Runtime.State) (value : Runtime.Value),
        invariant sourceState →
        sourceState.read discriminant = some value →
        ObjectTagDiscriminant sourceState value) :
    ∀ (sourceState : Runtime.State) (value : Runtime.Value),
      invariant sourceState →
      sourceState.read discriminant = some value →
      ObjectHeaderDiscriminant sourceState value :=
  fun sourceState value holds read =>
    .of_objectTag (discriminantShape sourceState value holds read)

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLeanTest.OriginalObjectTag

open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EndToEnd.EntryCheck.Calls CertiLean.EmitC

private def checkedTag (arguments : List Value) : Option Value :=
  let ids := ByteTagCaller.lp64Ids
  let tag := GeneratedMain.Clight1Header.objectTagFunction ids.tag
  (nestedFrame? CompositeEnvironment.empty tag arguments).bind fun reader =>
    runStmt (loweredFunction (OriginalImmediateHeader.definitions ids)) CompositeEnvironment.empty
      48 tag reader [] tag.body []

example : checkedTag [.long 7] = some (.int 3) := by kernel_rfl
example : checkedTag [.long 1] = some (.int 0) := by kernel_rfl
example : checkedTag [] = none := by kernel_rfl
example : checkedTag [.pointer .one 0] = none := by kernel_rfl

#print axioms computes_of_nestedFrame
#print axioms runStmt_sound

end CertiLeanTest.OriginalObjectTag
