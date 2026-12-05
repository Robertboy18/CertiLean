/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.FirstExport.Body
import LeanCodegen.Simulation.Concrete.RootEntry
import LeanCodegen.Simulation.Concrete.Data.ProjLetFact

/-!
# The pair argument of `firstExport`

The argument `(o, n) : Option UInt32 × UInt32` of `firstExport` as a heap image
(`argumentImage`): the image `objectImage o` of `o`, followed by the pair, a constructor with
tag 0 whose object fields are the argument of `o` and `lean_box(n)`.

* `exists_entryRelation`: at the entry of a generated function called on the memory of the
  image, `entryState o n` (the image's source state with `p` bound to the pair) is related to
  the entry memory in some world that represents the source argument and its first field by
  their C values, for every `o`, `n` and initial memory; an instance of
  `GeneratedFunctionStateRelation.ofHeapImage`.
* `entryState_pairObject`: at the entry, `p` is a `PairObject` whose first field is the source
  argument of `o` and whose first field, if it is an object, has count 1.
* `pairCell_of_projection`: after `let fst := p.0` from a state with a `PairObject` at `p`,
  `PairCell p fst 1` holds, the fact at which `tailRecursive` simulates the rest of the body;
  this is the `transport` premise of `projectionLetFactRecursive` for `firstExport`.
* `bodyRecursive`: the whole body, `let fst := p.0` by `projectionLetFactRecursive` and the
  rest by `tailRecursive` with the release certificate `DropExport.releaseHeader`, from the
  fact `CountsAbove (fun _ => 0) ∧ PairObject p field 1`; `emittedProgram` gives the
  generated-main helpers of `checked` that the projection step calls.
-/

namespace LeanCodegen.EndToEnd.FirstExport

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/--
The heap image and argument of `(o, n) : Option UInt32 × UInt32`: the image of `o` followed by
the pair, with tag 0 and the object fields `(objectImage o).2` and `lean_box(n)`; the argument
is a reference to the pair.
-/
def argumentImage (o : Option UInt32) (n : UInt32) : HeapImage × ImageValue :=
  ((objectImage o).1 ++ [⟨0, [(objectImage o).2, .tagged n.toNat]⟩],
    .ref (objectImage o).1.length)

/-- The image of `(o, n)` and its argument are well-formed. -/
theorem argumentImage_wellFormed (o : Option UInt32) (n : UInt32) :
    (argumentImage o n).1.WellFormed ∧
      (argumentImage o n).2.WellFormed (argumentImage o n).1.length := by
  have bound := n.toNat_lt
  cases o with
  | none =>
      simp [argumentImage, objectImage, HeapImage.WellFormed, HeapImage.WellFormedFrom,
        ConstructorImage.WellFormed, ImageValue.WellFormed,
        LeanCodegen.Runtime.smallNatBound, LeanCodegen.RuntimeLimits.lean64] <;>
        omega
  | some m =>
      have mBound := m.toNat_lt
      simp [argumentImage, objectImage, HeapImage.WellFormed, HeapImage.WellFormedFrom,
        ConstructorImage.WellFormed, ImageValue.WellFormed,
        LeanCodegen.Runtime.smallNatBound, LeanCodegen.RuntimeLimits.lean64] <;>
        omega

/-- The first field `(objectImage o).2` of the pair is well-formed among the image objects. -/
theorem argumentImage_field_wellFormed (o : Option UInt32) (n : UInt32) :
    (objectImage o).2.WellFormed (argumentImage o n).1.length := by
  cases o <;>
    simp [argumentImage, objectImage, ImageValue.WellFormed, LeanCodegen.Runtime.smallNatBound,
      LeanCodegen.RuntimeLimits.lean64]

/-- The source state at the entry of `firstExport` on `(o, n)`: `p` reads the argument. -/
def entryState (o : Option UInt32) (n : UInt32) : LeanCodegen.Runtime.State :=
  (argumentImage o n).1.source.write (uniqFVarId 1) (argumentImage o n).2.source

/-- The emitter context gives the parameter `p` the impure type `obj`. -/
codegen_certificate localType (name := directContext_localType) (fvar := uniqFVarId 1) (type := obj)

/-- `obj` is emitted as `lean_object *`. -/
theorem obj_emission : Direct.ofImpureType obj = .ok Surface.CType.leanObjectPointer := by
  kernel_rfl

/-- The source state of the image of `(o, n)` binds no local. -/
theorem argumentImage_source_locals (o : Option UInt32) (n : UInt32) (fvarId : FVarId) :
    (argumentImage o n).1.source.locals fvarId = none := by
  cases o <;> rfl

/-- The only local of `entryState o n` is `p`, bound to the pair. -/
theorem entryState_read {o : Option UInt32} {n : UInt32} {fvarId : FVarId}
    {value : LeanCodegen.Runtime.Value}
    (read : (entryState o n).read fvarId = some value) :
    fvarId = uniqFVarId 1 ∧ value = (argumentImage o n).2.source := by
  simp only [entryState, LeanCodegen.Runtime.State.write,
    LeanCodegen.Runtime.State.read] at read
  split at read
  · next sameName =>
      refine ⟨?_, (Option.some.inj read).symm⟩
      cases fvarId
      exact congrArg FVarId.mk sameName
  · rw [argumentImage_source_locals] at read
    cases read

/-- Every local of `entryState o n` has a generated value of its emitted type. -/
theorem entryState_typed (o : Option UInt32) (n : UInt32) :
    SourceStateTyped directContext (entryState o n) := by
  intro localId sourceValue read
  obtain ⟨rfl, rfl⟩ := entryState_read read
  exact ⟨obj, directContext_localType, .heap _ obj obj_emission⟩

/--
Every object of the source heap of the image of `(o, n)` is at an address below the image
length and is a constructor with single-threaded count 1.
-/
theorem argumentImage_source_heap {o : Option UInt32} {n : UInt32}
    {address : Nat} {object : LeanCodegen.Runtime.HeapObject}
    (lookup : (argumentImage o n).1.source.heap address = some object) :
    address < (argumentImage o n).1.length ∧
      (∃ objectFields usizeFields scalarBytes,
        object.payload = .constructor objectFields usizeFields scalarBytes) ∧
      object.header.references = .singleThreaded 1 := by
  cases o with
  | none =>
      simp [argumentImage, objectImage, HeapImage.source, HeapImage.sourceFrom,
        LeanCodegen.Runtime.State.allocateConstructor,
        LeanCodegen.Runtime.State.allocate, LeanCodegen.Runtime.State.empty,
        LeanCodegen.Runtime.Heap.insert, LeanCodegen.Runtime.Heap.empty] at lookup
      obtain ⟨rfl, rfl⟩ := lookup
      exact ⟨by simp [argumentImage, objectImage], ⟨_, _, _, rfl⟩, rfl⟩
  | some m =>
      simp [argumentImage, objectImage, HeapImage.source, HeapImage.sourceFrom,
        LeanCodegen.Runtime.State.allocateConstructor,
        LeanCodegen.Runtime.State.allocate, LeanCodegen.Runtime.State.empty,
        LeanCodegen.Runtime.Heap.insert, LeanCodegen.Runtime.Heap.empty] at lookup
      split at lookup
      · next address_eq =>
          subst address_eq
          obtain rfl := Option.some.inj lookup
          exact ⟨by simp [argumentImage, objectImage], ⟨_, _, _, rfl⟩, rfl⟩
      · split at lookup
        · next address_eq =>
            subst address_eq
            obtain rfl := Option.some.inj lookup
            exact ⟨by simp [argumentImage, objectImage], ⟨_, _, _, rfl⟩, rfl⟩
        · cases lookup

/--
`CountsReady 1` holds at the entry on `(o, n)`: in every world in which each image value is
represented by its C value and the entry state is related to the entry memory, and at every
memory that preserves the blocks of the image memory, every source object is a constructor with
count 1, and its block is writable at byte 0; its count word comes from the relation
(`CountsReady.of_constructors`).
-/
theorem entryCounts (o : Option UInt32) (n : UInt32)
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {initialMemory entryMemory : Memory.State} {allocation : BlockAllocation}
    (relation : AllocationStateRelation ids reserved allocation (entryState o n) entryMemory)
    (preservation :
      ((argumentImage o n).1.target initialMemory).1.PreservesExistingBlocks entryMemory)
    (represented :
      ∀ value : ImageValue, value.WellFormed (argumentImage o n).1.length →
        allocation.ValueRelation value.source
          (value.target ((argumentImage o n).1.target initialMemory).2)) :
    CountsReady 1 allocation (entryState o n) entryMemory := by
  refine CountsReady.of_constructors relation fun address object lookup => ?_
  obtain ⟨below, payload, references⟩ := argumentImage_source_heap (o := o) (n := n) lookup
  refine ⟨payload, by rw [references]; show 1 + 1 < 2 ^ 31; decide, ?_⟩
  have relation := represented (.ref address) below
  have length_eq := HeapImage.length_target (argumentImage o n).1 initialMemory
  have member :
      ((argumentImage o n).1.target initialMemory).2[address]'(by omega) ∈
        ((argumentImage o n).1.target initialMemory).2 := List.getElem_mem _
  obtain ⟨block, pointer_eq, valid, writable⟩ :=
    HeapImage.writable_target (argumentImage o n).1 initialMemory _ member
  have target_eq :=
    (EmbeddedValueRelation.heap_iff.mp
      (show EmbeddedValueRelation allocation.embedding (.heap address)
          (((argumentImage o n).1.target initialMemory).2[address]?.getD .undefined) from
        relation)).2
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some, pointer_eq] at target_eq
  injection target_eq with block_eq
  rw [← block_eq, ← (preservation.agrees block valid).validAccess]
  exact writable

/--
At the entry of a generated function called on the memory of the image of `(o, n)`,
`entryState o n` is related to the entry memory in some world, the source argument is
represented there by the C argument, `CountsReady 1` holds for that world, `entryState o n`
and the entry memory, and the first field `(objectImage o).2.source` of the pair is represented
there by its C value. The statement holds for every `o`, `n` and initial memory.
-/
theorem exists_entryRelation
    {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface}
    (ids : ProjectionHeaderClight.Identifiers)
    {function : Clight.Function}
    {arguments : List Value}
    {initialMemory finalMemory : Memory.State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (o : Option UInt32) (n : UInt32)
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel program runtime)
        (allocator program runtime) function arguments
        ((argumentImage o n).1.target initialMemory).1 locals temps finalMemory) :
    ∃ allocation,
      GeneratedFunctionStateRelation ids program.composites locals allocation
          (entryState o n) finalMemory ∧
        allocation.ValueRelation (argumentImage o n).2.source
          ((argumentImage o n).2.target ((argumentImage o n).1.target initialMemory).2) ∧
        CountsReady 1 allocation (entryState o n) finalMemory ∧
        allocation.ValueRelation (objectImage o).2.source
          ((objectImage o).2.target ((argumentImage o n).1.target initialMemory).2) := by
  obtain ⟨allocation, relation, values⟩ :=
    GeneratedFunctionStateRelation.ofHeapImage ids (argumentImage o n).1
      (argumentImage_wellFormed o n).1 (source := entryState o n) rfl rfl entry
  exact ⟨allocation, relation, values _ (argumentImage_wellFormed o n).2,
    entryCounts o n relation.runtime (functionEntry1_frame entry).1 values,
    values _ (argumentImage_field_wellFormed o n)⟩

/--
At the entry on `(o, n)`, `p` reads a pair with count 1 and payload
`[(objectImage o).2.source, lean_box(n)]`, whose first field is `lean_box(0)` (`none`) or the
`Option.some` cell at address 0 with count 1 (`some m`).
-/
theorem entryState_pairObject (o : Option UInt32) (n : UInt32) :
    LeanCodegen.Runtime.PairObject (uniqFVarId 1) (objectImage o).2.source 1 (entryState o n) := by
  cases o with
  | none =>
      exact ⟨0, _, n.toNat, [], [], rfl, rfl, rfl, rfl, Or.inl ⟨0, rfl⟩⟩
  | some m =>
      exact ⟨1, _, n.toNat, [], [], rfl, rfl, rfl, rfl,
        Or.inr ⟨0, _, rfl, by decide, rfl, rfl⟩⟩

/--
The fact transport of `let fst := p.0`: from a state at which `p` is a `PairObject` with first
field `field` (whose count, if it is an object, is 1), projecting field 0 of the object that
`p` reads and writing it to `fst` gives `PairCell p fst 1`, the fact at which `tailRecursive`
simulates the rest of the body; the zero floor holds throughout.
-/
theorem pairCell_of_projection {field : LeanCodegen.Runtime.Value}
    {source : LeanCodegen.Runtime.State} {object result : LeanCodegen.Runtime.Value}
    (holds :
      CountsAbove (fun _ => 0) source ∧ LeanCodegen.Runtime.PairObject (uniqFVarId 1) field 1
          source)
    (read : source.read (uniqFVarId 1) = some object)
    (projection : LeanCodegen.Runtime.ObjectProjection 0 object source source result) :
    CountsAbove (fun _ => 0) (source.write (uniqFVarId 2) result) ∧
      LeanCodegen.Runtime.PairCell (uniqFVarId 1) (uniqFVarId 2) 1
        (source.write (uniqFVarId 2) result) := by
  obtain ⟨-, rfl⟩ := holds.2.objectProjection read projection
  exact ⟨CountsAbove.zero _, holds.2.write (by decide)⟩

/--
`checked` keeps the transparent generated-main helpers of the inline slice of
`DropExport.header`.
-/
theorem emittedProgram : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate checked :=
  Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofHeaderBoundary programCertificate
    checked_input
    (DataRuntimeHeaderClight.inlineBoundaryCertificate_of_build clightContext []
      DropExport.header Program.GeneratedMainInlineHeader.identifiers
      Program.GeneratedMainInlineHeader.identifiers_eq
      Program.GeneratedMainInlineHeader.pointerBits_eq
      Program.GeneratedMainInlineHeader.leanObjectType_eq DropExport.header_eq)

/-- The LP64 literal target of the emitter context of `firstExport`. -/
theorem compatibility :
    NatLiteralTargetCompatibility directContext LP64ClightContext.context :=
  programNatLiteralTargetCompatibilityAtDeclaration programCertificate rfl rfl

/--
For every base runtime `base` and primitive set `primitives`, the body `let fst := p.0;
inc fst; dec p; return fst` of `firstExport` has a recursive simulation over `clightModel checked
(RefCountRuntimeLayer.extend base)` with the concrete reference effects, at headroom 1 and the
fact `CountsAbove (fun _ => 0) ∧ PairObject p field 1`, for every first field `field`,
continuations, locals, root world, joins and source result.
-/
theorem bodyRecursive
    (base : Concrete.Runtime.Interface)
    (primitives : LeanCodegen.Runtime.Primitives)
    (field : LeanCodegen.Runtime.Value)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel checked (RefCountRuntimeLayer.extend base)))
    (targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel checked (RefCountRuntimeLayer.extend base)))
    (rootAllocation : BlockAllocation)
    (sourceJoins : JoinEnv)
    (sourceResult :
      ExecResult (LeanCodegen.Runtime.model primitives.withConcreteReferenceEffects)) :
    FactLocatedRecursive checked (RefCountRuntimeLayer.extend base)
      primitives.withConcreteReferenceEffects
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult 1
      (fun source => CountsAbove (fun _ => 0) source ∧
        LeanCodegen.Runtime.PairObject (uniqFVarId 1) field 1 source)
      internalCode := by
  obtain ⟨ids, release, projection_eq⟩ := DropExport.releaseHeader
  rw [internalCode_eq]
  refine
    LocatedEntryRelation.projectionLetFactRecursive emittedProgram rfl
      (functionNames _ functionContinuation) compatibility
      (declaration := projectionDecl (.num `fst 2)) (index := 0) (objectId := uniqFVarId 1) rfl rfl
      (fact := fun source => CountsAbove (fun _ => 0) source ∧
        LeanCodegen.Runtime.PairObject (uniqFVarId 1) field 1 source)
      (nextFact := fun source => CountsAbove (fun _ => 0) source ∧
        LeanCodegen.Runtime.PairCell (uniqFVarId 1) (uniqFVarId 2) 1 source)
      (fun holds read projection => pairCell_of_projection holds read projection) ?_
  rw [← projection_eq]
  exact
    tailRecursive base primitives release functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult

end LeanCodegen.EndToEnd.FirstExport
