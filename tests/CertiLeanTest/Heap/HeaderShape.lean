/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Header.Shape
import CertiLean.Simulation.Concrete.Heap.Header.Keeps

/-!
# Instances of the premises of `Heap/HeaderShape.lean`

The address of a heap object of any kind (a string, a big number, an array or any other kind) has
a `fields` shape, so it is a discriminant of any kind. A constructor claim, the premise of the
object `cases` routes, and a `fields` claim satisfy the premises of
`HeapInvariant.headerDiscriminants`; with an entry premise holding `OtherHeaders` they give the run
of the `lean_obj_tag` callee over the states with the heap-shape invariant. They hold for every
program, runtime, ghost, shape witness, list of entry premises and local.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.Simulation.Concrete.Heap

variable {program : CheckedProgram} {base : Runtime.Interface}
  {ids : InlineHeaderClight.Identifiers} {projectionIds : ProjectionHeaderClight.Identifiers}
  {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
  {discriminant : FVarId}

/-- The address of a heap object of any kind has the shape `fields []`, so it is a discriminant of
any kind. -/
example (state : Runtime.State) (address : SourceAddress) (object : Runtime.HeapObject)
    (lookup : state.heap address = some object) :
    ObjectHeaderDiscriminant state (.heap address) :=
  (ObjectShape.Holds.fieldsHeap [] address object lookup (by
    intro _ _ _ _ _ _ _ missing
    simp at missing)).headerDiscriminant nofun

/-- A constructor claim, the premise of the object `cases` routes, gives the discriminants of any
kind. -/
example {shapes : ShapeContext} {layouts : List ConstructorLayout}
    (shape : ShapeImplies (shapes discriminant) (some (.constructor layouts)) = true) :
    ∀ (sourceState : Runtime.State) (value : Runtime.Value),
      HeapInvariant shapes sourceState → sourceState.read discriminant = some value →
        ObjectHeaderDiscriminant sourceState value :=
  HeapInvariant.headerDiscriminants shape nofun

/-- A witness that claims `fields []` for every local gives the discriminants of any kind. -/
example :
    ∀ (sourceState : Runtime.State) (value : Runtime.Value),
      HeapInvariant (fun _ => some (.fields [])) sourceState →
        sourceState.read discriminant = some value →
        ObjectHeaderDiscriminant sourceState value :=
  HeapInvariant.headerDiscriminants (ShapeImplies.refl _) nofun

/-- Over the states with the heap-shape invariant, at a `fields` claim, the callee runs when the
first entry premise is the tie of a ghost and `OtherHeaders`. -/
example {ghost : MpzGhost} {entry : BlockAllocation} {shapes : ShapeContext}
    {positions : List (Nat × List ConstructorLayout)}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (claimed : shapes discriminant = some (.fields positions)) :
    ObjectTagCalleeRuns program base ids projectionIds (HeapInvariant shapes)
      ((fun allocation sourceState memory =>
        MpzTied ghost entry allocation sourceState memory ∧
          OtherHeaders allocation.embedding sourceState.heap memory) :: premises)
      discriminant :=
  .of_others slice (.head _) (fun _ _ _ held => held.2)
    (HeapInvariant.headerDiscriminants (shape := .fields positions)
      (by rw [claimed]; exact ShapeImplies.refl _) nofun)

end CertiLean.CompCert.V318.Concrete.Runtime
