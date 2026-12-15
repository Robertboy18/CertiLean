/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.ShapedHeaders

/-!
# Instances of the premises of `Runtime/Contract/ShapedHeaders.lean`

The laws of `OtherHeaders` satisfy both premises of every `and` law. The entry premise
`WithCounts 0` of the tie of a ghost and `OtherHeaders` gives `OtherHeaders`, and a `fields` claim
is a shape other than `live`, so `ObjectTagCalleeRuns.of_shapeHeaders` gives the run of the
`lean_obj_tag` callee over the states with the heap-shape invariant. They hold for every program,
runtime, ghost, entry world, shape witness and local.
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
  {discriminant : FVarId}

/-- The laws of `OtherHeaders` satisfy both premises of every `and` law. -/
example :
    let both := fun (allocation : BlockAllocation) (state : Runtime.State) memory =>
      OtherHeaders allocation.embedding state.heap memory ∧
        OtherHeaders allocation.embedding state.heap memory
    KeepsIncrementZero both ∧ KeepsReplaceStore both ∧ KeepsPreserveTarget both ∧
      KeepsLetAssign both ∧ KeepsJump both :=
  ⟨KeepsIncrementZero.and OtherHeaders.keepsIncrementZero OtherHeaders.keepsIncrementZero,
    KeepsReplaceStore.and OtherHeaders.keepsReplaceStore OtherHeaders.keepsReplaceStore,
    KeepsPreserveTarget.and OtherHeaders.keepsPreserveTarget OtherHeaders.keepsPreserveTarget,
    KeepsLetAssign.and OtherHeaders.keepsLetAssign OtherHeaders.keepsLetAssign,
    KeepsJump.and OtherHeaders.keepsJump OtherHeaders.keepsJump⟩

/-- Over the states with the heap-shape invariant, at a `fields` claim, the callee runs under the
counted entry premise of the tie of a ghost and `OtherHeaders`. -/
example {ghost : MpzGhost} {entry : BlockAllocation} {shapes : ShapeContext}
    {positions : List (Nat × List ConstructorLayout)}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (claimed : shapes discriminant = some (.fields positions)) :
    ObjectTagCalleeRuns program base ids projectionIds (HeapInvariant shapes)
      [WithCounts 0 fun allocation sourceState memory =>
        MpzTied ghost entry allocation sourceState memory ∧
          OtherHeaders allocation.embedding sourceState.heap memory]
      discriminant :=
  .of_shapeHeaders slice (fun _ _ _ held => held.2) (claimed := .fields positions) nofun
    (by rw [claimed]; exact ShapeImplies.refl _)

end CertiLean.CompCert.V318.Concrete.Runtime
