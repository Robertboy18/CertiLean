/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Of.Nat
public import CertiLean.Runtime.Header.Inline.Original.ObjectTagNat
public import CertiLean.Simulation.Concrete.Call.Present
public import CertiLean.Simulation.Concrete.Cases.ObjTagNat
public import CertiLean.Simulation.Concrete.Layers.Includes

/-!
# Object-tag calls with the erased source argument omitted

The adapted header supplies the complete modeled object-tag operation, including heap
constructors. `primitiveCalls_refine` states its framed call refinement at the one argument
retained by the C extern.

These are call lemmas. A generated caller still needs its actual global resolution, erased-extern
lowering and function-map selection; these lemmas do not select or measure module members.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.ObjectTagNat

open Lean Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

/-- The adapted object-tag slice, including the wrapper selected by the function map. -/
structure LinkedSlice (program : CheckedProgram) (ids : InlineHeaderClight.Identifiers)
    (boxIds : InitializationHeaderClight.Identifiers) (ident : String → Clight.Ident) : Prop
    extends IsScalarRuntimeLayer.Clight1ObjectTagNatSlice program ids boxIds where
  wrapperMember :
    (ident "lean_obj_tag_nat",
      .function (.internal (ObjectTagNatClight.objectTagNatFunction ident))) ∈
      program.input.definitions

/-- Only the exact primitive name selects this wrapper. -/
def functions (ident : String → Clight.Ident) (name : Name) : Option Clight.Function :=
  if name = ``getObjTagNat then some (ObjectTagNatClight.objectTagNatFunction ident) else none

/-- The first argument of the object-tag primitive is erased by the C extern's signature. -/
def present (name : Name) (arguments : List CertiLean.Runtime.Value) :
    List CertiLean.Runtime.Value :=
  if name = ``getObjTagNat then arguments.drop 1 else arguments

/-- The complete source object-tag primitive refines the linked adapted-header wrapper under
any invariant preserved by world extension and preservation of existing blocks. The declaration
exclusion keeps this theorem about the external primitive; it cannot stand in for a shadowing
module body. -/
theorem primitiveCalls_refine
    (program : CheckedProgram) (runtime : Runtime.Interface)
    {ids : InlineHeaderClight.Identifiers} {boxIds : InitializationHeaderClight.Identifiers}
    {ident : String → Clight.Ident}
    (slice : LinkedSlice program ids boxIds ident)
    (includes : IsScalarRuntimeLayer.Includes runtime)
    (injective : Function.Injective ident)
    (objectTagName : ident "lean_obj_tag" = ids.objectTag)
    (boxName : ident "lean_box" = boxIds.box)
    (objectName : ident "lean_object" = ids.projection.objectComposite)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (P : List (Decl .impure))
    (undeclared : ∀ declaration ∈ P, declaration.name ≠ ``getObjTagNat)
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory) :
    CallsRefineAtBy present good program runtime projectionIds P (functions ident)
      Source.Model.prim := by
  intro name arguments state finalState result typed function selected
  by_cases named : name = ``getObjTagNat
  · subst name
    simp [functions] at selected
    subst function
    obtain ⟨erased, value, tag, rfl, unchanged, tagged, rfl⟩ :=
      Source.Model.Prim.objTagNat_inv typed.2
    subst finalState
    refine ⟨fun _ => rfl, ?_⟩
    have resultTyped : ModuleResultTyped P ``getObjTagNat (.tagged tag) := by
      rintro ⟨declaration, member, same⟩
      exact False.elim (undeclared declaration member same)
    have run := IsScalarRuntimeLayer.clightCallRunAt_objectTagNat program runtime
      slice.toClight1ObjectTagNatSlice injective objectTagName boxName objectName projectionIds
      (fun {reserved allocation laterAllocation memory laterMemory}
        relation holds extension preservation =>
          keeps (reserved := reserved) (allocation := allocation)
            (laterAllocation := laterAllocation) (state := state) (memory := memory)
            (laterMemory := laterMemory) relation holds extension preservation)
      tagged resultTyped
    rw [IsScalarRuntimeLayer.extend_eq_of_includes includes] at run
    simpa [present] using run
  · simp [functions, named] at selected

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.ObjectTagNat
