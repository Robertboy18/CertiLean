/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Int.BuilderLinked
public import CertiLean.EndToEnd.Closing.Counted.StaticReached

/-! # Arithmetic builders at reached caller memories -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header

/-- The state is the source of an unshared, well-formed input image.
This concerns the source heap alone. The reached target construction
supplies all the counts and the arithmetic tie. -/
def UnsharedImageEntry (_ : List SourceValue) (state : CertiLean.Runtime.State) : Prop :=
  ∃ image : HeapImage, state = image.source ∧ image.WellFormed ∧
    Source.Ownership.Invariant.ImageUnshared image []

/-- A counted helper call on an input image needs no separate count,
arithmetic tie or caller relation hypothesis at a reached memory. The
stored values stay quantified so that checked initializers can supply them. -/
theorem IntBuilderCallRefines.reached
    {input : Closing.Input} {members : List Closing.Input} {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (refines : IntBuilderCallRefines input members base projectionIds cells) :
    ∀ value : Name → SourceValue, (∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) →
      CountedStaticReachedRuns input.program
        (fun entry heap => ContractLayer.extend
          (IntArithRun.extend base (MpzGhost.withMalloc entry heap).headed)
          (MpzGhost.withMalloc entry heap).headed)
        projectionIds ((Source.Model.prims.withWarmCells (Closing.tablesStored [] cells value)).closeCalls
          (members.map Closing.Input.declaration))
        (nonvoidEntries input.declaration.params.toList)
        (Closing.TablesWarm members input.program.input [] cells value)
        input.function input.declaration input.code UnsharedImageEntry := by
  intro value typed
  apply CountedStaticReachedRuns.of_warmTied
    (ghostOf := fun entry heap => (MpzGhost.withMalloc entry heap).headed)
  rintro entry heap args _ initial result final types ⟨image, rfl, wf, unshared⟩ bound run
  exact refines value typed entry heap image wf unshared args initial result final types bound run

end CertiLean.EndToEnd
