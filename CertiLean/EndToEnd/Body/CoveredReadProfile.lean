/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Body.CoveredProfile
public import CertiLean.Simulation.Concrete.Body.Covered.ReadChecked
public import CertiLean.Simulation.Concrete.Heap.ModelKeeping

/-!
# Modules of reads at the replacement runtime header

The analogue of `CoveredModule.exists_of_header` (`EndToEnd/Body/CoveredProfile.lean`) for bodies
that begin with reads of the tables of their call table (`checkReads persistent`), at the
primitives whose calls of the names with a stored value read it (`Primitives.withWarmCells`):

* `BodyProfile.headerWarm`: `BodyProfile.header` at these primitives, with the facts of the covered
  check (`BodyProfile.headerWarm_covered`, by `rfl`), for the call check of such a module.
* `ReadModule.exists_of_header`: a module whose declarations have generated callees whose bodies
  pass `checkReads persistent` has signatures that make it a `ReadModule persistent above` at the
  checked program of the header, its data runtime and the primitives with the warm cells `stored`
  and the partial applications at the arities `globals`, for every premise `above` that places the
  tables at every callee. The header facts are those of `BodyProfile.header`
  (`BodyProfile.header_covered`); the literal, box and decrement steps of these primitives are
  those of `Source.Model.prims`, and they keep the uncounted objects
  (`Source.Model.prims_keepsUncounted`). For all programs, tables and stored values.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {header : Program.HeaderBoundary} {main : Clight.Ident}

/-- The profile `BodyProfile.header` at the primitives whose calls of the names with a stored value
in `stored` read it (`(Source.Model.prims.withWarmCells stored).withPartialApply globals`): the same
header certificates, runtime layers and program facts, the literal, box and decrement steps of
`Source.Model.prims` (`withWarmCells` changes only the calls), and no modeled extern steps (a call
of a stored name is a read). -/
noncomputable def BodyProfile.headerWarm
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    (imports : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports = .ok header)
    (globals : GlobalInfo) (stored : Name → Option CertiLean.Runtime.Value) :
    BodyProfile (certified.lp64_headerCheckedProgram imports headerBuilt)
      (DataRuntime EndToEnd.dispatcherBase (certified.lp64_headerCheckedProgram imports headerBuilt)
        Program.GeneratedMainInlineHeader.identifiers.projection)
      Program.GeneratedMainInlineHeader.identifiers.projection header
      ((Source.Model.prims.withWarmCells stored).withPartialApply globals) where
  literal := some ⟨fun _ _ _ _ evaluation => evaluation⟩
  boxing :=
    some ⟨{ box := fun _ _ _ _ _ evaluation => evaluation
            unbox := fun _ _ _ _ _ evaluation => evaluation }⟩
  littleEndian := some ⟨rfl⟩
  boxHeader := (BodyProfile.header certified imports headerBuilt globals).boxHeader
  literalHeader := (BodyProfile.header certified imports headerBuilt globals).literalHeader
  setterHeader := (BodyProfile.header certified imports headerBuilt globals).setterHeader
  scalarBoxHeader := (BodyProfile.header certified imports headerBuilt globals).scalarBoxHeader
  unreachableHeader := (BodyProfile.header certified imports headerBuilt globals).unreachableHeader
  scalarBoxingLayer := (BodyProfile.header certified imports headerBuilt globals).scalarBoxingLayer
  constructorLayer := (BodyProfile.header certified imports headerBuilt globals).constructorLayer
  setterLayer := (BodyProfile.header certified imports headerBuilt globals).setterLayer
  projectionHeader := (BodyProfile.header certified imports headerBuilt globals).projectionHeader
  emittedProgram := (BodyProfile.header certified imports headerBuilt globals).emittedProgram
  composites := (BodyProfile.header certified imports headerBuilt globals).composites
  decrement :=
    some ⟨⟨Source.Model.prims_decrementRefinement.decrement,
      Source.Model.prims_decrementRefinement.delete⟩⟩
  counts := (BodyProfile.header certified imports headerBuilt globals).counts
  setters := (BodyProfile.header certified imports headerBuilt globals).setters

/-- The profile `BodyProfile.headerWarm` has every fact of the covered check, with the decrement
header certificate of the header (`EndToEnd.inlineDecrementHeader`) (by `rfl`). -/
theorem BodyProfile.headerWarm_covered
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    (imports : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports = .ok header)
    (globals : GlobalInfo) (stored : Name → Option CertiLean.Runtime.Value) :
    (BodyProfile.headerWarm certified imports headerBuilt globals stored).covered
      (some ⟨EndToEnd.inlineDecrementHeader headerBuilt⟩) = true :=
  rfl

/-- **A module whose declarations have generated callees whose bodies pass the read check of the
kind `persistent` has signatures of a module of reads of that kind at the checked program of the
replacement runtime header, for all programs.** At the checked program
`certified.lp64_headerCheckedProgram imports headerBuilt`, its data runtime at the generated-main
projection identifiers and the primitives
`(Source.Model.prims.withWarmCells stored).withPartialApply globals`,
`ReadModule.exists_of_callees` with the header facts of `BodyProfile.header`
(`BodyProfile.header_covered`, `BodyProfile.facts_of_covered`), the literal, box and decrement
steps of `Source.Model.prims` (`withWarmCells` changes only the calls), the input of the program
and the kept uncounted objects (`Source.Model.prims_keepsUncounted`) discharged. -/
theorem ReadModule.exists_of_header (persistent : Bool) {P : List (Decl .impure)}
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    (imports : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports = .ok header)
    (globals : GlobalInfo) (stored : Name → Option CertiLean.Runtime.Value)
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {functions : Name → Option Clight.Function}
    (callProfile :
      BodyProfile (certified.lp64_headerCheckedProgram imports headerBuilt)
        (DataRuntime EndToEnd.dispatcherBase
          (certified.lp64_headerCheckedProgram imports headerBuilt)
          Program.GeneratedMainInlineHeader.identifiers.projection)
        Program.GeneratedMainInlineHeader.identifiers.projection header
        ((Source.Model.prims.withWarmCells stored).withPartialApply globals))
    (module : BodyModule (certified.lp64_headerCheckedProgram imports headerBuilt) functions)
    (costs : Name → Nat) {value : Name → SourceValue}
    (callees : ∀ d ∈ P, ∃ callee : GeneratedCallee (certified.lp64_headerCheckedProgram imports
        headerBuilt) (DataRuntime EndToEnd.dispatcherBase
          (certified.lp64_headerCheckedProgram imports headerBuilt)
          Program.GeneratedMainInlineHeader.identifiers.projection),
      callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        (∃ fuel budget, budget ≤ costs d.name ∧
          checkReads persistent module callee (module.coveredCall callProfile P callee costs)
            fuel budget
            (CertiLean.Runtime.ownedArguments (d.params.toList.map (·.borrow))
              (d.params.toList.map (·.fvarId)))
            callee.code = true) ∧
        ∀ reserved allocation memory, above reserved allocation memory →
          (StaticValues.mk module.statics value).PlacedAt callee.directContext
              (certified.lp64_headerCheckedProgram imports headerBuilt).input
              reserved allocation memory ∧
            (OnceStatics.mk (module.cells.map fun entry => (entry.1, entry.2.2)) value).Warm
              (certified.lp64_headerCheckedProgram imports headerBuilt).input
              reserved allocation memory)
    (nodup : (P.map (·.name)).Nodup)
    (mapped : ∀ name function, functions name = some function → ∃ d ∈ P, d.name = name)
    (primitive : ∀ name arguments state finalState result,
      ((Source.Model.prims.withWarmCells stored).withPartialApply globals).call name arguments
          state finalState result →
        ∀ d ∈ P, d.name ≠ name)
    (distinct : ∀ d ∈ P, (d.params.toList.map (·.fvarId.name)).Nodup)
    (transport : WarmTransport above) (mono : WarmMono above)
    (valueTyped : ∀ entry ∈ module.cells, GeneratedValueType (value entry.1) entry.2.1)
    (reads :
      ∀ entry ∈ module.statics, ∀ {arguments state finalState result},
        ((Source.Model.prims.withWarmCells stored).withPartialApply globals).call entry.1
            arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (onceReads :
      ∀ entry ∈ module.cells, ∀ {arguments state finalState result},
        ((Source.Model.prims.withWarmCells stored).withPartialApply globals).call entry.1
            arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (undeclared :
      ∀ d ∈ P, (∀ entry ∈ module.statics, entry.1 ≠ d.name) ∧
        ∀ entry ∈ module.cells, entry.1 ≠ d.name) :
    ∃ signatures : Name → Option (CountedSignature certified
        (certified.lp64_headerCheckedProgram imports headerBuilt)
        (DataRuntime EndToEnd.dispatcherBase
          (certified.lp64_headerCheckedProgram imports headerBuilt)
          Program.GeneratedMainInlineHeader.identifiers.projection)),
      ReadModule persistent above Program.GeneratedMainInlineHeader.identifiers.projection
          ((Source.Model.prims.withWarmCells stored).withPartialApply globals) P signatures
          module.statics module.cells value ∧
        ∀ d ∈ P, ∃ signature, signatures d.name = some signature ∧
          signature.callee.declaration = d ∧ signature.cost = costs d.name ∧
          functions d.name = some signature.callee.lowered.function := by
  obtain ⟨includes, -, ⟨incrementHeader⟩, ⟨decrementHeader⟩,
      ⟨projection, emitted, composites, -, boxHeader⟩, ⟨-, literalHeader⟩, constructors⟩ :=
    BodyProfile.facts_of_covered (BodyProfile.header_covered certified imports headerBuilt globals)
  exact ReadModule.exists_of_callees persistent callProfile module costs
    (Program.Certificate.lp64_headerCheckedProgram_input certified imports headerBuilt) callees
    nodup mapped primitive distinct includes
    ⟨Source.Model.prims_decrementRefinement.decrement,
      Source.Model.prims_decrementRefinement.delete⟩
    incrementHeader decrementHeader
    ⟨projection, emitted, composites,
      { box := fun _ _ _ _ _ evaluation => evaluation
        unbox := fun _ _ _ _ _ evaluation => evaluation }, boxHeader⟩
    ⟨fun _ _ _ _ evaluation => evaluation, literalHeader⟩ constructors transport mono valueTyped
    reads onceReads undeclared
    fun _ => (Source.Model.prims_keepsUncounted.withWarmCells stored).withPartialApply globals

end CertiLean.CompCert.V318.Concrete.Runtime
