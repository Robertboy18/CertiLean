/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Body.Profile
public import CertiLean.Simulation.Concrete.Body.Covered.Call

/-!
# The covered facts of the header profile

The profile of the replacement runtime header (`BodyProfile.header`) has every fact of the arms of
the covered check (`BodyProfile.covered`), with the decrement header certificate of the header
(`EndToEnd.inlineDecrementHeader`), for every complete program, list of imported initialization
functions and table of global arities:

* `BodyProfile.header_covered`: the fifteen facts are present (by `rfl`).
* `CoveredModule.of_header`: a module whose bodies pass the covered check is a covered module at
  the checked program of the header and its data runtime (`CoveredModule.of_profile` at that
  profile).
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

/-- The profile of the replacement runtime header built by `InlineRuntimeHeaderClight.build`
(`headerBuilt`) has every fact of the covered check, with the decrement header certificate of the
header (`EndToEnd.inlineDecrementHeader`), for every complete program `certified`, list `imports`
and table `globals`. -/
theorem BodyProfile.header_covered
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    (imports : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports = .ok header)
    (globals : GlobalInfo) :
    (BodyProfile.header certified imports headerBuilt globals).covered
      (some ⟨EndToEnd.inlineDecrementHeader headerBuilt⟩) = true :=
  rfl

/-- **A module whose bodies pass the covered check is a covered module at the checked program of
the replacement runtime header, for all programs.** At the checked program
`certified.lp64_headerCheckedProgram imports headerBuilt`, its data runtime at the generated-main
projection identifiers and the primitives with the partial applications at the arities `globals`,
`CoveredModule.of_profile` at `BodyProfile.header` (`BodyProfile.header_covered`): the facts of
the arms of the check and the input of the program are discharged. -/
theorem CoveredModule.of_header {P : List (Decl .impure)}
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    (imports : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports = .ok header)
    (globals : GlobalInfo)
    {signatures : Name → Option (CountedSignature certified
      (certified.lp64_headerCheckedProgram imports headerBuilt)
      (DataRuntime EndToEnd.dispatcherBase (certified.lp64_headerCheckedProgram imports headerBuilt)
        Program.GeneratedMainInlineHeader.identifiers.projection))}
    (declaration_eq : ∀ name signature, signatures name = some signature →
      ∀ d ∈ P, d.name = name → d = signature.callee.declaration)
    (primitive : ∀ name arguments state finalState result,
      (Source.Model.prims.withPartialApply globals).call name arguments state finalState result →
        signatures name = none)
    (distinct : ∀ name signature, signatures name = some signature →
      (signature.callee.declaration.params.toList.map (·.fvarId.name)).Nodup)
    (checked : ∀ name signature, signatures name = some signature →
      ∃ (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
        (fuel budget : Nat), budget ≤ signature.cost ∧
        CoveredCallsChecked signature.callee.directContext signature.callee.lowered.function
          signatures call ∧
        checkCoveredBody signature.callee.directContext call fuel budget
          (CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow))
            (signature.callee.declaration.params.toList.map (·.fvarId)))
          signature.callee.code = true) :
    CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply globals) P signatures :=
  CoveredModule.of_profile (BodyProfile.header certified imports headerBuilt globals)
    (some ⟨EndToEnd.inlineDecrementHeader headerBuilt⟩)
    (BodyProfile.header_covered certified imports headerBuilt globals)
    (Program.Certificate.lp64_headerCheckedProgram_input certified imports headerBuilt)
    declaration_eq primitive distinct checked

/-- **A module whose declarations have generated callees whose bodies pass the covered check has
covered signatures at the checked program of the replacement runtime header, for all programs.**
At the checked program `certified.lp64_headerCheckedProgram imports headerBuilt`, its data runtime
at the generated-main projection identifiers and the primitives with the partial applications at
the arities `globals`, `CoveredModule.exists_of_callees` with the facts of the arms of the check
read from `BodyProfile.header` (`BodyProfile.header_covered`, `BodyProfile.facts_of_covered`) and
the input of the program discharged. -/
theorem CoveredModule.exists_of_header {P : List (Decl .impure)}
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    (imports : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports = .ok header)
    (globals : GlobalInfo) {functions : Name → Option Clight.Function}
    (callProfile :
      BodyProfile (certified.lp64_headerCheckedProgram imports headerBuilt)
        (DataRuntime EndToEnd.dispatcherBase
          (certified.lp64_headerCheckedProgram imports headerBuilt)
          Program.GeneratedMainInlineHeader.identifiers.projection)
        Program.GeneratedMainInlineHeader.identifiers.projection header
        (Source.Model.prims.withPartialApply globals))
    (module : BodyModule (certified.lp64_headerCheckedProgram imports headerBuilt) functions)
    (costs : Name → Nat)
    (callees : ∀ d ∈ P, ∃ callee : GeneratedCallee (certified.lp64_headerCheckedProgram imports
        headerBuilt) (DataRuntime EndToEnd.dispatcherBase
          (certified.lp64_headerCheckedProgram imports headerBuilt)
          Program.GeneratedMainInlineHeader.identifiers.projection),
      callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        ∃ fuel budget, budget ≤ costs d.name ∧
          checkCoveredBody callee.directContext
            (module.coveredCall callProfile P callee costs) fuel budget
            (CertiLean.Runtime.ownedArguments (d.params.toList.map (·.borrow))
              (d.params.toList.map (·.fvarId)))
            callee.code = true)
    (nodup : (P.map (·.name)).Nodup)
    (mapped : ∀ name function, functions name = some function → ∃ d ∈ P, d.name = name)
    (primitive : ∀ name arguments state finalState result,
      (Source.Model.prims.withPartialApply globals).call name arguments state finalState result →
        ∀ d ∈ P, d.name ≠ name)
    (distinct : ∀ d ∈ P, (d.params.toList.map (·.fvarId.name)).Nodup) :
    ∃ signatures : Name → Option (CountedSignature certified
        (certified.lp64_headerCheckedProgram imports headerBuilt)
        (DataRuntime EndToEnd.dispatcherBase
          (certified.lp64_headerCheckedProgram imports headerBuilt)
          Program.GeneratedMainInlineHeader.identifiers.projection)),
      CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
          (Source.Model.prims.withPartialApply globals) P signatures ∧
        (∀ d ∈ P, ∃ signature, signatures d.name = some signature ∧
          signature.callee.declaration = d ∧ signature.cost = costs d.name ∧
          functions d.name = some signature.callee.lowered.function) ∧
        ∀ name signature, signatures name = some signature →
          (∃ d ∈ P, d.name = name) ∧ signature.cost = costs name := by
  obtain ⟨includes, decrementRefinement, ⟨incrementHeader⟩, ⟨decrementHeader⟩, lets, literals,
      constructors⟩ :=
    BodyProfile.facts_of_covered (BodyProfile.header_covered certified imports headerBuilt globals)
  exact CoveredModule.exists_of_callees callProfile module costs
    (Program.Certificate.lp64_headerCheckedProgram_input certified imports headerBuilt) callees
    nodup mapped primitive distinct includes decrementRefinement incrementHeader decrementHeader
    lets literals constructors

end CertiLean.CompCert.V318.Concrete.Runtime
