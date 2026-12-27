/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Concrete.Closure.RestartCall
public import CertiLean.EndToEnd.Closing.Closure.PathCalls

/-!
# The module claim of a self tail callee certified by the closure cases

* `Closing.moduleEntryClosureSpinesRefinesTo_tails`: the claim
  `ModuleEntryClosureSpinesRefinesTo` of the module of one self tail callee whose body is
  certified by `ClosureCasesReadyOn … true …` (self tail calls allowed), with no tagged and no
  shared parameter, at closures, at every room of the claim, from
  `ClosureCasesReadyOn.tailPathCalls`.

Compiler IR → C refinement, for every program, runtime and code map.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace Closing

/-- Lift the path-sensitive tail simulation to the actual declaration and body. -/
theorem modulePathRuns {wide : Bool} (exits : Bool) {applies : Bool}
    {spines : List (FVarId × List Nat)} {input : Input} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {functions : Name → Option Clight.Function} {globals : GlobalInfo} {code : Name → Value}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (applications : CountedApplicationsRefine runtime projectionIds code applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        applyClosure closureValue values state finalState result → result.IsObject)
    {function : Clight.Function} {declaration : Decl .impure} {body : Code .impure}
    (keep : Param .impure → Bool) {room : Nat} {paps : List Name}
    (primitiveCalls :
      ∀ arguments state finalState result,
        ¬ ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call
          declaration.name arguments state finalState result)
    (entry :
      ∃ f : SelfTailCallee program runtime,
        f.callee.declaration = declaration ∧
          f.callee.baseContext = input.resolved.context input.runtime ∧
          f.callee.lowered.function = function ∧
          ClosureCasesReadyOn input.programCertificate program runtime projectionIds [declaration]
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
            functions f.callee paps applies [] true spines (fun _ => none)
            ((f.callee.declaration.params.toList.filter keep).map Param.fvarId) [] [] []
            f.callee.code (fun _ _ _ _ => True) exits ∧
            ∀ {g : Name} {info : Direct.FunctionInfo}
              (source :
                CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
                  f.callee.directContext LP64ClightContext.context g info) block,
              (clightModel program runtime).findSymbol source.identifier = some block →
                code g = .pointer block Offset.zero)
    (safe : wide = true → narrowSwitches spines body = true)
    (value : declaration.value = .code body) :
    ModulePathRuns wide program runtime projectionIds globals [declaration] function
      declaration body code keep (fun _ => false) (fun _ => false) spines room true
      applyClosure := by
  intro arguments state entryState result bodyState ready fitsEntry _ _ spined typed bound
    execution
  obtain ⟨f, declaration_eq, baseContext_eq, function_eq, bodyReady, codePointers⟩ := entry
  have code_eq : f.callee.code = body := by
    have calleeValue := f.callee.value
    rw [declaration_eq, value] at calleeValue
    exact (DeclValue.code.inj calleeValue).symm
  subst declaration_eq function_eq code_eq
  exact CountedClightCallRunAbove.clightCallRunAt
    (ClosureCasesReadyOn.tailPathCalls exits checkedProgramInput applications
      resultsObjects f baseContext_eq (fun _ => codePointers) keep safe bodyReady primitiveCalls
      (fun _ _ _ => True) ready spined (fitsEntry.mono (Nat.zero_le _)) typed
      ((Source.bindParams_withCall
        (rt := CertiLean.Runtime.model
          ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
        (Source.closedCall
          (rt := CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
          [f.callee.declaration]
          ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call
          Source.Model.enter Source.Model.leave) _ _ _).symm.trans bound)
      execution)

section

variable (exits : Bool) {applies : Bool} {spines : List (FVarId × List Nat)} {input : Input}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functions : Name → Option Clight.Function} {globals : GlobalInfo} {code : Name → Value}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (applications : CountedApplicationsRefine runtime projectionIds code applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        applyClosure closureValue values state finalState result → result.IsObject)
    {function : Clight.Function} {declaration : Decl .impure} {body : Code .impure}
    (keep : Param .impure → Bool) {room : Nat} {paps : List Name}
    (primitiveCalls :
      ∀ arguments state finalState result,
        ¬ ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call
          declaration.name arguments state finalState result)

include applies spines input program runtime projectionIds functions globals code applyClosure
    checkedProgramInput applications resultsObjects function declaration body keep room paps
    primitiveCalls

/--
**A self tail callee certified by the closure cases refines under the closed calls of its module,
back to the closure blocks (compiler IR → C refinement).**

For the module `[declaration]` of one self tail callee `f` (`entry`) whose body `body` is certified
by `ClosureCasesReadyOn … paps applies [] true spines` on the owned locals of the parameters that
`keep` selects, where the primitive calls never answer the callee's name (`primitiveCalls`):
`function` refines `body` with no tagged and no shared parameter, at closures, from the callers
whose arguments have the spines of `spines` and whose counts have room for `room` increments
(`ModuleEntryClosureSpinesRefinesTo`), by `ClosureCasesReadyOn.tailPathCalls`
from the counts in their range (`CountsFit.mono`). For every program, runtime, code map and room.
-/
theorem moduleEntryClosureSpinesRefinesTo_tailsExits
    (entry :
      ∃ f : SelfTailCallee program runtime,
        f.callee.declaration = declaration ∧
          f.callee.baseContext = input.resolved.context input.runtime ∧
          f.callee.lowered.function = function ∧
          ClosureCasesReadyOn input.programCertificate program runtime projectionIds [declaration]
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
            functions f.callee paps applies [] true spines (fun _ => none)
            ((f.callee.declaration.params.toList.filter keep).map Param.fvarId) [] [] []
            f.callee.code (fun _ _ _ _ => True) exits ∧
            ∀ {g : Name} {info : Direct.FunctionInfo}
              (source :
                CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
                  f.callee.directContext LP64ClightContext.context g info) block,
              (clightModel program runtime).findSymbol source.identifier = some block →
                code g = .pointer block Offset.zero)
    (value : declaration.value = .code body) :
    ModuleEntryClosureSpinesRefinesTo program runtime projectionIds globals [declaration] function
      declaration body code keep (fun _ => false) (fun _ => false) spines room true
      applyClosure :=
  modulePathRuns (wide := false) exits checkedProgramInput applications resultsObjects keep
    primitiveCalls entry (fun h => nomatch h) value

/-- Specialize the loop simulation to the original return rules. -/
theorem moduleEntryClosureSpinesRefinesTo_tails :
    type_of% (@moduleEntryClosureSpinesRefinesTo_tailsExits false applies spines input program runtime
        projectionIds functions globals code applyClosure checkedProgramInput applications resultsObjects
        function declaration body keep room paps primitiveCalls) :=
  @moduleEntryClosureSpinesRefinesTo_tailsExits false applies spines input program runtime
    projectionIds functions globals code applyClosure checkedProgramInput applications resultsObjects
    function declaration body keep room paps primitiveCalls

end

end Closing

end CertiLean.EndToEnd
