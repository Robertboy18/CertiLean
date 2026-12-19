/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureOwnedCallsAt
import CertiLean.Simulation.Concrete.Closure.RestartCall

/-!
# The module claim of a self tail callee certified by the closure cases

* `Closing.moduleEntryClosureSpinesRefinesTo_tails`: the claim
  `ModuleEntryClosureSpinesRefinesTo` of the module of one self tail callee whose body is
  certified by `ClosureCasesReadyOn … true …` (self tail calls allowed), with no tagged and no
  shared parameter, at closures, from `ClosureCasesReadyOn.closureCountedCallRunTails`, under the
  named premise `restrict` (every run of the body makes its calls from heaps that have the room).
* `Closing.moduleEntryClosureSpinesRefinesTo_tailsZero`: the same claim at the room 0, where
  `restrict` holds for every run.

Claim level (1), for every program, runtime and code map.
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace Closing

/--
**A self tail callee certified by the closure cases refines under the closed calls of its module,
back to the closure blocks (claim level 1).**

For the module `[declaration]` of one self tail callee `f` (`entry`) whose body `body` is certified
by `ClosureCasesReadyOn … paps applies [] true spines` on the owned locals of the parameters that
`keep` selects and the room `room`, where heaps of `fits` with the counts at headroom 0 have that
room (`fitsRoom`), the primitive calls never answer the callee's name (`primitiveCalls`) and every
run of the body under closed calls makes its calls from heaps of `fits` (the named premise
`restrict` of `ClosureCasesReadyOn.startRunsAt_of_fits`): `function` refines `body` with no tagged
and no shared parameter, at closures, from the callers whose arguments have the spines of `spines`
(`ModuleEntryClosureSpinesRefinesTo`), by `ClosureCasesReadyOn.closureCountedCallRunTails`. For
every program, runtime, code map and room.
-/
theorem moduleEntryClosureSpinesRefinesTo_tailsExits (exits : Bool) {applies : Bool}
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
    {fits : CertiLean.Runtime.Heap → Prop}
    (fitsRoom :
      ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State},
        CountsReady 0 allocation source memory → fits source.heap → CountsFit room source)
    (primitiveCalls :
      ∀ arguments state finalState result,
        ¬ ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call
          declaration.name arguments state finalState result)
    (restrict :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
            [declaration]
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ arguments state entryState result bodyState,
          Simulation.Concrete.Heap.ArgumentsShaped [declaration]
              ⟨fun _ _ => none, fun _ => none⟩ declaration.name state.heap arguments →
            state.HeapBelowNext →
            bindParams
                (CertiLean.Runtime.model
                  ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
                declaration.params.toList arguments (Source.Model.enter state) = some entryState →
            Exec
                (Source.withCall
                  (CertiLean.Runtime.model
                    ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
                  R)
                .empty entryState body (.returned result bodyState) →
              Exec
                (Source.withCall
                  (CertiLean.Runtime.model
                    ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
                  fun name arguments state finalState result =>
                    R name arguments state finalState result ∧ fits state.heap)
                .empty entryState body (.returned result bodyState))
    (entry :
      ∃ f : SelfTailCallee program runtime,
        f.callee.declaration = declaration ∧
          f.callee.baseContext = input.resolved.context input.runtime ∧
          f.callee.lowered.function = function ∧
          ClosureCasesReadyOn input.programCertificate program runtime projectionIds [declaration]
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
            functions f.callee paps applies [] true spines (fun _ => none)
            ((f.callee.declaration.params.toList.filter keep).map Param.fvarId) [] room [] []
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
    (ClosureCasesReadyOn.closureCountedCallRunTailsExits exits checkedProgramInput applications
      resultsObjects f baseContext_eq (fun _ => codePointers) keep bodyReady fitsRoom primitiveCalls
      restrict
      (fun _ _ _ => True) ready spined fitsEntry typed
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

/-- Specialize the loop simulation to the original return rules. -/
theorem moduleEntryClosureSpinesRefinesTo_tails {applies : Bool}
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
    {fits : CertiLean.Runtime.Heap → Prop}
    (fitsRoom :
      ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State},
        CountsReady 0 allocation source memory → fits source.heap → CountsFit room source)
    (primitiveCalls :
      ∀ arguments state finalState result,
        ¬ ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call
          declaration.name arguments state finalState result)
    (restrict :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
            [declaration]
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ arguments state entryState result bodyState,
          Simulation.Concrete.Heap.ArgumentsShaped [declaration]
              ⟨fun _ _ => none, fun _ => none⟩ declaration.name state.heap arguments →
            state.HeapBelowNext →
            bindParams
                (CertiLean.Runtime.model
                  ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
                declaration.params.toList arguments (Source.Model.enter state) = some entryState →
            Exec
                (Source.withCall
                  (CertiLean.Runtime.model
                    ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
                  R)
                .empty entryState body (.returned result bodyState) →
              Exec
                (Source.withCall
                  (CertiLean.Runtime.model
                    ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
                  fun name arguments state finalState result =>
                    R name arguments state finalState result ∧ fits state.heap)
                .empty entryState body (.returned result bodyState))
    (entry :
      ∃ f : SelfTailCallee program runtime,
        f.callee.declaration = declaration ∧
          f.callee.baseContext = input.resolved.context input.runtime ∧
          f.callee.lowered.function = function ∧
          ClosureCasesReadyOn input.programCertificate program runtime projectionIds [declaration]
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
            functions f.callee paps applies [] true spines (fun _ => none)
            ((f.callee.declaration.params.toList.filter keep).map Param.fvarId) [] room [] []
            f.callee.code ∧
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
  moduleEntryClosureSpinesRefinesTo_tailsExits false checkedProgramInput applications
    resultsObjects keep fitsRoom primitiveCalls restrict entry value

/--
**A self tail callee certified by the closure cases at room 0 refines under the closed calls of
its module (claim level 1).** `moduleEntryClosureSpinesRefinesTo_tails` at the room 0 and the heaps
of `fun _ => True`: the counts at headroom 0 have the room 0 (`CountsFit.of_countsReady`) and every
run makes its calls from such heaps (`Source.exec_mono`), so neither `fitsRoom` nor `restrict` is
left. For every program, runtime and code map.
-/
theorem moduleEntryClosureSpinesRefinesTo_tailsZero {applies : Bool}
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
    (keep : Param .impure → Bool) {paps : List Name}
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
            ((f.callee.declaration.params.toList.filter keep).map Param.fvarId) [] 0 [] []
            f.callee.code ∧
            ∀ {g : Name} {info : Direct.FunctionInfo}
              (source :
                CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
                  f.callee.directContext LP64ClightContext.context g info) block,
              (clightModel program runtime).findSymbol source.identifier = some block →
                code g = .pointer block Offset.zero)
    (value : declaration.value = .code body) :
    ModuleEntryClosureSpinesRefinesTo program runtime projectionIds globals [declaration] function
      declaration body code keep (fun _ => false) (fun _ => false) spines 0 true applyClosure :=
  moduleEntryClosureSpinesRefinesTo_tails checkedProgramInput applications resultsObjects keep
    (fits := fun _ => True) (fun counts _ => CountsFit.of_countsReady counts) primitiveCalls
    (fun R _ _ _ _ _ _ _ _ _ execution =>
      Source.exec_mono (rt := Source.withCall (CertiLean.Runtime.model
          ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)) R)
        (fun _ _ _ _ _ call => ⟨call, trivial⟩) execution)
    entry value

end Closing

end CertiLean.EndToEnd
