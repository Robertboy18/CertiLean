/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureTailsCall
import CertiLean.EndToEnd.Closing.ClosureOwned

/-!
# The claim of a self tail body of the line route at the inline-closure header

* `Closing.SelfTailCallsFrom`: every run of a body under the closed calls of its module makes its
  calls from heaps of `fits` (the premise `restrict` of
  `Closing.moduleEntryClosureSpinesRefinesTo_tailsExits`). `SelfTailCallsFrom.trivial` is its
  instance at the heaps of `fun _ => True`.
* `Closing.HeapCountsFit`: the heaps whose counts have room for increments by `room` in total.
* `Closing.moduleEntryClosureSpinesRefinesTo_tailsZero`: the claim of
  `moduleEntryClosureSpinesRefinesTo_tailsExits` at the room 0, with neither `fitsRoom` nor
  `restrict`: every heap related to C memory has room 0 (`CountsFit.of_countsReady`) and the
  restarts ask no premise (`SelfTailCallsFrom.trivial`).
* `Closing.Input.CalleeEntryReady.headerEntryClosureTailsRefinesTo`: the claim
  `ModuleEntryClosureSpinesRefinesTo` of a body at the inline-closure header,
  the module of its declaration alone, certified by `ClosureCasesReadyOn … true …` (self tail calls
  allowed) at room 0 with no tagged and no shared parameter, at closures, an instance of
  `moduleEntryClosureSpinesRefinesTo_tailsZero`.

Claim level (1), for every program, runtime and code map.
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

namespace Closing

/-- The heaps whose objects all have room for increments by `room` in total
(`RefCount.IncrementFits`): `CountsFit room` of every state with such a heap. -/
def HeapCountsFit (room : Nat) (heap : CertiLean.Runtime.Heap) : Prop :=
  ∀ address object, heap address = some object → object.header.references.IncrementFits room

/--
`SelfTailCallsFrom applyClosure globals declaration body fits`: for every call relation `R` whose
calls are closed calls of the module `[declaration]` in the model of the top-half primitives with
the closure applications `applyClosure` and the partial applications of `globals`, every run of
the body `body` entered from arguments shaped for the module, from a heap below its next address,
is also a run whose calls are made from heaps of `fits`. It is the premise `restrict` of
`moduleEntryClosureSpinesRefinesTo_tailsExits`: the restarts of the self tail calls take their room
from it.
-/
def SelfTailCallsFrom
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (globals : GlobalInfo) (declaration : Decl .impure) (body : Code .impure)
    (fits : CertiLean.Runtime.Heap → Prop) : Prop :=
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
            .empty entryState body (.returned result bodyState)

/-- **`SelfTailCallsFrom` holds at the heaps of `fun _ => True`**, for every body (`Source.exec_mono`).
-/
theorem SelfTailCallsFrom.trivial
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {globals : GlobalInfo} {declaration : Decl .impure} {body : Code .impure} :
    SelfTailCallsFrom applyClosure globals declaration body fun _ => True :=
  fun R _ _ _ _ _ _ _ _ _ execution =>
    Source.exec_mono (rt := Source.withCall (CertiLean.Runtime.model
        ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)) R)
      (fun _ _ _ _ _ call => ⟨call, True.intro⟩) execution

/--
**A self tail callee certified by the closure cases at room 0 refines under the closed calls of
its module (claim level 1).** `moduleEntryClosureSpinesRefinesTo_tailsExits` at the room 0 and the
heaps of `fun _ => True`: the counts at headroom 0 have the room 0 (`CountsFit.of_countsReady`) and
every run makes its calls from such heaps (`SelfTailCallsFrom.trivial`), so neither `fitsRoom` nor
`restrict` is left. For every program, runtime and code map.
-/
theorem moduleEntryClosureSpinesRefinesTo_tailsZero (exits : Bool) {applies : Bool}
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
            f.callee.code (fun _ _ _ _ => True) exits ∧
            ∀ {g : Name} {info : Direct.FunctionInfo}
              (source :
                CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
                  f.callee.directContext LP64ClightContext.context g info) block,
              (clightModel program runtime).findSymbol source.identifier = some block →
                code g = .pointer block Offset.zero)
    (value : declaration.value = .code body) :
    ModuleEntryClosureSpinesRefinesTo program runtime projectionIds globals [declaration] function
      declaration body code keep (fun _ => false) (fun _ => false) spines 0 true applyClosure :=
  moduleEntryClosureSpinesRefinesTo_tailsExits exits checkedProgramInput applications
    resultsObjects keep (fits := fun _ => True) (fun counts _ => CountsFit.of_countsReady counts)
    primitiveCalls SelfTailCallsFrom.trivial entry value

/--
**A self tail body at the inline-closure header, certified by the closure cases, refines under the
closed calls of its module (claim level 1).**

`moduleEntryClosureSpinesRefinesTo_tailsZero` for an input with the entry facts `ready` and the body
facts `body` evaluated with the inline-closure header (`inline`), at the program
`input.headerProgram inline`, the runtime `ClosureApplicationRuntimeLayer.extend` of
`input.headerRuntime inline` with the generated-main projection identifiers, and the matched
saturating applications of a call relation `call` whose calls are counted runs of the functions
that `code` points to (`callees`) that keep the locals of the caller (`reads`) and return objects
(`results`), for the module of its declaration alone, a code map that points every function of the
callee's context to the block of its emitted C function (`pointers`) and the body `input.code`
certified by `ClosureCasesReadyOn … paps applies [] true spines` (self tail calls allowed) over the
generated callee `ready.callee body` on the owned parameters that `keep` selects, no borrowed,
tagged or shared local and the room 0 (`bodyReady`): `input.function` refines `input.code` from
the callers whose arguments have the spines of `spines` (`ModuleEntryClosureSpinesRefinesTo`). For
every program, runtime, code map, function map and list `paps`.
-/
theorem Input.CalleeEntryReady.headerEntryClosureTailsRefinesToExits (exits : Bool) {input : Input}
    (ready : input.CalleeEntryReady) (body : input.CalleeBody) (inline : input.inlineClosure = true)
    {globals : GlobalInfo} (keep : Param .impure → Bool) (spines : List (FVarId × List Nat))
    (paps : List Name) (applies : Bool)
    {call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {code : Name → Value} {functions : Name → Option Clight.Function}
    (callees :
      CalleesRun (input.headerProgram inline) (input.headerRuntime inline)
        Program.GeneratedMainInlineHeader.identifiers.projection code call)
    (reads :
      ∀ name arguments state finalState result,
        call name arguments state finalState result →
          ∀ fvarId, finalState.read fvarId = state.read fvarId)
    (results :
      ∀ {name : Name} {arguments : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        call name arguments state finalState result → result.IsObject)
    (pointers :
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source :
          CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
            (ready.callee body (input.headerProgram inline)
              (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
                (input.headerRuntime inline))).directContext
            LP64ClightContext.context f info)
        block,
        (clightModel (input.headerProgram inline)
            (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
              (input.headerRuntime inline))).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    (bodyReady :
      ClosureCasesReadyOn input.programCertificate (input.headerProgram inline)
        (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
          (input.headerRuntime inline))
        Program.GeneratedMainInlineHeader.identifiers.projection [input.declaration]
        ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
          globals)
        functions
        (ready.callee body (input.headerProgram inline)
          (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
            (input.headerRuntime inline)))
        paps applies [] true spines (fun _ => none)
        ((input.declaration.params.toList.filter keep).map Param.fvarId) [] 0 [] []
        input.code (fun _ _ _ _ => True) exits) :
    ModuleEntryClosureSpinesRefinesTo (input.headerProgram inline)
      (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
        (input.headerRuntime inline))
      Program.GeneratedMainInlineHeader.identifiers.projection globals [input.declaration]
      input.function input.declaration input.code code keep (fun _ => false) (fun _ => false)
      spines 0 true (MatchedApplyClosure call) :=
  moduleEntryClosureSpinesRefinesTo_tailsZero exits rfl (countedApplicationsRefine callees reads)
    (MatchedApplyClosure.isObject results) keep
    (fun _ _ _ _ primitive => ready.notExtern (Source.Model.Prim.mem_primNames primitive))
    ⟨⟨ready.callee body _ _, ready.parametersNodup, ready.notExtern⟩, rfl, rfl, rfl, bodyReady,
      pointers⟩
    ready.value

/-- Specialize the loop simulation to the original return rules. -/
theorem Input.CalleeEntryReady.headerEntryClosureTailsRefinesTo {input : Input}
    (ready : input.CalleeEntryReady) (body : input.CalleeBody) (inline : input.inlineClosure = true)
    {globals : GlobalInfo} (keep : Param .impure → Bool) (spines : List (FVarId × List Nat))
    (paps : List Name) (applies : Bool)
    {call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {code : Name → Value} {functions : Name → Option Clight.Function}
    (callees :
      CalleesRun (input.headerProgram inline) (input.headerRuntime inline)
        Program.GeneratedMainInlineHeader.identifiers.projection code call)
    (reads :
      ∀ name arguments state finalState result,
        call name arguments state finalState result →
          ∀ fvarId, finalState.read fvarId = state.read fvarId)
    (results :
      ∀ {name : Name} {arguments : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        call name arguments state finalState result → result.IsObject)
    (pointers :
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source :
          CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
            (ready.callee body (input.headerProgram inline)
              (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
                (input.headerRuntime inline))).directContext
            LP64ClightContext.context f info)
        block,
        (clightModel (input.headerProgram inline)
            (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
              (input.headerRuntime inline))).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    (bodyReady :
      ClosureCasesReadyOn input.programCertificate (input.headerProgram inline)
        (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
          (input.headerRuntime inline))
        Program.GeneratedMainInlineHeader.identifiers.projection [input.declaration]
        ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
          globals)
        functions
        (ready.callee body (input.headerProgram inline)
          (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
            (input.headerRuntime inline)))
        paps applies [] true spines (fun _ => none)
        ((input.declaration.params.toList.filter keep).map Param.fvarId) [] 0 [] []
        input.code) :
    ModuleEntryClosureSpinesRefinesTo (input.headerProgram inline)
      (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
        (input.headerRuntime inline))
      Program.GeneratedMainInlineHeader.identifiers.projection globals [input.declaration]
      input.function input.declaration input.code code keep (fun _ => false) (fun _ => false)
      spines 0 true (MatchedApplyClosure call) :=
  Input.CalleeEntryReady.headerEntryClosureTailsRefinesToExits false ready body inline keep spines paps
    applies callees reads results pointers bodyReady

end Closing

end CertiLean.EndToEnd
