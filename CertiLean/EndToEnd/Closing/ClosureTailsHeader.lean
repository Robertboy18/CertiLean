/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureTailsCall
import CertiLean.EndToEnd.Closing.ClosureOwned

/-!
# The claim of a self tail body of the line route at the inline-closure header

* `Closing.SelfTailCallsFrom`: the named premise of a self tail body certified by the closure
  cases above the room 0: every run of the body under the closed calls of its module makes its
  calls from heaps of `fits` (the premise `restrict` of
  `Closing.moduleEntryClosureSpinesRefinesTo_tails`). `SelfTailCallsFrom.trivial` is its instance
  at the heaps of `fun _ => True`.
* `Closing.HeapCountsFit`: the heaps whose counts have room for increments by `room` in total.
* `Closing.Input.CalleeEntryReady.headerEntryClosureTailsRefinesTo`: the claim
  `ModuleEntryClosureSpinesRefinesTo` of a body at the inline-closure header,
  the module of its declaration alone, certified by `ClosureCasesReadyOn … true …` (self tail calls
  allowed) with no tagged and no shared parameter, at closures, under `SelfTailCallsFrom` at
  `HeapCountsFit room`.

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
**The named premise of a self tail body above the room 0.** `SelfTailCallsFrom applyClosure
globals declaration body fits`: for every call relation `R` whose calls are closed calls of the
module `[declaration]` in the model of the top-half primitives with the closure applications
`applyClosure` and the partial applications of `globals`, every run of the body `body` entered
from arguments shaped for the module, from a heap below its next address, is also a run whose
calls are made from heaps of `fits`. It is the premise `restrict` of
`moduleEntryClosureSpinesRefinesTo_tails`: the restarts of the self tail calls take the room of
the body from it.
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
**A self tail body at the inline-closure header, certified by the closure cases, refines under the
closed calls of its module (claim level 1).**

`moduleEntryClosureSpinesRefinesTo_tails` for an input with the entry facts `ready` and the body
facts `body` evaluated with the inline-closure header (`inline`), at the program
`input.headerProgram inline`, the runtime `ClosureApplicationRuntimeLayer.extend` of
`input.headerRuntime inline` with the generated-main projection identifiers, and the matched
saturating applications of a call relation `call` whose calls are counted runs of the functions
that `code` points to (`callees`) that keep the locals of the caller (`reads`) and return objects
(`results`), for the module of its declaration alone, a code map that points every function of the
callee's context to the block of its emitted C function (`pointers`) and the body `input.code`
certified by `ClosureCasesReadyOn … paps applies [] true spines` (self tail calls allowed) over the
generated callee `ready.callee body` on the owned parameters that `keep` selects, no borrowed,
tagged or shared local and the room `room` (`bodyReady`), under the named premise that every run
makes its calls from heaps whose counts have the room (`SelfTailCallsFrom … (HeapCountsFit
room)`): `input.function` refines `input.code` from the callers whose arguments have the spines of
`spines` (`ModuleEntryClosureSpinesRefinesTo`). For every program, runtime, code map, function map,
list `paps` and room.
-/
theorem Input.CalleeEntryReady.headerEntryClosureTailsRefinesToExits (exits : Bool) {input : Input}
    (ready : input.CalleeEntryReady) (body : input.CalleeBody) (inline : input.inlineClosure = true)
    {globals : GlobalInfo} (keep : Param .impure → Bool) (spines : List (FVarId × List Nat))
    (room : Nat) (paps : List Name) (applies : Bool)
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
    (restrict :
      SelfTailCallsFrom (MatchedApplyClosure call) globals input.declaration input.code
        (HeapCountsFit room))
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
        ((input.declaration.params.toList.filter keep).map Param.fvarId) [] room [] []
        input.code (fun _ _ _ _ => True) exits) :
    ModuleEntryClosureSpinesRefinesTo (input.headerProgram inline)
      (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
        (input.headerRuntime inline))
      Program.GeneratedMainInlineHeader.identifiers.projection globals [input.declaration]
      input.function input.declaration input.code code keep (fun _ => false) (fun _ => false)
      spines room true (MatchedApplyClosure call) :=
  moduleEntryClosureSpinesRefinesTo_tailsExits exits rfl (countedApplicationsRefine callees reads)
    (MatchedApplyClosure.isObject results) keep (fits := HeapCountsFit room)
    (fun _ fits => fits)
    (fun _ _ _ _ primitive => ready.notExtern (Source.Model.Prim.mem_primNames primitive))
    restrict
    ⟨⟨ready.callee body _ _, ready.parametersNodup, ready.notExtern⟩, rfl, rfl, rfl, bodyReady,
      pointers⟩
    ready.value

/-- Specialize the loop simulation to the original return rules. -/
theorem Input.CalleeEntryReady.headerEntryClosureTailsRefinesTo {input : Input}
    (ready : input.CalleeEntryReady) (body : input.CalleeBody) (inline : input.inlineClosure = true)
    {globals : GlobalInfo} (keep : Param .impure → Bool) (spines : List (FVarId × List Nat))
    (room : Nat) (paps : List Name) (applies : Bool)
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
    (restrict :
      SelfTailCallsFrom (MatchedApplyClosure call) globals input.declaration input.code
        (HeapCountsFit room))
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
        ((input.declaration.params.toList.filter keep).map Param.fvarId) [] room [] []
        input.code) :
    ModuleEntryClosureSpinesRefinesTo (input.headerProgram inline)
      (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
        (input.headerRuntime inline))
      Program.GeneratedMainInlineHeader.identifiers.projection globals [input.declaration]
      input.function input.declaration input.code code keep (fun _ => false) (fun _ => false)
      spines room true (MatchedApplyClosure call) :=
  Input.CalleeEntryReady.headerEntryClosureTailsRefinesToExits false ready body inline keep spines room paps
    applies callees reads results pointers restrict bodyReady

end Closing

end CertiLean.EndToEnd
