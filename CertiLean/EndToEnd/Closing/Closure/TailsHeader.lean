/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.Owned
public import CertiLean.EndToEnd.Closing.Closure.TailsCall

/-!
# The claim of a self tail body of the line route at the inline-closure header

* `Closing.Input.CalleeEntryReady.headerEntryClosureTailsRefinesTo`: the claim
  `ModuleEntryClosureSpinesRefinesTo` of a body at the inline-closure header,
  the module of its declaration alone, certified by `ClosureCasesReadyOn … true …` (self tail calls
  allowed) with no tagged and no shared parameter, at closures and room 0, an instance of
  `moduleEntryClosureSpinesRefinesTo_tailsExits`.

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

namespace Closing

section

variable {wide : Bool} (exits : Bool) {input : Input} (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (inline : input.inlineClosure = true) {globals : GlobalInfo}
    (keep : Param .impure → Bool) (spines : List (FVarId × List Nat)) (paps : List Name)
    (applies : Bool)
    {call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop} {code : Name → Value}
    {functions : Name → Option Clight.Function}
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

include input ready body inline globals keep spines paps applies call code functions callees
    reads results pointers

/-- Specialize the path simulation to the generated header and the caller's
matched closure relation. The original application obligations are identical. -/
theorem Input.CalleeEntryReady.headerPathRuns
    (safe : wide = true → narrowSwitches spines input.code = true)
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
        ((input.declaration.params.toList.filter keep).map Param.fvarId) [] [] []
        input.code (fun _ _ _ _ => True) exits) :
    ModulePathRuns wide (input.headerProgram inline)
      (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
        (input.headerRuntime inline))
      Program.GeneratedMainInlineHeader.identifiers.projection globals [input.declaration]
      input.function input.declaration input.code code keep (fun _ => false) (fun _ => false)
      spines 0 true (MatchedApplyClosure call) :=
  modulePathRuns exits rfl (countedApplicationsRefine callees reads)
    (MatchedApplyClosure.isObject results) keep
    (fun _ _ _ _ primitive => ready.notExtern (Source.Model.Prim.mem_primNames primitive))
    ⟨⟨ready.callee body _ _, ready.parametersNodup, ready.notExtern⟩, rfl, rfl, rfl, bodyReady,
      pointers⟩
    safe ready.value

/--
**A self tail body at the inline-closure header, certified by the closure cases, refines under the
closed calls of its module (compiler IR → C refinement).**

`moduleEntryClosureSpinesRefinesTo_tailsExits` at room 0 for an input with the entry facts `ready`
and the body facts `body` evaluated with the inline-closure header (`inline`), at the program
`input.headerProgram inline`, the runtime `ClosureApplicationRuntimeLayer.extend` of
`input.headerRuntime inline` with the generated-main projection identifiers, and the matched
saturating applications of a call relation `call` whose calls are counted runs of the functions
that `code` points to (`callees`) that keep the locals of the caller (`reads`) and return objects
(`results`), for the module of its declaration alone, a code map that points every function of the
callee's context to the block of its emitted C function (`pointers`) and the body `input.code`
certified by `ClosureCasesReadyOn … paps applies [] true spines` (self tail calls allowed) over the
generated callee `ready.callee body` on the owned parameters that `keep` selects, no borrowed,
tagged or shared local (`bodyReady`): `input.function` refines `input.code` from the callers
whose arguments have the spines of `spines` (`ModuleEntryClosureSpinesRefinesTo`). For
every program, runtime, code map, function map and list `paps`.
-/
theorem Input.CalleeEntryReady.headerEntryClosureTailsRefinesToExits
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
        ((input.declaration.params.toList.filter keep).map Param.fvarId) [] [] []
        input.code (fun _ _ _ _ => True) exits) :
    ModuleEntryClosureSpinesRefinesTo (input.headerProgram inline)
      (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
        (input.headerRuntime inline))
      Program.GeneratedMainInlineHeader.identifiers.projection globals [input.declaration]
      input.function input.declaration input.code code keep (fun _ => false) (fun _ => false)
      spines 0 true (MatchedApplyClosure call) :=
  headerPathRuns (wide := false) exits ready body inline keep spines paps applies callees
    reads results pointers (fun h => nomatch h) bodyReady

/-- Specialize the loop simulation to the original return rules. -/
theorem Input.CalleeEntryReady.headerEntryClosureTailsRefinesTo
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
        ((input.declaration.params.toList.filter keep).map Param.fvarId) [] [] []
        input.code) :
    ModuleEntryClosureSpinesRefinesTo (input.headerProgram inline)
      (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
        (input.headerRuntime inline))
      Program.GeneratedMainInlineHeader.identifiers.projection globals [input.declaration]
      input.function input.declaration input.code code keep (fun _ => false) (fun _ => false)
      spines 0 true (MatchedApplyClosure call) :=
  Input.CalleeEntryReady.headerEntryClosureTailsRefinesToExits false ready body inline keep spines paps
    applies callees reads results pointers bodyReady

end

end Closing

end CertiLean.EndToEnd
