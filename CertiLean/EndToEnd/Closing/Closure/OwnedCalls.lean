/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.Owned
public import CertiLean.Simulation.Concrete.Closure.OwnedCalls

/-!
# The module claim of a body with owned releases that calls callees releasing owned parameters

`Closing.Input.CalleeEntryReady.headerEntryClosureOwnedPapRefines` states the claim of a body at
the inline-closure header that releases owned parameters before it applies closures, under the
closed calls of a module whose members are all certified by the counted route. A body that also
calls a function `g` of its module whose own body releases owned parameters before it applies
closures (`ClosureOwnedBodyReady.ownedCall`) needs the calls of `g` as runs from the caller's
owned locals, which the closed calls of the module give (`ClosureOwnedCallsRefine.of_closedCall`)
but only inside the proof of the claim:

* `Closing.Input.CalleeEntryReady.headerEntryClosureOwnedCallsRefines`: the same claim for a module
  of counted members `members` and other declarations `others` that no link names, whose body is
  certified by `ClosureCasesReady` from the closed calls of the module as `ClosureOwnedCallsRefine`
  at every code map whose closure applications refine.

All results hold for every program, runtime, module, predicates `keep`, `tagged` and `shared`,
room and closure applications. Compiler IR → C refinement.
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

/--
**A body at the inline-closure header that releases owned parameters before it applies closures
and calls functions of its module that release owned parameters refines from callers whose
selected arguments are ready and whose counts have room (compiler IR → C refinement).**

`headerEntryClosureOwnedPapRefines` for the module `(members ++ others).map Input.declaration`,
whose members `members` are certified by `CalleeBodyReadyAt … true` over that module
(`memberCallees`), whose other declarations `others` no link names (`unlinked`), with no name of
a modeled extern (`notExtern`) and distinct names (`nodup`), at a body `input.code` certified by
`ClosureCasesReady … paps` (`bodyReady`) once the closed calls of the module are
`ClosureOwnedCallsRefine … code paps` at every code map `code` whose closure applications refine the
external call of `lean_apply_n` at headroom 0 and return objects. The closed calls of the module
are counted runs of the members (`moduleSignaturesReady`), so they are `ClosureOwnedCallsRefine`
(`ClosureOwnedCallsRefine.of_closedCall`), and the claim follows as for
`headerEntryClosureOwnedPapRefines` (`moduleEntryClosureOwnedRefines_closed`). The members also pass
the setter check at `calls = false` (`guarded`, `Runtime.declsGuarded false`).
-/
theorem Input.CalleeEntryReady.headerEntryClosureOwnedCallsRefines {input : Input}
    (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    (inline : input.inlineClosure = true) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {members others : List Input}
    {globals : GlobalInfo} (keep tagged shared : Param .impure → Bool) (room : Nat)
    (closures : Bool) (sharedClosures : closures = true → ∀ param, shared param = false)
    {paps : List Name}
    {call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {code : Name → Value}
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
    (memberCallees :
      ∀ member ∈ members,
        ∃ callee :
            GeneratedCallee (input.headerProgram inline)
              (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
                (input.headerRuntime inline)),
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            CalleeBodyReadyAt input.programCertificate (input.headerProgram inline)
              (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
                (input.headerRuntime inline))
              Program.GeneratedMainInlineHeader.identifiers.projection
              ((members ++ others).map Input.declaration)
              ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
                globals)
              (moduleLinkedFunctions members links) callee true [] callee.code)
    (unlinked : ∀ other ∈ others, links.lookup other.declaration.name = none)
    (notExtern : ∀ member ∈ members ++ others, member.declaration.name ∉ Source.primNames)
    (nodup : ((members ++ others).map fun member => member.declaration.name).Nodup)
    (paramsNodup : (input.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (pointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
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
      (∀ {code : Name → Value},
        CountedApplicationsRefine
            (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
              (input.headerRuntime inline))
            Program.GeneratedMainInlineHeader.identifiers.projection code
            (MatchedApplyClosure call) 0 →
        (∀ {closureValue : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
          {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          MatchedApplyClosure call closureValue values state finalState result →
            result.IsObject) →
        ClosureOwnedCallsRefine input.programCertificate (input.headerProgram inline)
          (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
            (input.headerRuntime inline))
          Program.GeneratedMainInlineHeader.identifiers.projection
          ((members ++ others).map Input.declaration)
          ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
            globals)
          (moduleLinkedFunctions members links) code paps
          (Source.closedCall
            (rt := CertiLean.Runtime.model
              ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
                globals))
            ((members ++ others).map Input.declaration)
            ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
              globals).call
            Source.Model.enter Source.Model.leave)) →
      ClosureCasesReady input.programCertificate (input.headerProgram inline)
        (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
          (input.headerRuntime inline))
        Program.GeneratedMainInlineHeader.identifiers.projection
        ((members ++ others).map Input.declaration)
        ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
          globals)
        (moduleLinkedFunctions members links)
        (ready.callee body (input.headerProgram inline)
          (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
            (input.headerRuntime inline)))
        paps ((input.declaration.params.toList.filter keep).map Param.fvarId) []
        ((input.declaration.params.toList.filter tagged).map Param.fvarId)
        ((input.declaration.params.toList.filter shared).map Param.fvarId) input.code)
    (guarded : CertiLean.Runtime.declsGuarded false (members.map Input.declaration) = true) :
    ModuleEntryClosureOwnedRefines (input.headerProgram inline)
      (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
        (input.headerRuntime inline))
      Program.GeneratedMainInlineHeader.identifiers.projection globals
      ((members ++ others).map Input.declaration) input.function input.declaration input.code
      code keep tagged shared room closures (MatchedApplyClosure call) := by
  have names : (((members ++ others).map Input.declaration).map (·.name)).Nodup := by
    rw [List.map_map]
    exact nodup
  obtain ⟨_, readies⟩ :=
    moduleSignaturesReady rfl links linked memberCallees unlinked notExtern nodup fun _ => guarded
  have nonvoid :=
    DeclaredNonvoid.of_outside (calls :=
      ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
        globals).call)
      (primsCall_outside fun d declarationMem => by
        obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
        exact notExtern other otherMem)
  have refined := readies.countedCallsRefine nonvoid (show 1 + 0 < 2 ^ 31 by decide) fun _ => rfl
  have entries :=
    readies.countedCallsRefineEntries nonvoid (show 1 + 0 < 2 ^ 31 by decide) fun _ => rfl
  exact moduleEntryClosureOwnedRefines_closed rfl refined entries
    (countedApplicationsRefine callees reads) (MatchedApplyClosure.isObject results) keep
    tagged shared paramsNodup sharedClosures
    ⟨_, rfl, rfl, rfl,
      bodyReady fun applications resultsObjects =>
        ClosureOwnedCallsRefine.of_closedCall rfl refined entries applications resultsObjects names
          fun _ _ _ _ _ primitive d declarationMem named => by
            obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
            exact notExtern other otherMem (named ▸ Source.Model.Prim.mem_primNames primitive),
      pointers⟩
    ready.value

end Closing

end CertiLean.EndToEnd
