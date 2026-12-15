/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureOwnedCalls
import CertiLean.EndToEnd.Closing.ClosureModuleAt
import CertiLean.Simulation.Concrete.Closure.OwnedCallsAt

/-!
# The module claim of a body with owned releases, back to the closure blocks

`ModuleEntryClosureOwnedRefines` (`EndToEnd/Closing/ClosureOwned.lean`) states the run of a body
that releases owned parameters before its `cases` part from the callers whose memory has the
counts and relates the closure objects of the source heap to their blocks
(`EmbeddedClosureHeapRelation`), and drops that relation at the return. Its form here gives it
back:

* `ModuleEntryClosureOwnedRefinesAt program runtime projectionIds globals P function declaration
  body code keep tagged shared room closures applyClosure`: every terminating run of `body`, as in
  `ModuleEntryClosureOwnedRefines`, is a `ClightCallRunAt` of `function` at the counts at headroom
  0 and the closure heap relation at `code` (`WithCounts 0 …`): from every caller whose memory has
  the counts and the closure blocks of the source heap, the call returns to a memory with the
  counts and the closure blocks of the final source heap;
* `Closing.moduleEntryClosureOwnedRefinesAt_closed`: the claim for a body certified by
  `ClosureCasesReady … paps` at the closure heap relation, under closed calls that are such runs,
  when `code` points every function to the block of its emitted C function
  (`ClosureCasesReadyOn.closureCountedCallRunAt`);
* `Closing.Input.CalleeEntryReady.headerEntryClosureOwnedCallsRefinesAt`: the claim at the
  inline-closure header for a module of counted members, whose body is certified at the closure
  heap relation once the closed calls of the module are `ClosureOwnedCallsRefineAt` at `code`
  (`ClosureOwnedCallsRefineAt.of_closedCall`).

The results hold for every program, runtime, module, code map, predicates `keep`, `tagged` and
`shared`, room and closure applications. Claim level (1).
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/--
`ModuleEntryClosureOwnedRefinesAt program runtime projectionIds globals P function declaration
body code keep tagged shared room closures applyClosure`: in the model of the top-half primitives
with the closure applications `applyClosure`, the partial applications at the arities `globals`
and the calls of the module `P` closed, every terminating run of `body`, entered with arguments of
the parameter types of `declaration` bound in the frame `Source.Model.enter state`, to `result` in
`bodyState`, from a state where the arguments of the parameters that `keep` selects are
`Runtime.ArgumentsReady` at `closures`, the counts have room for `room` increments, the arguments
of the parameters that `tagged` selects are constructor values and those of the parameters that
`shared` selects are `Runtime.SharedValues`, is a `ClightCallRunAt` of `function` in
`clightModel program runtime` at the projection identifiers `projectionIds`, at the counts at
headroom 0 and the closure heap relation at the code map `code`, from the entries of the arguments
at the parameters that are not void (`nonvoidEntries`), from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type of the result
type of `declaration`. Claim level (1).
-/
def ModuleEntryClosureOwnedRefinesAt (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (body : Code .impure) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (room : Nat) (closures : Bool)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ∀ arguments state entryState result bodyState,
    CertiLean.Runtime.ArgumentsReady (keptArguments keep declaration.params.toList arguments)
        state closures →
    CountsFit room state →
    (∀ value ∈ keptArguments tagged declaration.params.toList arguments,
      ObjectTagDiscriminant state value) →
    CertiLean.Runtime.SharedValues (keptArguments shared declaration.params.toList arguments)
        state →
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
        .empty entryState body (.returned result bodyState) →
    ClightCallRunAt
      (WithCounts 0 fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      program runtime projectionIds function (GeneratedValueType · declaration.type)
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

namespace Closing

/--
**A body that releases owned parameters before its `cases` part refines under closed calls that
refine, back to the callers that hold the counts and the closure blocks (claim level 1).**

For calls of the module `P` under the primitives with the closure applications `applyClosure`
and the partial applications at the arities `globals` that are runs of the functions `functions`
at headroom 0 from and to the callers whose memory holds the closure blocks of the source heap at
`code`, from all the arguments (`refined`) and from the arguments that the C functions take
(`entries`), applications of `applyClosure` that refine the external call of `lean_apply_n` at
`code` and headroom 0 (`applications`) with object results (`resultsObjects`), and a generated
callee of `declaration`, emitted in the context of the function section of `input` and lowered to
`function`, whose body `body` (`value`) is certified by `ClosureCasesReady … paps` at the closure
heap relation on the owned parameters that `keep` selects, no borrowed local, the room `room` and
the parameters that `tagged` and `shared` select, with `code` at the emitted C function of every
function (`entry`), under parameters with distinct names (`paramsNodup`): `function` refines
`body` under the closed calls of `P` back to the callers that hold the counts and the closure
blocks (`ModuleEntryClosureOwnedRefinesAt … keep tagged shared room closures applyClosure`) at
every `closures` that is `false` when `shared` selects a parameter (`sharedClosures`), by
`ClosureCasesReadyOn.closureCountedCallRunAt` with no spine
(`CountedClightCallRunAbove.clightCallRunAt`).
-/
theorem moduleEntryClosureOwnedRefinesAt_closed {input : Input} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function} {globals : GlobalInfo}
    {code : Name → Value}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (refined :
      CallsRefineAt
        (WithCounts 0 fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        program runtime projectionIds P functions
        (Source.closedCall
          (rt := CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
          P ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call
          Source.Model.enter Source.Model.leave))
    (entries :
      CallsRefineWith
        (fun name =>
          EntriesRun
            (ClightCallRunAt
              (WithCounts 0 fun allocation sourceState memory =>
                EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
              program runtime projectionIds)
            P name)
        P functions
        (Source.closedCall
          (rt := CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
          P ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call
          Source.Model.enter Source.Model.leave))
    (applications : CountedApplicationsRefine runtime projectionIds code applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        applyClosure closureValue values state finalState result → result.IsObject)
    {function : Clight.Function} {declaration : Decl .impure} {body : Code .impure}
    (keep tagged shared : Param .impure → Bool) {room : Nat} {closures : Bool}
    (paramsNodup : (declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (sharedClosures : closures = true → ∀ param, shared param = false)
    {paps : List Name}
    (entry :
      ∃ callee : GeneratedCallee program runtime,
        callee.declaration = declaration ∧
          callee.baseContext = input.resolved.context input.runtime ∧
          callee.lowered.function = function ∧
          ClosureCasesReady input.programCertificate program runtime projectionIds P
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
            functions callee paps
            ((callee.declaration.params.toList.filter keep).map Param.fvarId) [] room
            ((callee.declaration.params.toList.filter tagged).map Param.fvarId)
            ((callee.declaration.params.toList.filter shared).map Param.fvarId) callee.code
            (fun code allocation sourceState memory =>
              EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory) ∧
            ∀ {f : Name} {info : Direct.FunctionInfo}
              (source :
                CertiLean.EmitC.Simulation.PartialApplicationSourceFunction callee.directContext
                  LP64ClightContext.context f info) block,
              (clightModel program runtime).findSymbol source.identifier = some block →
                code f = .pointer block Offset.zero)
    (value : declaration.value = .code body) :
    ModuleEntryClosureOwnedRefinesAt program runtime projectionIds globals P function declaration
      body code keep tagged shared room closures applyClosure := by
  intro arguments state entryState result bodyState ready fits tags sharedArguments typed bound
    execution
  obtain ⟨callee, declaration_eq, baseContext_eq, function_eq, bodyReady, codePointers⟩ := entry
  have code_eq : callee.code = body := by
    have calleeValue := callee.value
    rw [declaration_eq, value] at calleeValue
    exact (DeclValue.code.inj calleeValue).symm
  subst declaration_eq function_eq code_eq
  exact CountedClightCallRunAbove.clightCallRunAt
    (ClosureCasesReadyOn.closureCountedCallRunAt (fun _ _ _ => True) checkedProgramInput
      (fun _ _ _ _ _ call => call) applications resultsObjects callee baseContext_eq refined
      (fun _ _ => entries) codePointers keep tagged shared (spines := []) bodyReady ready fits tags
      (fun _ _ _ _ member => nomatch member) nofun sharedArguments sharedClosures paramsNodup typed
      bound execution)

/--
**A body at the inline-closure header that releases owned parameters before its `cases` part and
calls functions of its module refines back to the callers that hold the counts and the closure
blocks (claim level 1).**

`headerEntryClosureOwnedCallsRefines` with the claim `ModuleEntryClosureOwnedRefinesAt`: for the
module `(members ++ others).map Input.declaration`, whose members `members` are certified by
`CalleeBodyReadyAt … true` over that module (`memberCallees`), whose other declarations `others`
no link names (`unlinked`), with no name of a modeled extern (`notExtern`) and distinct names
(`nodup`), at a body `input.code` certified by `ClosureCasesReady … paps` at the closure heap
relation (`bodyReady`) once the closed calls of the module are `ClosureOwnedCallsRefineAt … code
paps` at every code map `code` whose closure applications refine the external call of
`lean_apply_n` at headroom 0 and return objects and which maps every function to the block of its
emitted C function, when `code` is such a map (`callees`, `pointers`, for every `f`, not only those
of `paps`). Every member is emitted in the same base context, so such a map points every function
of each of them too; the closed calls of the module are then runs at the closure heap relation
(`ReadySignaturesAt.countedCallsRefineAt` with `callsRefineAt_closureLinks`), so they are
`ClosureOwnedCallsRefineAt` (`ClosureOwnedCallsRefineAt.of_closedCall`), and the claim is
`moduleEntryClosureOwnedRefinesAt_closed`.
-/
theorem Input.CalleeEntryReady.headerEntryClosureOwnedCallsRefinesAt {input : Input}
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
        (∀ {f : Name} {info : Direct.FunctionInfo}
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
            code f = .pointer block Offset.zero) →
        ClosureOwnedCallsRefineAt input.programCertificate (input.headerProgram inline)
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
          paps ((input.declaration.params.toList.filter keep).map Param.fvarId) [] room
          ((input.declaration.params.toList.filter tagged).map Param.fvarId)
          ((input.declaration.params.toList.filter shared).map Param.fvarId) input.code
          (fun code allocation sourceState memory =>
            EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)) :
    ModuleEntryClosureOwnedRefinesAt (input.headerProgram inline)
      (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
        (input.headerRuntime inline))
      Program.GeneratedMainInlineHeader.identifiers.projection globals
      ((members ++ others).map Input.declaration) input.function input.declaration input.code
      code keep tagged shared room closures (MatchedApplyClosure call) := by
  have names : (((members ++ others).map Input.declaration).map (·.name)).Nodup := by
    rw [List.map_map]
    exact nodup
  have baseContext_eq :
      (ready.callee body (input.headerProgram inline)
          (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
            (input.headerRuntime inline))).baseContext =
        input.resolved.context input.runtime := rfl
  have transported :
      ∀ {code : Name → Value},
        (∀ {f : Name} {info : Direct.FunctionInfo}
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
            code f = .pointer block Offset.zero) →
      ∀ {target :
          GeneratedCallee (input.headerProgram inline)
            (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
              (input.headerRuntime inline))},
        target.baseContext = input.resolved.context input.runtime →
        ∀ {f : Name} {info : Direct.FunctionInfo}
          (source :
            CertiLean.EmitC.Simulation.PartialApplicationSourceFunction target.directContext
              LP64ClightContext.context f info) block,
          (clightModel (input.headerProgram inline)
              (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
                (input.headerRuntime inline))).findSymbol source.identifier = some block →
            code f = .pointer block Offset.zero := by
    intro code pointers target same f info source block found
    have requires :
        Direct.requireFunction
            (ready.callee body (input.headerProgram inline)
              (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
                (input.headerRuntime inline))).directContext f =
          Direct.requireFunction target.directContext f := by
      rw [target.context_eq,
        (ready.callee body (input.headerProgram inline)
          (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
            (input.headerRuntime inline))).context_eq, same, baseContext_eq]
      rfl
    exact pointers
      { source with requireFunctionEmission := requires.trans source.requireFunctionEmission }
      block found
  obtain ⟨_, signaturesReady⟩ :=
    moduleSignaturesReady rfl links linked memberCallees unlinked notExtern nodup
  have undeclared :
      ∀ d ∈ (members ++ others).map Input.declaration, d.name ∉ Source.primNames := by
    intro d declarationMem
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
    exact notExtern other otherMem
  have outside :
      ∀ name arguments state finalState result,
        ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
            globals).call name arguments state finalState result →
          ∀ d ∈ (members ++ others).map Input.declaration, d.name ≠ name :=
    primsCall_outside undeclared
  have refined := fun {code : Name → Value} pointers =>
    signaturesReady.countedCallsRefineAt (DeclaredNonvoid.of_outside outside)
      (callsRefineAt_closureLinks rfl links linked
        (fun member memberMem => notExtern member (List.mem_append_left _ memberMem)) undeclared
        code)
      (fun signature_eq => transported pointers (signaturesReady.baseContext_eq signature_eq))
  exact moduleEntryClosureOwnedRefinesAt_closed rfl (refined pointers).1 (refined pointers).2
    (countedApplicationsRefine callees reads) (MatchedApplyClosure.isObject results) keep tagged
    shared paramsNodup sharedClosures
    ⟨_, rfl, baseContext_eq, rfl,
      bodyReady fun applications resultsObjects pointers =>
        ClosureOwnedCallsRefineAt.of_closedCall rfl (refined pointers).1 (refined pointers).2
          applications resultsObjects names outside,
      pointers⟩
    ready.value

end Closing

end CertiLean.EndToEnd
