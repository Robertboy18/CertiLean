/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.Module
public import CertiLean.EndToEnd.Concrete.Closure.CountedAt

/-!
# The module claim of a body that applies closures, back to the closure blocks

`ModuleEntryClosureCountedRefinesWith` (`EndToEnd/Closing/Closure/Module.lean`) states the run of a
body that applies closures from the callers whose memory has the counts and relates the closure
objects of the source heap to their blocks (`EmbeddedClosureHeapRelation`), and drops that
relation at the return. Its form here gives it back:

* `ModuleEntryClosureCountedRefinesAt program runtime projectionIds globals P function
  declaration body code applyClosure`: every terminating run of `body`, as in
  `ModuleEntryClosureCountedRefinesWith`, is a `ClightCallRunAt` of `function` at the counts at
  headroom 0 and the closure heap relation at `code` (`WithCounts 0 …`): from every caller whose
  memory has the counts and the closure blocks of the source heap, the call returns to a memory
  with the counts and the closure blocks of the final source heap;
* `ModuleEntryClosureCountedRefinesAt.toWith`: such a claim is `ModuleEntryClosureCountedRefinesWith`
  at headroom 0, which drops the counts and the closure blocks at the return;
* `Closing.callsRefineAt_closureLinks`: the primitive calls at the names of the function map of a
  module with header links are such runs (the links keep every block, so they keep both parts);
* `Closing.moduleEntryClosureCountedRefinesAt_closures`: the claim for a body certified by
  `ClosureBodyReady` in a module of members certified by `CalleeBodyReadyAt` and of callees whose
  bodies are certified by `ClosureBodyReady`, when `code` points every function to the block of
  its emitted C function (`entry`). The closed calls are such runs
  (`ClosureSignaturesAt.callsRefineAt` with `callsRefineAt_closureLinks`), and the body under them
  is `ClosureBodyReady.closureCountedCallRunAt`;
* `Closing.Input.CalleeEntryReady.entryClosureCalleesRefinesAt`: that claim at the entry facts of
  the callee route, the runtime of the closure applications over a base runtime and the matched
  saturating applications of a call relation whose calls are counted runs of the functions that
  `code` points to, with the callees `others` at their function map `moduleFunctions others`.

The results hold for every program, runtime, module, code map and closure applications. Claim
compiler IR → C refinement.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/--
`ModuleEntryClosureCountedRefinesAt program runtime projectionIds globals P function declaration
body code applyClosure`: in the model of the top-half primitives with the closure applications
`applyClosure`, the partial applications at the arities `globals` and the calls of the module `P`
closed (`(Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P`), every
terminating run of `body`, entered with arguments of the parameter types of `declaration` bound in
the frame `Source.Model.enter state`, to `result` in `bodyState`, is a `ClightCallRunAt` of
`function` in `clightModel program runtime` at the projection identifiers `projectionIds`, at the
counts at headroom 0 and the closure heap relation at the code map `code`, from the entries of
`arguments` at the parameters of `declaration` that are not void (`nonvoidEntries`), from `state`
to `Source.Model.leave state bodyState` with `result`, which has the generated type of the result
type of `declaration`: from every caller whose memory has the counts of `state` and relates its
closure objects to their blocks, the call returns with the counts and the closure blocks of the
final state. Compiler IR → C refinement.
-/
def ModuleEntryClosureCountedRefinesAt (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (body : Code .impure) (code : Name → Value)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ∀ arguments state entryState result bodyState,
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

/-- A `ModuleEntryClosureCountedRefinesAt` claim is `ModuleEntryClosureCountedRefinesWith` at
headroom 0: the counts and the closure blocks at the return are dropped. -/
theorem ModuleEntryClosureCountedRefinesAt.toWith {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {globals : GlobalInfo} {P : List (Decl .impure)} {function : Clight.Function}
    {declaration : Decl .impure} {body : Code .impure} {code : Name → Value}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines :
      ModuleEntryClosureCountedRefinesAt program runtime projectionIds globals P function
        declaration body code applyClosure) :
    ModuleEntryClosureCountedRefinesWith program runtime projectionIds globals P function
      declaration body code 0 applyClosure := by
  intro arguments state entryState result bodyState typed bound execution reserved allocation
    memory argumentValues caller callerLocals callerTemps continuation temporary relation counts
    closures valid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final, -,
      valueRelated, resultTyped⟩ :=
    refines arguments state entryState result bodyState typed bound execution reserved allocation
      memory argumentValues caller callerLocals callerTemps continuation temporary relation
      ⟨counts, closures⟩ valid related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
    valueRelated, resultTyped⟩

namespace Closing

/-- The typed primitive calls of a module with closure applications and partial applications, over
the function map `moduleLinkedFunctions members links` of members none of which a modeled extern
names (`notExtern`) and links with `Header.ExternLink` of each (`linked`), at a module `P` that
declares no modeled extern (`undeclared`), are runs at the counts at headroom 0 and the closure heap
relation at every code map `code`: `moduleFunctions members` maps no primitive name
(`moduleFunctions_eq_none_of_mem_primNames`), and the links refine under every invariant that a
block-preserving call keeps (`Header.callsRefineAt_externLinks`), which both parts are
(`CountsReady.preserveTarget`, `EmbeddedClosureHeapRelation.keepsPreserveTarget`). -/
theorem callsRefineAt_closureLinks {input : Input} {members : List Input}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (undeclared : ∀ d ∈ P, d.name ∉ Source.primNames) {globals : GlobalInfo}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (code : Name → Value) :
    CallsRefineAt
      (WithCounts 0 fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      program runtime projectionIds P (moduleLinkedFunctions members links)
      ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call := by
  obtain ⟨header⟩ := input.headerCertificates.2
  rw [moduleLinkedFunctions_eq_or]
  exact CallsRefineAt.or
    (fun _ _ _ _ _ typedCall _ mapped => by
      rw [moduleFunctions_eq_none_of_mem_primNames notExtern
        (Source.Model.Prim.mem_primNames typedCall.2)] at mapped
      cases mapped)
    (Header.callsRefineAt_externLinks input.programCertificate program checkedProgramInput header
      runtime projectionIds linked undeclared
      fun _ _ _ _ _ _ relation holds extension preservation =>
        ⟨holds.1.preserveTarget relation extension preservation,
          EmbeddedClosureHeapRelation.keepsPreserveTarget code relation extension preservation
            holds.2⟩)

/--
**A body that applies closures refines under the closed calls of a module whose callees apply
closures, back to the callers that hold the counts and the closure blocks (compiler IR → C refinement).**

For members `members`, other declarations `others` with the callees `closureCallees` whose bodies
are certified by `ClosureBodyReady … paps closures`, links `links`, closure applications
`applyClosure` and a body `body` of `declaration` (`value`) certified the same way at a generated
callee lowered to `function`, all as in `moduleEntryClosureCountedRefinesWith_closures`, let `code`
map every function to the block of its emitted C function (`entry`). Then `function` refines `body` under the closed calls of the module
back to the callers that hold the counts and the closure blocks
(`ModuleEntryClosureCountedRefinesAt … globals ((members ++ others).map Input.declaration) …
code applyClosure`): every callee of the module is emitted in the same base context, so `code`
points every function of each of them too (`Direct.requireFunction` reads no current function);
the closed calls are such runs (`ClosureSignaturesAt.callsRefineAt` at the callees of
`ClosureSignaturesAt.exists_of_callees`, the primitive calls by `callsRefineAt_closureLinks`), and the body under them is
`ClosureBodyReady.closureCountedCallRunAt`. At `counted = true` the members also pass the setter
check at `calls = false` (`guarded`, `Runtime.declsGuarded false`).
-/
theorem moduleEntryClosureCountedRefinesAt_closures {input : Input}
    {members others : List Input} {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {counted : Bool}
    {globals : GlobalInfo}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {closures : Name → Option Clight.Function} {code : Name → Value} {paps : List Name}
    (callees :
      ∀ member ∈ members,
        ∃ callee : GeneratedCallee program runtime,
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            CalleeBodyReadyAt input.programCertificate program runtime projectionIds
              ((members ++ others).map Input.declaration)
              ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
              (moduleLinkedFunctions members links) callee counted [] callee.code)
    (closureCallees :
      ∀ other ∈ others, closures other.declaration.name ≠ none →
        ∃ callee : GeneratedCallee program runtime,
          callee.declaration = other.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            closures other.declaration.name = some callee.lowered.function ∧
            ClosureBodyReady input.programCertificate program runtime projectionIds
              ((members ++ others).map Input.declaration)
              ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
              (moduleLinkedFunctions members links) callee paps closures callee.code)
    (declared :
      ∀ {name function}, closures name = some function →
        ∃ other ∈ others, other.declaration.name = name)
    (unlinked : ∀ other ∈ others, links.lookup other.declaration.name = none)
    (notExtern : ∀ member ∈ members ++ others, member.declaration.name ∉ Source.primNames)
    (nodup : ((members ++ others).map fun member => member.declaration.name).Nodup)
    (applications : CountedApplicationsRefine runtime projectionIds code applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        applyClosure closureValue values state finalState result → result.IsObject)
    {function : Clight.Function} {declaration : Decl .impure} {body : Code .impure}
    (entry :
      ∃ callee : GeneratedCallee program runtime,
        callee.declaration = declaration ∧
          callee.baseContext = input.resolved.context input.runtime ∧
          callee.lowered.function = function ∧
          ClosureBodyReady input.programCertificate program runtime projectionIds
            ((members ++ others).map Input.declaration)
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
            (moduleLinkedFunctions members links) callee paps closures callee.code ∧
            ∀ {f : Name} {info : Direct.FunctionInfo}
              (source :
                CertiLean.EmitC.Simulation.PartialApplicationSourceFunction callee.directContext
                  LP64ClightContext.context f info) block,
              (clightModel program runtime).findSymbol source.identifier = some block →
                code f = .pointer block Offset.zero)
    (value : declaration.value = .code body)
    (guarded :
      counted = true →
        CertiLean.Runtime.declsGuarded false (members.map Input.declaration) = true :=
      by exact fun allowed => absurd allowed Bool.false_ne_true) :
    ModuleEntryClosureCountedRefinesAt program runtime projectionIds globals
      ((members ++ others).map Input.declaration) function declaration body code
      applyClosure := by
  obtain ⟨callee, declaration_eq, baseContext_eq, function_eq, ready, pointers⟩ := entry
  have transported :
      ∀ {target : GeneratedCallee program runtime},
        target.baseContext = input.resolved.context input.runtime →
        ∀ {f : Name} {info : Direct.FunctionInfo}
          (source :
            CertiLean.EmitC.Simulation.PartialApplicationSourceFunction target.directContext
              LP64ClightContext.context f info) block,
          (clightModel program runtime).findSymbol source.identifier = some block →
            code f = .pointer block Offset.zero := by
    intro target same f info source block found
    have requires :
        Direct.requireFunction callee.directContext f =
          Direct.requireFunction target.directContext f := by
      rw [target.context_eq, callee.context_eq, same, baseContext_eq]
      rfl
    exact pointers
      { source with requireFunctionEmission := requires.trans source.requireFunctionEmission }
      block found
  have names :
      (((members ++ others).map Input.declaration).map (·.name)).Nodup := by
    rw [List.map_map]
    exact nodup
  obtain ⟨_, signaturesReady⟩ :=
    moduleSignaturesReady checkedProgramInput links linked callees unlinked notExtern nodup guarded
  have undeclared :
      ∀ d ∈ (members ++ others).map Input.declaration, d.name ∉ Source.primNames := by
    intro d declarationMem
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
    exact notExtern other otherMem
  have outside :
      ∀ name arguments state finalState result,
        ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call name
          arguments state finalState result →
          ∀ d ∈ (members ++ others).map Input.declaration, d.name ≠ name :=
    primsCall_outside undeclared
  obtain ⟨_, readies⟩ :=
    ClosureSignaturesAt.exists_of_callees (closures := closures) (code := code) (paps := paps)
      signaturesReady
      (fun d declarationMem mapped => by
        obtain ⟨member, -, rfl⟩ := List.mem_map.mp declarationMem
        obtain ⟨function, mappedEq⟩ := Option.ne_none_iff_exists'.mp mapped
        obtain ⟨other, otherMem, named⟩ := declared mappedEq
        have same :=
          Source.eq_of_mem_of_name_eq names
            (List.mem_map_of_mem (List.mem_append_right _ otherMem)) declarationMem named
        rw [← same] at mapped ⊢
        obtain ⟨target, target_eq, targetContext, targetFunction, targetReady⟩ :=
          closureCallees other otherMem mapped
        exact ⟨target, target_eq, targetContext, targetFunction, targetReady,
          fun _ => transported targetContext⟩)
      (fun mapped => by
        obtain ⟨other, otherMem, named⟩ := declared mapped
        exact ⟨_, List.mem_map_of_mem (List.mem_append_right _ otherMem), named⟩)
      names outside applications resultsObjects
  have refined :=
    readies.callsRefineAt (DeclaredNonvoid.of_outside outside)
      (callsRefineAt_closureLinks checkedProgramInput links linked
        (fun member memberMem => notExtern member (List.mem_append_left _ memberMem)) undeclared
        code)
      (fun signature_eq => transported (readies.signaturesReady.baseContext_eq signature_eq))
      (fun callee_eq => transported (readies.baseContext_eq callee_eq))
  intro arguments state entryState result bodyState typed bound execution
  have code_eq : callee.code = body := by
    have calleeValue := callee.value
    rw [declaration_eq, value] at calleeValue
    exact (DeclValue.code.inj calleeValue).symm
  subst declaration_eq function_eq code_eq
  exact CountedClightCallRunAbove.clightCallRunAt
    (ClosureBodyReady.closureCountedCallRunAt (fun _ _ _ => True) checkedProgramInput
      (fun _ _ _ _ _ call => call) refined.1 callee (fun _ _ => refined.2.1) refined.2.2
      applications resultsObjects baseContext_eq pointers ready typed bound execution)


/--
**A module whose bodies apply closures between their other nodes refines back to the callers that
hold the counts and the closure blocks (compiler IR → C refinement).** The bodies have no join points and no
nonpersistent releases.

Let every member of `members` have a generated callee of its declaration, emitted in the context of
the function section of `input`, whose lowered function `moduleLinkedFunctions members links` maps
the member's name to and whose body is `BodyReadyWith … counted [] [] false false applies` for the
module, its top-half primitives with the closure applications `applyClosure` and the partial
applications at the arities `globals`, and that function map (`callees`): with `applies = true`, a
body with partial applications, calls of members and closure applications in any order, in the arms
of its `cases` blocks too. Let the applications refine `lean_apply_n` at `code`
(`applications`) and return objects (`resultsObjects`), `code` point to the emitted C function of
every function (`pointers`, in the context of the function section), the names be distinct
(`nodup`) and none a modeled extern (`notExtern`), and the links have `Header.ExternLink`
(`linked`). Then the function that the map gives for a member refines the body of its declaration
under the closed calls of the module (`ModuleEntryClosureCountedRefinesAt`): the run of the body
under the closed calls is a closed call of its name (`Source.closedCall_body`), which the knot of
the signatures (`ReadySignaturesAt.countedCallsAt`) runs. At `counted = true` the members also pass
the setter check at `calls = false` (`guarded`, `Runtime.declsGuarded false`).
-/
theorem moduleEntryAppliedRefinesAt {input : Input} {members : List Input}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {counted applies : Bool}
    {globals : GlobalInfo}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {code : Name → Value}
    (callees :
      ∀ member ∈ members,
        ∃ callee : GeneratedCallee program runtime,
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            BodyReadyWith input.programCertificate program runtime projectionIds
              (members.map Input.declaration)
              ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
              (moduleLinkedFunctions members links) callee counted [] [] false false applies
              callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    (applications : CountedApplicationsRefine runtime projectionIds code applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        applyClosure closureValue values state finalState result → result.IsObject)
    (pointers :
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source :
          CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
            (input.resolved.context input.runtime) LP64ClightContext.context f info) block,
        (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    (guarded :
      counted = true →
        CertiLean.Runtime.declsGuarded false (members.map Input.declaration) = true :=
      by exact fun allowed => absurd allowed Bool.false_ne_true)
    {member : Input} (memberMem : member ∈ members) {function : Clight.Function}
    (functionLookup :
      moduleLinkedFunctions members links member.declaration.name = some function)
    {body : Code .impure} (value : member.declaration.value = .code body) :
    ModuleEntryClosureCountedRefinesAt program runtime projectionIds globals
      (members.map Input.declaration) function member.declaration body code applyClosure := by
  have undeclared :
      ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames := by
    intro d declarationMem
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
    exact notExtern other otherMem
  obtain ⟨signatures, ready⟩ :=
    moduleSignaturesReady (others := []) (applies := applies) checkedProgramInput links linked
      (by simpa only [List.append_nil] using callees) (fun _ member => nomatch member)
      (by simpa only [List.append_nil] using notExtern)
      (by simpa only [List.append_nil] using nodup) guarded
  rw [List.append_nil] at ready
  have calls :
      CountedCallsAt
        (fun allocation sourceState memory =>
          EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
        program runtime projectionIds _ signatures :=
    ready.countedCallsAt (code := code)
      (DeclaredNonvoid.of_outside (primsCall_outside undeclared))
      (callsRefineAt_closureLinks checkedProgramInput links linked notExtern undeclared code)
      (fun {_ _} signature_eq {f info} source block found =>
        pointers
          { source with
            requireFunctionEmission := by
              have same := ready.baseContext_eq signature_eq
              have emission := source.requireFunctionEmission
              rw [JoinedCallee.context_eq, same] at emission
              exact emission }
          block found)
      fun _ => ApplicationsKeep.closureHeap applications resultsObjects
  intro arguments state entryState result bodyState typed bound execution
  have declared := List.mem_map_of_mem (f := Input.declaration) memberMem
  obtain ⟨signature, signature_eq⟩ : ∃ signature,
      signatures member.declaration.name = some signature := by
    refine Option.ne_none_iff_exists'.mp fun none_eq => ?_
    have unmapped := ready.unmapped _ declared body value none_eq
    rw [functionLookup] at unmapped
    cases unmapped
  have declaration_eq := ready.declaration_eq _ _ signature_eq _ declared rfl
  have function_eq := ready.functionLookup signature_eq
  rw [functionLookup] at function_eq
  obtain rfl := Option.some.inj function_eq
  rw [declaration_eq] at typed ⊢
  exact
    CountedClightCallRunAbove.clightCallRunAt
      (calls signature_eq typed
        (Source.closedCall_body
          (rt := Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
          declared value ((Source.bindParams_withCall
            (Source.closedCall
              (rt := Runtime.model
                ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
              (members.map Input.declaration) (Source.Model.prims.withApplyClosure applyClosure).call
              Source.Model.enter Source.Model.leave) _ _ _).symm.trans bound) execution)).2

/--
**A module whose bodies apply matched closures between their other nodes refines back to the callers
that hold the counts and the closure blocks (compiler IR → C refinement).** `moduleEntryAppliedRefinesAt` at
`counted = true` and `applies = true` in the runtime `ClosureApplicationRuntimeLayer.extend program
base`, for the saturating applications `MatchedApplyClosure call` of a call relation `call`: when
the calls of `call` are counted runs of the functions that `code` points to (`callees`), keep the
locals of the caller (`reads`) and return objects (`results`), and `code` points to the emitted C
function of every function (`pointers`), the function of every member refines its body.
-/
theorem moduleEntryMatchedRefinesAt {input : Input} {members : List Input}
    {program : CheckedProgram} {base : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {globals : GlobalInfo}
    {call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (memberCallees :
      ∀ member ∈ members,
        ∃ callee :
            GeneratedCallee program (ClosureApplicationRuntimeLayer.extend program base),
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            BodyReadyWith input.programCertificate program
              (ClosureApplicationRuntimeLayer.extend program base) projectionIds
              (members.map Input.declaration)
              ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
                globals)
              (moduleLinkedFunctions members links) callee true [] [] false false true
              callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    (guarded :
      CertiLean.Runtime.declsGuarded false (members.map Input.declaration) = true)
    {member : Input} (memberMem : member ∈ members) {function : Clight.Function}
    (functionLookup :
      moduleLinkedFunctions members links member.declaration.name = some function)
    {body : Code .impure} (value : member.declaration.value = .code body)
    (code : Name → Value) (callees : CalleesRun program base projectionIds code call)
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
            (input.resolved.context input.runtime) LP64ClightContext.context f info) block,
        (clightModel program (ClosureApplicationRuntimeLayer.extend program base)).findSymbol
            source.identifier = some block →
          code f = .pointer block Offset.zero) :
    ModuleEntryClosureCountedRefinesAt program
      (ClosureApplicationRuntimeLayer.extend program base) projectionIds globals
      (members.map Input.declaration) function member.declaration body code
      (MatchedApplyClosure call) :=
  moduleEntryAppliedRefinesAt checkedProgramInput links linked memberCallees notExtern nodup
    (countedApplicationsRefine callees reads) (MatchedApplyClosure.isObject results) pointers
    (fun _ => guarded) memberMem functionLookup value

/-- The calls of `call` to the functions `built` that a module partially applies itself are runs of
the functions that `code` points to (`CalleesRunWith`). A claim that has it as a premise does not
derive the runs of the closures that its module builds from the certificates of the members. -/
def BuiltClosuresRun (program : CheckedProgram) (base : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Name → Value)
    (call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop))
    (built : List Name) : Prop :=
  CalleesRunWith program base projectionIds code
    (fun name arguments state finalState result =>
      name ∈ built ∧ call name arguments state finalState result) extra

/-- The calls of `call` to every other function than `built`, those of the closures that come from
the arguments, are runs of the functions that `code` points to (`CalleesRunWith`). -/
def ArgumentClosuresRun (program : CheckedProgram) (base : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Name → Value)
    (call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop))
    (built : List Name) : Prop :=
  CalleesRunWith program base projectionIds code
    (fun name arguments state finalState result =>
      name ∉ built ∧ call name arguments state finalState result) extra

/-- `CalleesRunWith` from its parts at the functions `built` and at the others. -/
theorem calleesRun_of_built (program : CheckedProgram) (base : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Name → Value)
    (call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop))
    (built : List Name)
    (builtRuns : BuiltClosuresRun program base projectionIds code call extra built)
    (argumentRuns : ArgumentClosuresRun program base projectionIds code call extra built) :
    CalleesRunWith program base projectionIds code call extra :=
  fun name arguments state finalState result run =>
    (Classical.em (name ∈ built)).elim
      (fun mem => builtRuns name arguments state finalState result ⟨mem, run⟩)
      (fun mem => argumentRuns name arguments state finalState result ⟨mem, run⟩)

section Entry

variable {input : Input} (ready : input.CalleeEntryReady) (body : input.CalleeBody)
  {program : CheckedProgram} [same : Input.SameInput program input.program]
  {base : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
  (links : List (Name × Clight.Function))
  (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {members others : List Input}
  {globals : GlobalInfo} {paps : List Name}
  {call :
    Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
  {code : Name → Value}
  (callees : CalleesRun program base projectionIds code call)
  (reads :
    ∀ name arguments state finalState result,
      call name arguments state finalState result →
        ∀ fvarId, finalState.read fvarId = state.read fvarId)
  (results :
    ∀ {name : Name} {arguments : List CertiLean.Runtime.Value}
      {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
      call name arguments state finalState result → result.IsObject)
include ready body same links linked callees reads results

/--
**A body that applies closures and calls the members of a module and callees whose bodies apply
closures refines back to the closure blocks, at the entry facts of the callee route (claim level
1).** `Input.CalleeEntryReady.entryClosureCalleesRefines` with the claim
`ModuleEntryClosureCountedRefinesAt`, which returns the counts at headroom 0 and the closure
blocks of the final source heap: for an input with the entry facts `ready` and the body facts
`body`, at every checked program with its input (`SameInput`), base runtime `base` and projection
identifiers, with the links `links` (`linked`), members `members` certified by
`CalleeBodyReadyAt … true` (`memberCallees`) and inputs `others` whose generated callees have
bodies certified by `ClosureBodyReady … paps` at the map `moduleFunctions others`
(`closureCallees`) and which no link names (`unlinked`), in the module
`(members ++ others).map Input.declaration` (`notExtern`, `nodup`), the matched saturating
applications of a call relation `call` whose calls are counted runs of the functions that `code`
points to (`callees`) that keep the locals of the caller (`reads`) and return objects (`results`),
and a body certified by `ClosureBodyReady … paps` (`bodyReady`), when `code` maps every function
to the block of its emitted C function (`pointers`, for every `f`, not only those of `paps`). It
is `moduleEntryClosureCountedRefinesAt_closures` at `closures := moduleFunctions others`, which
maps only names of `others` (`moduleFunctions_declared`). The members also pass the setter check at
`calls = false` (`guarded`, `Runtime.declsGuarded false`).
-/
theorem Input.CalleeEntryReady.entryClosureCalleesRefinesAt
    (memberCallees :
      ∀ member ∈ members,
        ∃ callee :
            GeneratedCallee program (ClosureApplicationRuntimeLayer.extend program base),
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            CalleeBodyReadyAt input.programCertificate program
              (ClosureApplicationRuntimeLayer.extend program base) projectionIds
              ((members ++ others).map Input.declaration)
              ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
                globals)
              (moduleLinkedFunctions members links) callee true [] callee.code)
    (closureCallees :
      ∀ other ∈ others,
        ∃ callee :
            GeneratedCallee program (ClosureApplicationRuntimeLayer.extend program base),
          callee.declaration = other.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleFunctions others other.declaration.name = some callee.lowered.function ∧
            ClosureBodyReady input.programCertificate program
              (ClosureApplicationRuntimeLayer.extend program base) projectionIds
              ((members ++ others).map Input.declaration)
              ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
                globals)
              (moduleLinkedFunctions members links) callee paps (moduleFunctions others)
              callee.code)
    (unlinked : ∀ other ∈ others, links.lookup other.declaration.name = none)
    (notExtern : ∀ member ∈ members ++ others, member.declaration.name ∉ Source.primNames)
    (nodup : ((members ++ others).map fun member => member.declaration.name).Nodup)
    (pointers :
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source :
          CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
            (ready.callee body program
              (ClosureApplicationRuntimeLayer.extend program base)).directContext
            LP64ClightContext.context f info)
        block,
        (clightModel program (ClosureApplicationRuntimeLayer.extend program base)).findSymbol
            source.identifier = some block →
          code f = .pointer block Offset.zero)
    (bodyReady :
      ClosureBodyReady input.programCertificate program
        (ClosureApplicationRuntimeLayer.extend program base) projectionIds
        ((members ++ others).map Input.declaration)
        ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
          globals)
        (moduleLinkedFunctions members links)
        (ready.callee body program (ClosureApplicationRuntimeLayer.extend program base))
        paps (moduleFunctions others) input.code)
    (guarded : CertiLean.Runtime.declsGuarded false (members.map Input.declaration) = true) :
    ModuleEntryClosureCountedRefinesAt program
      (ClosureApplicationRuntimeLayer.extend program base) projectionIds globals
      ((members ++ others).map Input.declaration) input.function input.declaration input.code
      code (MatchedApplyClosure call) :=
  moduleEntryClosureCountedRefinesAt_closures (counted := true) same.input_eq links linked
    memberCallees (fun other otherMem _ => closureCallees other otherMem) moduleFunctions_declared
    unlinked notExtern nodup (countedApplicationsRefine callees reads)
    (MatchedApplyClosure.isObject results) ⟨_, rfl, rfl, rfl, bodyReady, pointers⟩ ready.value
    fun _ => guarded

end Entry

end Closing

end CertiLean.EndToEnd
