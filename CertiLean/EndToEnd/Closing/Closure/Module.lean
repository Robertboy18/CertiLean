/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted
public import CertiLean.Simulation.Concrete.Closure.Signatures

/-!
# The module claim of a body that applies closures

`ModuleEntryCountedRefinesWith` states the counted claim of a member of a module in the model of
the top-half primitives, whose closure applications are those of `Source.Model.prims`; its runs
are `EntryCountedCallRun`s, from every caller with the counts. A body that applies a closure
parameter `let x := f y₁ … yₙ` runs in a model whose closure applications are a relation
`applyClosure`, and its run is a `ClosureCountedCallRun`, from callers whose memory also relates
the closure objects of the source heap to their blocks:

* `ModuleEntryClosureCountedRefinesWith program runtime projectionIds globals P function
  declaration body code headroom applyClosure`: in the model of the top-half primitives with the
  closure applications `applyClosure`, the partial applications at the arities `globals` and the
  calls of the module `P` closed, every terminating run of `body` is a `ClosureCountedCallRun` of
  `function` in `clightModel program runtime` at the code map `code`;
* `Closing.moduleEntryClosureCountedRefinesWith_linked`: for a module whose members have bodies
  certified by `CalleeBodyReadyAt` over these primitives, a generated callee outside the module
  whose body is certified by `ClosureBodyReady` has `ModuleEntryClosureCountedRefinesWith` at
  headroom 0, when every application of `applyClosure` refines the external call of
  `lean_apply_n` at `code` (`CountedApplicationsRefine … 0`) with an object result;
* `Closing.moduleEntryClosureCountedRefinesWith_closures`: the same in a module that also has
  declarations `others` of other routes, among them generated callees whose bodies are certified
  by `ClosureBodyReady` at a map `closures` of their lowered functions, which the body and they
  may call; `moduleEntryClosureCountedRefinesWith_linked` is its case of no other declaration;
* `Closing.entryClosureCountedRefines` and its line-route form
  `Closing.Input.LineCalleeReady.entryClosureCountedRefines`: the same at the runtime
  `ClosureApplicationRuntimeLayer.extend program base` and the matched saturating applications of
  a call relation whose calls are counted runs of the functions the code map points to
  (`CalleesRun`), for every module of members (at `members = []`, a body that calls no other
  definition);
* `Closing.Input.CalleeEntryReady.entryClosurePapRefines`: the form for a body with the entry
  facts of the callee route and the facts of a generated callee that partially applies the
  functions of a list `paps`, at every code map that points each of them to its emitted C
  function, at every program with the input of the certified one (`SameInput`), base runtime and
  projection identifiers (those of `dispatcher` or of the inline-closure header);
* `Closing.Input.CalleeEntryReady.entryClosureCalleesRefines`: that form for a body that may also
  call the callees of inputs `others` whose bodies are certified by `ClosureBodyReady` at the map
  `moduleFunctions others` (`ClosureBodyReadyOn.call`), by
  `Closing.moduleEntryClosureCountedRefinesWith_closures`.

The calls of the members are closed as for `Closing.moduleEntryCountedRefinesWith_linked`: the
members give ready signatures (`Closing.moduleSignaturesReady`, by
`ReadySignaturesAt.exists_of_mapped`), whose calls of the linked names are header-row or
conversion runs (`Header.countedCallsRefine_externLinks`). With the callees whose bodies apply
closures they give `ClosureSignaturesAt` (`ClosureSignaturesAt.exists_of_callees`), so the closed
calls are counted runs at headroom 0 and runs of those callees (`ClosureSignaturesAt.callsRefine`);
the run of the body is `ClosureBodyReady.closureCountedCallRunTo` under them. The forms other than
`Closing.moduleEntryClosureCountedRefinesWith_closures` certify the bodies at the map that maps no
name to such a callee (`closures := fun _ => none`). All results hold for every program, runtime,
module and closure applications. Compiler IR → C refinement.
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
`ModuleEntryClosureCountedRefinesWith program runtime projectionIds globals P function declaration
body code headroom applyClosure`: in the model of the top-half primitives with the closure
applications `applyClosure`, the partial applications at the arities `globals` and the calls of
the module `P` closed (`(Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P`),
every terminating run of `body`, entered with arguments of the parameter types of `declaration`
bound in the frame `Source.Model.enter state`, to `result` in `bodyState`, is a
`ClosureCountedCallRun` of `function` in `clightModel program runtime`, at the projection
identifiers `projectionIds`, the code map `code` and `headroom`, from the arguments that the C
function takes, the entries of `arguments` at the parameters of `declaration` that are not void
(`nonvoidEntries`), from `state` to `Source.Model.leave state bodyState` with `result`, which has
the generated type of the result type of `declaration`. Compiler IR → C refinement.
-/
def ModuleEntryClosureCountedRefinesWith (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (body : Code .impure) (code : Name → Value) (headroom : Nat)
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
    ClosureCountedCallRun program runtime projectionIds function
      (GeneratedValueType · declaration.type) code headroom
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/-- The LP64 header declares the closure application `lean_apply_n` at every fixed arity `n` of
the table (`1 ≤ n ≤ closureMaxArgs`). -/
theorem lp64ApplicationHeader (arity : ClosureApplicationHeaderClight.FixedArity) :
    Nonempty
      (ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate LP64ClightContext.context
        Config.lp64Facts.header arity) :=
  Clight1.RuntimeHeader.closureApplicationCertificate_of_build _ _ _ arity
    Config.lp64Facts.header_eq

namespace Closing

/--
**The members of a counted module next to declarations of other routes give ready signatures.**
Let `members` and `others` be inputs of C definitions over the program certificate of `input`,
with distinct declaration names (`nodup`), none named by a modeled extern (`notExtern`), `links`
a list of extern names with Clight functions with `Header.ExternLink` of each (`linked`) that maps
no name of `others` (`unlinked`), and let every member have a generated callee of its declaration,
emitted in the context of the function section of `input`, whose lowered function
`moduleLinkedFunctions members links` maps the member's name to and whose body is
`BodyReadyWith … counted [] [] false false applies` (with or without closure applications) for the
module `(members ++ others).map Input.declaration`, the primitives
`(Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals` and that
function map (`callees`). Then the signatures of the members are ready
(`ReadySignaturesAt.exists_of_mapped`: the function map maps no name of `others`), with the calls
of the linked names header-row or conversion runs (`Header.countedCallsRefine_externLinks`), when
at `counted = true` the members' bodies pass the setter check `setsGuarded false` (`guarded`; their
steps other than calls and closure applications keep counted objects counted,
`Source.Model.closurePrims_keepsCountedSteps`). No claim level: the interface holds.
-/
theorem moduleSignaturesReady {input : Input} {members others : List Input} {applies : Bool}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {counted : Bool}
    {globals : GlobalInfo}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (callees :
      ∀ member ∈ members,
        ∃ callee : GeneratedCallee program runtime,
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            BodyReadyWith input.programCertificate program runtime projectionIds
              ((members ++ others).map Input.declaration)
              ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
              (moduleLinkedFunctions members links) callee counted [] [] false false
              applies callee.code)
    (unlinked : ∀ other ∈ others, links.lookup other.declaration.name = none)
    (notExtern : ∀ member ∈ members ++ others, member.declaration.name ∉ Source.primNames)
    (nodup : ((members ++ others).map fun member => member.declaration.name).Nodup)
    (guarded :
      counted = true →
        CertiLean.Runtime.declsGuarded false (members.map Input.declaration) = true :=
      by exact fun allowed => absurd allowed Bool.false_ne_true) :
    ∃ signatures,
      ReadySignaturesAt input.programCertificate program runtime projectionIds
        ((members ++ others).map Input.declaration)
        ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
        (moduleLinkedFunctions members links) counted signatures applies := by
  have undeclared :
      ∀ d ∈ (members ++ others).map Input.declaration, d.name ∉ Source.primNames := by
    intro d declarationMem
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
    exact notExtern other otherMem
  have distinct := nodup
  rw [List.map_append, List.nodup_append] at distinct
  obtain ⟨header⟩ := input.headerCertificates.2
  rw [moduleLinkedFunctions_eq_or] at callees ⊢
  exact
    ReadySignaturesAt.exists_of_mapped (certified := input.programCertificate)
      (primitives := (Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
      (functions := fun name => (moduleFunctions members name).or (links.lookup name))
      (counted := counted) checkedProgramInput
      (fun d declarationMem mapped => by
        obtain ⟨member, memberMem, rfl⟩ := List.mem_map.mp declarationMem
        rcases List.mem_append.mp memberMem with memberMem | otherMem
        · exact callees member memberMem
        · refine absurd ?_ mapped
          rw [moduleFunctions_eq_none fun first firstMem same =>
            distinct.2.2 _ (List.mem_map_of_mem firstMem) _ (List.mem_map_of_mem otherMem) same,
            unlinked member otherMem]
          rfl)
      (by rw [List.map_map]; exact nodup)
      (fun _ _ _ _ _ primitive d declarationMem named => by
        obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
        exact notExtern other otherMem (named ▸ Source.Model.Prim.mem_primNames primitive))
      (fun _ _ =>
        Header.countedCallsRefine_externLinks input.programCertificate program
          checkedProgramInput header runtime projectionIds linked undeclared
          (fun _ _ _ _ _ call => call) fun _ _ _ _ _ primitive =>
            moduleFunctions_eq_none_of_mem_primNames
              (fun member memberMem => notExtern member (List.mem_append_left _ memberMem))
              (Source.Model.Prim.mem_primNames primitive))
      (fun allowed =>
        ⟨false, Source.Model.closurePrims_keepsCountedSteps applyClosure globals,
          fun d declarationMem mapped => by
            obtain ⟨member, memberMem, rfl⟩ := List.mem_map.mp declarationMem
            rcases List.mem_append.mp memberMem with memberMem | otherMem
            · exact CertiLean.Runtime.setsGuarded_of_declsGuarded (guarded allowed) _
                (List.mem_map_of_mem memberMem)
            · refine absurd ?_ mapped
              rw [moduleFunctions_eq_none fun first firstMem same =>
                distinct.2.2 _ (List.mem_map_of_mem firstMem) _ (List.mem_map_of_mem otherMem)
                  same,
                unlinked member otherMem]
              rfl⟩)

/--
**The closed calls of a counted module with closure applications are counted runs (claim level
1).** For members of a module as in `moduleEntryClosureCountedRefinesWith_linked` (`callees`,
`notExtern`, `nodup`, links `linked`), the calls closed over the module
(`Source.closedCall … (members.map Input.declaration)`) in the model of
`(Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals` are counted runs at
headroom 0 of the functions that `moduleLinkedFunctions members links` maps their names to, from
all the arguments and from the arguments that the C functions take (`CountedCallsRefineEntries`):
the members give ready signatures (`moduleSignaturesReady` with no other declaration), whose calls
of the linked names are header-row or conversion runs (`Header.countedCallsRefine_externLinks`). At
`counted = true` the members also pass the setter check at `calls = false` (`guarded`,
`Runtime.declsGuarded false`).
-/
theorem moduleClosedCallsRefine_linked {input : Input} {members : List Input}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {counted : Bool}
    {globals : GlobalInfo}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (callees :
      ∀ member ∈ members,
        ∃ callee : GeneratedCallee program runtime,
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            CalleeBodyReadyAt input.programCertificate program runtime projectionIds
              (members.map Input.declaration)
              ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
              (moduleLinkedFunctions members links) callee counted [] callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    (guarded :
      counted = true →
        CertiLean.Runtime.declsGuarded false (members.map Input.declaration) = true :=
      by exact fun allowed => absurd allowed Bool.false_ne_true) :
    CountedCallsRefine program runtime projectionIds (members.map Input.declaration)
      (moduleLinkedFunctions members links) 0
      (Source.closedCall
        (rt := CertiLean.Runtime.model
          ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
        (members.map Input.declaration)
        ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call
        Source.Model.enter Source.Model.leave) ∧
    CountedCallsRefineEntries program runtime projectionIds (members.map Input.declaration)
      (moduleLinkedFunctions members links) 0
      (Source.closedCall
        (rt := CertiLean.Runtime.model
          ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
        (members.map Input.declaration)
        ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call
        Source.Model.enter Source.Model.leave) := by
  obtain ⟨_, readies⟩ :=
    moduleSignaturesReady (others := []) checkedProgramInput links linked
      (by simpa only [List.append_nil] using callees) (fun _ member => by cases member)
      (by simpa only [List.append_nil] using notExtern)
      (by simpa only [List.append_nil] using nodup) guarded
  simp only [List.append_nil] at readies
  have nonvoid :=
    DeclaredNonvoid.of_outside (calls :=
      ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call)
      (primsCall_outside fun d declarationMem => by
        obtain ⟨member, memberMem, rfl⟩ := List.mem_map.mp declarationMem
        exact notExtern member memberMem)
  exact ⟨readies.countedCallsRefine nonvoid (show 1 + 0 < 2 ^ 31 by decide) fun _ => rfl,
    readies.countedCallsRefineEntries nonvoid (show 1 + 0 < 2 ^ 31 by decide) fun _ => rfl⟩

/--
**A body that applies closures refines under the closed calls of a module whose callees apply
closures, from callers with the counts and the closure blocks (compiler IR → C refinement).**

Let `members` and `others` be inputs of C definitions over the program certificate of `input`,
with distinct declaration names (`nodup`), none named by a modeled extern (`notExtern`), `links` a
list of extern names with Clight functions with `Header.ExternLink` of each (`linked`) that maps no
name of `others` (`unlinked`), and let every member have a generated callee as in
`moduleSignaturesReady` (`callees`, over the module `(members ++ others).map Input.declaration`).
Let `closures` map only names of `others` (`declared`), and let every input of `others` whose
name `closures` maps have a generated callee of its declaration, emitted in the same context,
whose lowered function `closures` maps the name to and whose body is certified by
`ClosureBodyReady … paps closures` over the same module, primitives and function map, where `code`
points to the block of the emitted function of every partially applied `f` in `paps`
(`closureCallees`): the callees whose bodies apply closures, which may call each other and
themselves. Let every application of `applyClosure` refine the external call of `lean_apply_n` at
`code` and headroom 0 (`applications`) with an object result (`resultsObjects`), and let a
generated callee of `declaration`, emitted in the same context and lowered to `function`, have a
body certified the same way (`entry`), the body `body` of `declaration` (`value`). Then `function`
refines `body` under the closed calls of the module (`ModuleEntryClosureCountedRefinesWith …
globals ((members ++ others).map Input.declaration) … code 0`), from every caller memory with
`CountsReady 0` and the closure blocks of the source heap: the closed calls are counted runs of
the members and runs of the closure callees (`ClosureSignaturesAt.callsRefine` at the callees of
`ClosureSignaturesAt.exists_of_callees`), and the body under them is
`ClosureBodyReady.closureCountedCallRunTo` (`ClosureCountedCallRun.of_aboveTo`). At `counted = true`
the members also pass the setter check at `calls = false` (`guarded`, `Runtime.declsGuarded false`).
-/
theorem moduleEntryClosureCountedRefinesWith_closures {input : Input}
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
              (moduleLinkedFunctions members links) callee paps closures callee.code ∧
            ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
              (source :
                CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
                  callee.directContext LP64ClightContext.context f info) block,
              (clightModel program runtime).findSymbol source.identifier = some block →
                code f = .pointer block Offset.zero)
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
              ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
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
    ModuleEntryClosureCountedRefinesWith program runtime projectionIds globals
      ((members ++ others).map Input.declaration) function declaration body code 0
      applyClosure := by
  have names :
      (((members ++ others).map Input.declaration).map (·.name)).Nodup := by
    rw [List.map_map]
    exact nodup
  obtain ⟨_, signaturesReady⟩ :=
    moduleSignaturesReady checkedProgramInput links linked callees unlinked notExtern nodup guarded
  have outside :
      ∀ name arguments state finalState result,
        ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call name
          arguments state finalState result →
          ∀ d ∈ (members ++ others).map Input.declaration, d.name ≠ name :=
    primsCall_outside fun d declarationMem => by
      obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
      exact notExtern other otherMem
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
        exact closureCallees other otherMem mapped)
      (fun mapped => by
        obtain ⟨other, otherMem, named⟩ := declared mapped
        exact ⟨_, List.mem_map_of_mem (List.mem_append_right _ otherMem), named⟩)
      names outside applications resultsObjects
  have refined := readies.callsRefine (DeclaredNonvoid.of_outside outside)
  intro arguments state entryState result bodyState typed bound execution
  obtain ⟨callee, declaration_eq, baseContext_eq, function_eq, ready, pointers⟩ := entry
  have code_eq : callee.code = body := by
    have calleeValue := callee.value
    rw [declaration_eq, value] at calleeValue
    exact (DeclValue.code.inj calleeValue).symm
  subst declaration_eq function_eq code_eq
  exact .of_aboveTo (ClosureBodyReady.closureCountedCallRunTo (fun _ _ _ => True)
    checkedProgramInput (fun _ _ _ _ _ call => call) refined.1 refined.2.1 refined.2.2 applications
    resultsObjects callee baseContext_eq pointers ready typed bound execution)

/--
**A body that applies closures refines under the closed calls of a counted module, from callers
with the counts and the closure blocks (compiler IR → C refinement).**

Let `members` be inputs of C definitions over the program certificate of `input`, with distinct
declaration names (`nodup`), none named by a modeled extern (`notExtern`), `links` a list of extern
names with Clight functions with `Header.ExternLink` of each, and let every member have a generated
callee of its declaration, emitted in the context of the function section of `input`, whose lowered
function `moduleLinkedFunctions members links` maps the member's name to and whose body is
`CalleeBodyReadyAt … counted` for the module `members.map Input.declaration`, the primitives
`(Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals` and that function map
(`callees`). Let every application of `applyClosure` refine the external call of `lean_apply_n` at
the code map `code` and headroom 0 (`applications`) with an object result (`resultsObjects`), and
let a generated callee of `declaration`, emitted in the same context and lowered to `function`,
have a body certified by `ClosureBodyReady … paps` over the same module, primitives and
function map, where `code` points to the block of the emitted function of every partially
applied `f` in `paps` (`entry`), the body `body` of `declaration` (`value`).
Then `function` refines `body` under the
closed calls of the module with the closure applications `applyClosure` and the closures allocated
at the arities of `globals` (`ModuleEntryClosureCountedRefinesWith … globals … code 0`), from every
caller memory with `CountsReady 0` and the closure blocks of the source heap. The closed calls are
counted runs at headroom 0 as in `moduleEntryCountedRefinesWith_linked`, and the body under them is
`ClosureBodyReady.closureCountedCallRunTo`: `moduleEntryClosureCountedRefinesWith_closures` with no
other declaration (`others := []`, `closures := fun _ => none`). At `counted = true` the members
also pass the setter check at `calls = false` (`guarded`, `Runtime.declsGuarded false`).
-/
theorem moduleEntryClosureCountedRefinesWith_linked {input : Input} {members : List Input}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {counted : Bool}
    {globals : GlobalInfo}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (callees :
      ∀ member ∈ members,
        ∃ callee : GeneratedCallee program runtime,
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            CalleeBodyReadyAt input.programCertificate program runtime projectionIds
              (members.map Input.declaration)
              ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
              (moduleLinkedFunctions members links) callee counted [] callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    {code : Name → Value}
    (applications : CountedApplicationsRefine runtime projectionIds code applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        applyClosure closureValue values state finalState result → result.IsObject)
    {function : Clight.Function} {declaration : Decl .impure} {body : Code .impure}
    {paps : List Name}
    (entry :
      ∃ callee : GeneratedCallee program runtime,
        callee.declaration = declaration ∧
          callee.baseContext = input.resolved.context input.runtime ∧
          callee.lowered.function = function ∧
          ClosureBodyReady input.programCertificate program runtime projectionIds
            (members.map Input.declaration)
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
            (moduleLinkedFunctions members links) callee paps (fun _ => none) callee.code ∧
              ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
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
    ModuleEntryClosureCountedRefinesWith program runtime projectionIds globals
      (members.map Input.declaration) function declaration body code 0 applyClosure := by
  simpa only [List.append_nil] using
    moduleEntryClosureCountedRefinesWith_closures (others := []) (closures := fun _ => none)
      checkedProgramInput links linked (by simpa only [List.append_nil] using callees)
      (fun _ member => by cases member) (fun mapped => nomatch mapped)
      (fun _ member => by cases member) (by simpa only [List.append_nil] using notExtern)
      (by simpa only [List.append_nil] using nodup) applications resultsObjects
      (by simpa only [List.append_nil] using entry) value guarded

/--
**A body that applies a closure parameter and calls the members of a module refines from callers
with the counts and the closure blocks, at the closure applications whose code runs as counted
callees (compiler IR → C refinement).**

`moduleEntryClosureCountedRefinesWith_linked` at the runtime
`ClosureApplicationRuntimeLayer.extend program base`, whose `lean_apply_n` runs the code of the
closure in `clightModel program base` (the route of `certilean` takes the base
`dispatcher program` at `dispatcherIds`), and the matched saturating applications of a call
relation `call` (`MatchedApplyClosure call`): let every call of `call` be the counted run at
headroom 0 of the function that `code` points to (`callees`, `CalleesRun`), keep the locals of the
caller (`reads`) and return an object (`results`); let `members` be inputs of C definitions over
the program certificate of `input`, with distinct declaration names (`nodup`), none named by a
modeled extern (`notExtern`), each with a generated callee of its declaration in this runtime,
emitted in the context of the function section of `input`, whose lowered function
`moduleLinkedFunctions members links` maps the member's name to and whose body is
`CalleeBodyReadyAt … true` for the module `members.map Input.declaration` over the primitives with
these applications and the partial applications at the arities `globals` (`memberCallees`); and
let a generated callee of `declaration`, emitted in the same context and lowered to `function`,
have a body certified by `ClosureBodyReady … paps` over the same module, primitives and
function map, where `code` points to the block of the emitted function of every partially
applied `f` in `paps` (`entry`), the body `body` of `declaration` (`value`).
Then `function` refines `body` under the
closed calls of the members from every caller memory with `CountsReady 0` and the closure blocks of
the source heap (`ModuleEntryClosureCountedRefinesWith … globals (members.map Input.declaration) …
code 0 (MatchedApplyClosure call)`). The applications refine the external call of `lean_apply_n` by
`countedApplicationsRefine` and return objects by `MatchedApplyClosure.isObject`. At `members = []`
the body calls no member and the premises `memberCallees`, `notExtern` and `nodup` hold by `simp`.
The members also pass the setter check at `calls = false` (`guarded`, `Runtime.declsGuarded false`).
-/
theorem entryClosureCountedRefines {input : Input} {members : List Input}
    {program : CheckedProgram} {base : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {globals : GlobalInfo}
    {call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {code : Name → Value} (callees : CalleesRun program base projectionIds code call)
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
            GeneratedCallee program (ClosureApplicationRuntimeLayer.extend program base),
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            CalleeBodyReadyAt input.programCertificate program
              (ClosureApplicationRuntimeLayer.extend program base) projectionIds
              (members.map Input.declaration)
              ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
                globals)
              (moduleLinkedFunctions members links) callee true [] callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    {function : Clight.Function} {declaration : Decl .impure} {body : Code .impure}
    {paps : List Name}
    (entry :
      ∃ callee : GeneratedCallee program (ClosureApplicationRuntimeLayer.extend program base),
        callee.declaration = declaration ∧
          callee.baseContext = input.resolved.context input.runtime ∧
          callee.lowered.function = function ∧
          ClosureBodyReady input.programCertificate program
            (ClosureApplicationRuntimeLayer.extend program base) projectionIds
            (members.map Input.declaration)
            ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
              globals)
            (moduleLinkedFunctions members links) callee paps (fun _ => none) callee.code ∧
              ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
                (source :
                  CertiLean.EmitC.Simulation.PartialApplicationSourceFunction callee.directContext
                    LP64ClightContext.context f info) block,
                (clightModel program
                    (ClosureApplicationRuntimeLayer.extend program base)).findSymbol
                    source.identifier = some block →
                  code f = .pointer block Offset.zero)
    (value : declaration.value = .code body)
    (guarded : CertiLean.Runtime.declsGuarded false (members.map Input.declaration) = true) :
    ModuleEntryClosureCountedRefinesWith program
      (ClosureApplicationRuntimeLayer.extend program base) projectionIds globals
      (members.map Input.declaration) function declaration body code 0
      (MatchedApplyClosure call) :=
  moduleEntryClosureCountedRefinesWith_linked (counted := true) checkedProgramInput links linked
    memberCallees notExtern nodup (countedApplicationsRefine callees reads)
    (MatchedApplyClosure.isObject results) entry value fun _ => guarded

/--
`Closing.entryClosureCountedRefines` for an input with the entry facts of the callee route
(`Input.CalleeEntryReady`) and the facts `body` of its body (`Input.CalleeBody`), at every checked
program `program` with the input of `input.program` (`SameInput`), base runtime `base` and
projection identifiers `projectionIds`, with the links `links` of `lean.h` names to Clight
functions with `Header.ExternLink` of each (`linked`), for a list `paps` of partially applied
functions: a body certified by `ClosureBodyReady … paps` over the generated callee
`ready.callee body` and the function map `moduleLinkedFunctions members links` refines its
function at every code map `code` that maps each function of `paps` to the block of its emitted C
function (`pointers`). The line route takes `input.program` (`SameInput.refl`),
`dispatcher input.program` and `dispatcherIds`; the inline-closure header takes
`input.headerProgram inline` (`Input.sameInput_headerProgram`), `input.headerRuntime inline` and
the generated-main projection identifiers. At `links = []` the premise `linked` holds by `simp`
and the body calls no `lean.h` function. The bodies of the line route
(`Input.LineCalleeReady.entryClosureCountedRefines`, at `paps = []`) and of the line route after
partial applications (`Input.PapLineCalleeReady.calleeBody`) give `body`. The members also pass the
setter check at `calls = false` (`guarded`, `Runtime.declsGuarded false`).
-/
theorem Input.CalleeEntryReady.entryClosurePapRefines {input : Input}
    (ready : input.CalleeEntryReady) (body : input.CalleeBody) {program : CheckedProgram}
    [same : SameInput program input.program] {base : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {members : List Input}
    {globals : GlobalInfo}
    {paps : List Name}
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
              (members.map Input.declaration)
              ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
                globals)
              (moduleLinkedFunctions members links) callee true [] callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    (pointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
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
        (members.map Input.declaration)
        ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
          globals)
        (moduleLinkedFunctions members links)
        (ready.callee body program (ClosureApplicationRuntimeLayer.extend program base))
        paps (fun _ => none) input.code)
    (guarded : CertiLean.Runtime.declsGuarded false (members.map Input.declaration) = true) :
    ModuleEntryClosureCountedRefinesWith program
      (ClosureApplicationRuntimeLayer.extend program base) projectionIds globals
      (members.map Input.declaration) input.function input.declaration input.code code 0
      (MatchedApplyClosure call) :=
  Closing.entryClosureCountedRefines same.input_eq links linked callees reads results
    memberCallees notExtern nodup ⟨_, rfl, rfl, rfl, bodyReady, pointers⟩
    ready.value guarded

/-- `moduleFunctions members` maps only names of declarations of `members`. -/
theorem moduleFunctions_declared {members : List Input} {name : Name}
    {function : Clight.Function} (lookup : moduleFunctions members name = some function) :
    ∃ member ∈ members, member.declaration.name = name := by
  unfold moduleFunctions at lookup
  rw [EmitC.Utf8.Name.bytesBEq_eq] at lookup
  obtain ⟨member, found, -⟩ := Option.map_eq_some_iff.mp lookup
  have named : (member.declaration.name == name) = true :=
    List.find?_some (p := fun member : Input => member.declaration.name == name) found
  exact ⟨member, List.mem_of_find?_eq_some found, beq_iff_eq.mp named⟩

/--
**A body with the entry facts of the callee route that applies closures and calls the members of
a module and callees whose bodies apply closures refines from callers with the counts and the
closure blocks (compiler IR → C refinement).**

As `Input.CalleeEntryReady.entryClosurePapRefines`, in a module of the members `members` and of
inputs `others` whose generated callees have bodies certified by `ClosureBodyReady … paps` at the
map `moduleFunctions others` of their functions (`closureCallees`, with `code` pointing to the
emitted function of every partially applied `f` in `paps`), which no link names (`unlinked`):
the members' bodies are `CalleeBodyReadyAt … true` over the module
`(members ++ others).map Input.declaration` (`memberCallees`), the names of `members ++ others`
are distinct (`nodup`) and none a modeled extern (`notExtern`), and the body `input.code` is
certified by `ClosureBodyReady … paps (moduleFunctions others)` (`bodyReady`), so it may call the
functions of `others` (`ClosureBodyReadyOn.call`). Then `input.function` refines `input.code` under
the closed calls of the module (`ModuleEntryClosureCountedRefinesWith … globals
((members ++ others).map Input.declaration) … code 0 (MatchedApplyClosure call)`):
`moduleEntryClosureCountedRefinesWith_closures` at `closures := moduleFunctions others`, which
maps only names of `others` (`moduleFunctions_declared`). At `others = []` it is the claim of
`Input.CalleeEntryReady.entryClosurePapRefines`. The members also pass the setter check at `calls =
false` (`guarded`, `Runtime.declsGuarded false`).
-/
theorem Input.CalleeEntryReady.entryClosureCalleesRefines {input : Input}
    (ready : input.CalleeEntryReady) (body : input.CalleeBody) {program : CheckedProgram}
    [same : SameInput program input.program] {base : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {members others : List Input}
    {globals : GlobalInfo}
    {paps : List Name}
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
              callee.code ∧
            ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
              (source :
                CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
                  callee.directContext LP64ClightContext.context f info) block,
              (clightModel program (ClosureApplicationRuntimeLayer.extend program base)).findSymbol
                  source.identifier = some block →
                code f = .pointer block Offset.zero)
    (unlinked : ∀ other ∈ others, links.lookup other.declaration.name = none)
    (notExtern : ∀ member ∈ members ++ others, member.declaration.name ∉ Source.primNames)
    (nodup : ((members ++ others).map fun member => member.declaration.name).Nodup)
    (pointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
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
    ModuleEntryClosureCountedRefinesWith program
      (ClosureApplicationRuntimeLayer.extend program base) projectionIds globals
      ((members ++ others).map Input.declaration) input.function input.declaration input.code
      code 0 (MatchedApplyClosure call) :=
  moduleEntryClosureCountedRefinesWith_closures (counted := true) same.input_eq links linked
    memberCallees (fun other otherMem _ => closureCallees other otherMem) moduleFunctions_declared
    unlinked notExtern nodup (countedApplicationsRefine callees reads)
    (MatchedApplyClosure.isObject results) ⟨_, rfl, rfl, rfl, bodyReady, pointers⟩ ready.value
    fun _ => guarded

/--
**A body of the line route that applies a closure parameter and calls the members of a module
refines from callers with the counts and the closure blocks (compiler IR → C refinement).**

`entryClosureCountedRefines` for an input on the line route (`Input.LineCalleeReady`), at every
checked program `program` with the input of `input.program` (`SameInput`), base runtime `base`
and projection identifiers `projectionIds` (as for `Input.CalleeEntryReady.entryClosurePapRefines`:
`dispatcher input.program`, or the inline-closure header), with the links `links` of `lean.h`
names to Clight functions with `Header.ExternLink` of each (`linked`):
if the calls of `call` are counted runs of the functions that `code` points to (`callees`) that keep
the locals of the caller (`reads`) and return objects (`results`), the members `members` (distinct
names, `nodup`, none a modeled extern, `notExtern`) have generated callees in
`ClosureApplicationRuntimeLayer.extend program base` whose bodies are
`CalleeBodyReadyAt … true` over the module `members.map Input.declaration`, the function map
`moduleLinkedFunctions members links` and the primitives with the matched saturating applications of
`call` and the partial applications at the arities `globals` (`memberCallees`), and the body
`input.code` is certified by `ClosureBodyReady` over the generated callee `ready.callee` for the
same module, function map and primitives (`bodyReady`), then `input.function` refines
`input.code` under the closed calls of the members from every caller memory with `CountsReady 0`
and the closure blocks of the source heap (`ModuleEntryClosureCountedRefinesWith … globals
(members.map Input.declaration) … code 0 (MatchedApplyClosure call)`). It is
`Input.CalleeEntryReady.entryClosurePapRefines` at `paps = []`. The members also pass the setter
check at `calls = false` (`guarded`, `Runtime.declsGuarded false`).
-/
theorem Input.LineCalleeReady.entryClosureCountedRefines {input : Input}
    (ready : input.LineCalleeReady) {program : CheckedProgram}
    [SameInput program input.program] {base : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {members : List Input}
    {globals : GlobalInfo}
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
              (members.map Input.declaration)
              ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
                globals)
              (moduleLinkedFunctions members links) callee true [] callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    (bodyReady :
      ClosureBodyReady input.programCertificate program
        (ClosureApplicationRuntimeLayer.extend program base) projectionIds
        (members.map Input.declaration)
        ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
          globals)
        (moduleLinkedFunctions members links)
        (ready.callee program (ClosureApplicationRuntimeLayer.extend program base))
        [] (fun _ => none) input.code)
    (guarded : CertiLean.Runtime.declsGuarded false (members.map Input.declaration) = true) :
    ModuleEntryClosureCountedRefinesWith program
      (ClosureApplicationRuntimeLayer.extend program base) projectionIds globals
      (members.map Input.declaration) input.function input.declaration input.code code 0
      (MatchedApplyClosure call) :=
  ready.toCalleeEntryReady.entryClosurePapRefines ready.calleeBody links linked callees reads
    results memberCallees notExtern nodup
    (paps := []) (fun member => by cases member) bodyReady guarded

end Closing

end CertiLean.EndToEnd
