/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.ModuleAt
public import CertiLean.EndToEnd.Closing.Closure.OwnedCalls
public import CertiLean.Simulation.Concrete.Closure.OwnedCallCheckAt

/-!
# The module claim of a body with owned releases, back to the closure blocks

`ModuleEntryClosureOwnedRefines` (`EndToEnd/Closing/Closure/Owned.lean`) states the run of a body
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
* `Closing.moduleEntryClosureOwnedRefinesAt_closedWith`: the same for a body certified at every
  last index whose owned bodies return to the closure blocks (`ClosureOwnedBodiesReturn`);
* `Closing.Input.CalleeEntryReady.headerEntryClosureOwnedCallsRefinesAt`: the claim at the
  inline-closure header for a module of counted members, whose body is certified at the last index
  `PointedClosureRelation` of its context once the closed calls of the module are
  `ClosureOwnedCallsRefineAt` at `code` and that last index
  (`ClosureOwnedCallsRefineAt.of_closedCallWith`, `ClosureOwnedBodiesReturn.pointed`).

The results hold for every program, runtime, module, code map, predicates `keep`, `tagged` and
`shared`, room and closure applications. Compiler IR → C refinement.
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
type of `declaration`. Compiler IR → C refinement.
-/
def ModuleEntryClosureOwnedRefinesAt (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (body : Code .impure) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (room : Nat) (closures : Bool)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ModuleEntryClosureOwnedRuns globals P declaration body keep tagged shared room closures
    applyClosure
    (ClightCallRunAt
      (WithCounts 0 fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      program runtime projectionIds function (GeneratedValueType · declaration.type))

/--
`ModuleEntryClosureSpinesRefinesTo program runtime projectionIds globals P function declaration
body code keep tagged shared spines room closures applyClosure`: the claim
`ModuleEntryClosureOwnedRefinesAt … keep tagged shared room closures applyClosure` for the callers
whose arguments moreover are spine values at the positions that `spines` gives their parameters
(`ParametersSpines spines`) in `state`: every such run is a `ClightCallRunAt` of `function` from
and back to the counts at headroom 0 and the closure blocks of `code`. Compiler IR → C refinement.
-/
def ModuleEntryClosureSpinesRefinesTo (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (body : Code .impure) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (spines : List (FVarId × List Nat)) (room : Nat)
    (closures : Bool)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ModuleEntryClosureSpinesRuns globals P declaration body keep tagged shared spines room closures
    applyClosure
    (ClightCallRunAt
      (WithCounts 0 fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      program runtime projectionIds function (GeneratedValueType · declaration.type))

section Owned

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo}
  {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
  {body : Code .impure} {code : Name → Value} {keep tagged shared : Param .impure → Bool}
  {room : Nat} {closures : Bool}
  {applyClosure :
    CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}

/-- **At no spine the claim is the owned claim back to the closure blocks**
(`ModuleEntryClosureSpinesRuns.owned` at the run back to the closure blocks). -/
theorem ModuleEntryClosureSpinesRefinesTo.owned
    (refines :
      ModuleEntryClosureSpinesRefinesTo program runtime projectionIds globals P function
        declaration body code keep tagged shared [] room closures applyClosure) :
    ModuleEntryClosureOwnedRefinesAt program runtime projectionIds globals P function declaration
      body code keep tagged shared room closures applyClosure :=
  ModuleEntryClosureSpinesRuns.owned refines

end Owned

namespace Closing

/--
**A body that releases owned parameters, applies closures in front of its `cases` part or reads
spine positions refines under closed calls, at every last index whose owned bodies return to the
closure blocks (compiler IR → C refinement).**

For a body certified by `ClosureCasesReadyOn … paps applies [] false spines` at a last index
`after callee` of its generated callee (`entry`), which may apply closures in front of its `cases`
part when `applies` holds, under the premise that `tagged` then selects no parameter (`untagged`),
and whose `cases` blocks may read the locals of `spines`, whose owned bodies at that index are
simulated under the closed calls of `P` to the closure blocks of `code` (`leaf`,
`ClosureOwnedBodiesReturn`): `function` refines `body` from the callers whose arguments are
moreover `ParametersSpines spines` back to the callers that hold the counts and the closure blocks
(`ModuleEntryClosureSpinesRefinesTo`), by `ClosureCasesReadyOn.closureCountedCallRunWith`; at
`applies = true` the objects of the tagged arguments are apart from those of the kept ones
(`keptArguments_false`). For every program, runtime, module, code map and last index.
-/
theorem moduleEntryClosureSpinesRefinesTo_closedWith {applies : Bool}
    {spines : List (FVarId × List Nat)} {input : Input} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function} {globals : GlobalInfo}
    {code : Name → Value}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {after :
      GeneratedCallee program runtime → (Name → Value) → BlockAllocation →
        CertiLean.Runtime.State → Memory.State → Prop}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (applications : CountedApplicationsRefine runtime projectionIds code applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        applyClosure closureValue values state finalState result → result.IsObject)
    {function : Clight.Function} {declaration : Decl .impure} {body : Code .impure}
    (keep tagged shared : Param .impure → Bool) {room : Nat} {closures : Bool}
    (paramsNodup : (declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (sharedClosures : closures = true → ∀ param, shared param = false)
    (untagged : applies = true → ∀ param, tagged param = false)
    {paps : List Name}
    (leaf :
      ClosureOwnedBodiesReturn input.programCertificate program runtime projectionIds P
        ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals) functions
        code paps
        (Source.closedCall
          (rt := CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
          P ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call
          Source.Model.enter Source.Model.leave)
        after)
    (entry :
      ∃ callee : GeneratedCallee program runtime,
        callee.declaration = declaration ∧
          callee.baseContext = input.resolved.context input.runtime ∧
          callee.lowered.function = function ∧
          ClosureCasesReadyOn input.programCertificate program runtime projectionIds P
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
            functions callee paps applies [] false spines (fun _ => none)
            ((callee.declaration.params.toList.filter keep).map Param.fvarId) []
            ((callee.declaration.params.toList.filter tagged).map Param.fvarId)
            ((callee.declaration.params.toList.filter shared).map Param.fvarId) callee.code
            (after callee) ∧
            ∀ {f : Name} {info : Direct.FunctionInfo}
              (source :
                CertiLean.EmitC.Simulation.PartialApplicationSourceFunction callee.directContext
                  LP64ClightContext.context f info) block,
              (clightModel program runtime).findSymbol source.identifier = some block →
                code f = .pointer block Offset.zero)
    (value : declaration.value = .code body) :
    ModuleEntryClosureSpinesRefinesTo program runtime projectionIds globals P function
      declaration body code keep tagged shared spines room closures applyClosure := by
  intro arguments state entryState result bodyState ready fits tags sharedArguments spined typed
    bound execution
  obtain ⟨callee, declaration_eq, baseContext_eq, function_eq, bodyReady, codePointers⟩ := entry
  have code_eq : callee.code = body := by
    have calleeValue := callee.value
    rw [declaration_eq, value] at calleeValue
    exact (DeclValue.code.inj calleeValue).symm
  subst declaration_eq function_eq code_eq
  exact CountedClightCallRunAbove.clightCallRunAt
    (ClosureCasesReadyOn.closureCountedCallRunWith (fun _ _ _ => True) checkedProgramInput
      applications resultsObjects callee baseContext_eq codePointers keep tagged shared
      bodyReady (leaf callee baseContext_eq codePointers) ready (fits.mono (Nat.zero_le _)) tags
      spined
      (fun allowed => by
        rw [show tagged = fun _ => false from funext (untagged allowed), keptArguments_false typed]
        intro _ member
        cases member)
      sharedArguments sharedClosures paramsNodup typed bound execution)

/--
**A body that releases owned parameters before its `cases` part refines under closed calls, at
every last index whose owned bodies return to the closure blocks (compiler IR → C refinement).**

`moduleEntryClosureOwnedRefinesAt_closed` for a body certified by `ClosureCasesReady … paps` at a
last index `after callee` of its generated callee (`entry`), whose owned bodies at that index are
simulated under the closed calls of `P` to the closure blocks of `code`
(`leaf`, `ClosureOwnedBodiesReturn`): `function` refines `body` back to the callers that hold the
counts and the closure blocks (`ModuleEntryClosureOwnedRefinesAt`): `moduleEntryClosureSpinesRefinesTo_closedWith` at no
closure application in front of the `cases` part and no spine.
For every program, runtime, module, code map and last index.
-/
theorem moduleEntryClosureOwnedRefinesAt_closedWith {input : Input} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function} {globals : GlobalInfo}
    {code : Name → Value}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {after :
      GeneratedCallee program runtime → (Name → Value) → BlockAllocation →
        CertiLean.Runtime.State → Memory.State → Prop}
    (checkedProgramInput : program.input = input.programCertificate.program)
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
    (leaf :
      ClosureOwnedBodiesReturn input.programCertificate program runtime projectionIds P
        ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals) functions
        code paps
        (Source.closedCall
          (rt := CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
          P ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call
          Source.Model.enter Source.Model.leave)
        after)
    (entry :
      ∃ callee : GeneratedCallee program runtime,
        callee.declaration = declaration ∧
          callee.baseContext = input.resolved.context input.runtime ∧
          callee.lowered.function = function ∧
          ClosureCasesReady input.programCertificate program runtime projectionIds P
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
            functions callee paps
            ((callee.declaration.params.toList.filter keep).map Param.fvarId) []
            ((callee.declaration.params.toList.filter tagged).map Param.fvarId)
            ((callee.declaration.params.toList.filter shared).map Param.fvarId) callee.code
            (after callee) ∧
            ∀ {f : Name} {info : Direct.FunctionInfo}
              (source :
                CertiLean.EmitC.Simulation.PartialApplicationSourceFunction callee.directContext
                  LP64ClightContext.context f info) block,
              (clightModel program runtime).findSymbol source.identifier = some block →
                code f = .pointer block Offset.zero)
    (value : declaration.value = .code body) :
    ModuleEntryClosureOwnedRefinesAt program runtime projectionIds globals P function declaration
      body code keep tagged shared room closures applyClosure :=
  (moduleEntryClosureSpinesRefinesTo_closedWith (applies := false) (spines := [])
    checkedProgramInput applications resultsObjects keep tagged shared paramsNodup sharedClosures
    nofun leaf entry value).owned

/--
**A body that releases owned parameters before its `cases` part refines under closed calls that
refine, back to the callers that hold the counts and the closure blocks (compiler IR → C refinement).**

For calls of the module `P` under the primitives with the closure applications `applyClosure`
and the partial applications at the arities `globals` that are runs of the functions `functions`
at headroom 0 from and to the callers whose memory holds the closure blocks of the source heap at
`code`, from all the arguments (`refined`) and from the arguments that the C functions take
(`entries`), applications of `applyClosure` that refine the external call of `lean_apply_n` at
`code` and headroom 0 (`applications`) with object results (`resultsObjects`), and a generated
callee of `declaration`, emitted in the context of the function section of `input` and lowered to
`function`, whose body `body` (`value`) is certified by `ClosureCasesReady … paps` at the closure
heap relation on the owned parameters that `keep` selects, no borrowed local and the parameters
that `tagged` and `shared` select, with `code` at the emitted C function of every
function (`entry`), under parameters with distinct names (`paramsNodup`): `function` refines
`body` under the closed calls of `P` back to the callers that hold the counts and the closure
blocks (`ModuleEntryClosureOwnedRefinesAt … keep tagged shared room closures applyClosure`) at
every `closures` that is `false` when `shared` selects a parameter (`sharedClosures`):
`moduleEntryClosureOwnedRefinesAt_closedWith` at the closure heap relation, whose owned bodies are
`ClosureOwnedBodyReady.closureCountedRecursiveAt`.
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
            ((callee.declaration.params.toList.filter keep).map Param.fvarId) []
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
      body code keep tagged shared room closures applyClosure :=
  moduleEntryClosureOwnedRefinesAt_closedWith checkedProgramInput
    (after := fun _ code allocation sourceState memory =>
      EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
    applications resultsObjects keep tagged shared paramsNodup sharedClosures
    (fun _ baseContext_eq codePointers => fun ready returnsReady =>
      ready.closureCountedRecursiveAt checkedProgramInput (fun _ _ _ _ _ closed => closed)
        applications resultsObjects baseContext_eq refined (fun _ _ => entries) codePointers
        returnsReady)
    entry value

section OwnedCallsAt

/- The binders of `Input.CalleeEntryReady.headerEntryClosureOwnedCallsRefinesAt` in its order, and
the spines, `applies` and `untagged` of `headerEntryClosureSpinesCallsRefinesTo`. -/
variable {input : Input}
    (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    (inline : input.inlineClosure = true) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {members others : List Input}
    {globals : GlobalInfo} (keep tagged shared : Param .impure → Bool) (room : Nat)
    (closures : Bool) (sharedClosures : closures = true → ∀ param, shared param = false)
    {paps : List Name} (spines : List (FVarId × List Nat)) (applies : Bool)
    (untagged : applies = true → ∀ param, tagged param = false)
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

include ready body inline links linked keep tagged shared room closures sharedClosures callees
  reads results memberCallees unlinked notExtern nodup paramsNodup

include untagged in
/--
**A body at the inline-closure header that releases owned parameters, applies closures in front of
its `cases` part or reads spine positions, and calls functions of its module, refines back to the
callers that hold the counts and the closure blocks (compiler IR → C refinement).**

`headerEntryClosureOwnedCallsRefinesAt` for a body certified by `ClosureCasesReadyOn … paps
applies [] false spines` at the last index `PointedClosureRelation` of its context (`bodyReady`),
which may apply closures in front of its `cases` part when `applies` holds, under the premise that
`tagged` then selects no parameter (`untagged`), and whose `cases` blocks may read the locals of
`spines`: `function` refines `body` from the callers whose arguments are moreover
`ParametersSpines spines` (`ModuleEntryClosureSpinesRefinesTo`), by
`moduleEntryClosureSpinesRefinesTo_closedWith` at the owned bodies
`ClosureOwnedBodiesReturn.pointed`. The members pass the setter check at `calls = false`
(`guarded`, `Runtime.declsGuarded false`). For every program, runtime, module, code map, spines
and closure application.
-/
theorem Input.CalleeEntryReady.headerEntryClosureSpinesCallsRefinesTo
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
            Source.Model.enter Source.Model.leave)
          fun callee =>
            PointedClosureRelation (input.headerProgram inline)
              (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
                (input.headerRuntime inline))
              callee.directContext) →
        ClosureCasesReadyOn input.programCertificate (input.headerProgram inline)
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
          paps applies [] false spines (fun _ => none)
          ((input.declaration.params.toList.filter keep).map Param.fvarId) []
          ((input.declaration.params.toList.filter tagged).map Param.fvarId)
          ((input.declaration.params.toList.filter shared).map Param.fvarId) input.code
          (PointedClosureRelation (input.headerProgram inline)
            (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
              (input.headerRuntime inline))
            (ready.callee body (input.headerProgram inline)
              (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
                (input.headerRuntime inline))).directContext))
    (guarded : CertiLean.Runtime.declsGuarded false (members.map Input.declaration) = true) :
    ModuleEntryClosureSpinesRefinesTo (input.headerProgram inline)
      (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
        (input.headerRuntime inline))
      Program.GeneratedMainInlineHeader.identifiers.projection globals
      ((members ++ others).map Input.declaration) input.function input.declaration input.code
      code keep tagged shared spines room closures (MatchedApplyClosure call) := by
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
    moduleSignaturesReady rfl links linked memberCallees unlinked notExtern nodup fun _ => guarded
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
  have nonvoid :=
    DeclaredNonvoid.of_outside (calls :=
      ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
        globals).call) outside
  have counted :=
    signaturesReady.countedCallsRefine nonvoid (show 1 + 0 < 2 ^ 31 by decide) fun _ => rfl
  have entries :=
    signaturesReady.countedCallsRefineEntries nonvoid (show 1 + 0 < 2 ^ 31 by decide) fun _ => rfl
  have refined := fun {code : Name → Value} pointers =>
    signaturesReady.countedCallsRefineAt (DeclaredNonvoid.of_outside outside)
      (callsRefineAt_closureLinks rfl links linked
        (fun member memberMem => notExtern member (List.mem_append_left _ memberMem)) undeclared
        code)
      (fun signature_eq => transported pointers (signaturesReady.baseContext_eq signature_eq))
  exact moduleEntryClosureSpinesRefinesTo_closedWith rfl
    (countedApplicationsRefine callees reads) (MatchedApplyClosure.isObject results) keep tagged
    shared paramsNodup sharedClosures untagged
    (ClosureOwnedBodiesReturn.pointed rfl (refined pointers).1 (refined pointers).2
      (countedApplicationsRefine callees reads) (MatchedApplyClosure.isObject results)
      fun _ _ _ _ _ closed => closed)
    ⟨_, rfl, baseContext_eq, rfl,
      bodyReady
        (fun applications resultsObjects =>
          ClosureOwnedCallsRefine.of_closedCall rfl counted entries applications resultsObjects
            names fun _ _ _ _ _ primitive d declarationMem named => by
              obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
              exact notExtern other otherMem (named ▸ Source.Model.Prim.mem_primNames primitive))
        fun applications resultsObjects pointers =>
        ClosureOwnedCallsRefineAt.of_closedCallWith rfl
          (ClosureOwnedBodiesReturn.pointed rfl (refined pointers).1 (refined pointers).2
            applications resultsObjects fun _ _ _ _ _ closed => closed)
          applications resultsObjects names outside,
      pointers⟩
    ready.value

/--
**A body at the inline-closure header that releases owned parameters before its `cases` part and
calls functions of its module refines back to the callers that hold the counts and the closure
blocks (compiler IR → C refinement).**

`headerEntryClosureOwnedCallsRefines` with the claim `ModuleEntryClosureOwnedRefinesAt`: for the
module `(members ++ others).map Input.declaration`, whose members `members` are certified by
`CalleeBodyReadyAt … true` over that module (`memberCallees`), whose other declarations `others`
no link names (`unlinked`), with no name of a modeled extern (`notExtern`) and distinct names
(`nodup`), at a body `input.code` certified by `ClosureCasesReady … paps` at the last index
`PointedClosureRelation` of its context (`bodyReady`) once the closed calls of the module are
`ClosureOwnedCallsRefine … code paps` at every code map `code` whose closure applications refine
the external call of `lean_apply_n` at headroom 0 and return objects, and
`ClosureOwnedCallsRefineAt … code paps` at that last index of every callee at each such code map
which maps every function to the block of its emitted C function, when `code` is such a map
(`callees`, `pointers`, for every `f`, not only those of `paps`). The first are the counted runs
of the members (`ClosureOwnedCallsRefine.of_closedCall`). Every member is emitted in the same base context, so such a map points every function
of each of them too; the closed calls of the module are then runs at the closure heap relation
(`ReadySignaturesAt.countedCallsRefineAt` with `callsRefineAt_closureLinks`), so they are
`ClosureOwnedCallsRefineAt` (`ClosureOwnedCallsRefineAt.of_closedCallWith` at the owned bodies
`ClosureOwnedBodiesReturn.pointed`), and the claim is `headerEntryClosureSpinesCallsRefinesTo` at
no closure application in front of the `cases` part and no spine. A body certified at the closure heap relation is certified at the pointed
one (`ClosureCasesReadyOn.mono_after`), so this claim covers those bodies too. The members also pass
the setter check at `calls = false` (`guarded`, `Runtime.declsGuarded false`).
-/
theorem Input.CalleeEntryReady.headerEntryClosureOwnedCallsRefinesAt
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
            Source.Model.enter Source.Model.leave)
          fun callee =>
            PointedClosureRelation (input.headerProgram inline)
              (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
                (input.headerRuntime inline))
              callee.directContext) →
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
          ((input.declaration.params.toList.filter shared).map Param.fvarId) input.code
          (PointedClosureRelation (input.headerProgram inline)
            (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
              (input.headerRuntime inline))
            (ready.callee body (input.headerProgram inline)
              (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
                (input.headerRuntime inline))).directContext))
    (guarded : CertiLean.Runtime.declsGuarded false (members.map Input.declaration) = true) :
    ModuleEntryClosureOwnedRefinesAt (input.headerProgram inline)
      (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
        (input.headerRuntime inline))
      Program.GeneratedMainInlineHeader.identifiers.projection globals
      ((members ++ others).map Input.declaration) input.function input.declaration input.code
      code keep tagged shared room closures (MatchedApplyClosure call) :=
  (ready.headerEntryClosureSpinesCallsRefinesTo body inline links linked keep tagged shared room
    closures sharedClosures [] false nofun callees reads results memberCallees unlinked notExtern
    nodup paramsNodup pointers bodyReady guarded).owned

end OwnedCallsAt

end Closing

end CertiLean.EndToEnd
