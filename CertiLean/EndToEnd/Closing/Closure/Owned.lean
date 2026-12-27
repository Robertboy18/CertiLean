/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.Header
public import CertiLean.Simulation.Concrete.Closure.ObjTagRun

/-!
# The module claim of a body with owned releases or object `cases` before closure applications

`ModuleEntryClosureCountedRefinesWith` states the claim of a body certified by `ClosureBodyReady`,
from every caller with the counts and the closure blocks. A body whose head also releases an owned
parameter (`dec x 1 c false`) before it applies closures needs the counts of the objects it may
free, a body whose head is a `cases` on a parameter of object type reads the constructor of its
argument, and a release of a closure parameter in an arm only lowers its count when the caller
keeps another reference, so its claim asks four more facts of the caller:

* `ModuleEntryClosureOwnedRefines … keep tagged shared room closures applyClosure`: as
  `ModuleEntryClosureCountedRefinesWith` at headroom 0, for every caller whose arguments of the
  parameters that `keep` selects are `Runtime.ArgumentsReady` at `closures` (`keptArguments`; at
  `closures := true` they may reach closures, which a release then frees), whose counts have room
  for `room` increments (`CountsFit room`), whose arguments of the parameters that `tagged`
  selects are constructor values (`ObjectTagDiscriminant`) and whose arguments of the parameters
  that `shared` selects are `Runtime.SharedValues`; the other arguments, the closures among them,
  are any values; like `ModuleEntryClosureCountedRefinesWith`, its run starts from the entries of
  the arguments at the parameters that are not void (`nonvoidEntries`), the arguments of the C
  function;
* `Closing.moduleEntryClosureOwnedRefines_closed`: under closed calls that refine (for a counted
  module `Closing.moduleClosedCallsRefine_linked`), a generated callee whose body is certified by
  `ClosureCasesReady` on the owned parameters that `keep` selects and the parameters that `tagged`
  and `shared` select has that claim (`ClosureCasesReadyWith.closureCountedCallRunTo`), at
  `closures := true` when `shared` selects no parameter;
* `Closing.Input.CalleeEntryReady.headerEntryClosureOwnedPapRefines`: the same at the
  inline-closure header for any body facts, after partial applications whose functions the code
  map points to, at the matched saturating applications of a call relation whose calls are
  counted runs of the functions that the code map points to.
* `ModuleEntryClosureSpinesRefines … spines …`, `Closing.moduleEntryClosureSpinesRefines_closed`
  and `Closing.Input.LineCalleeReady.headerEntryClosureSpinesRefines` (the latter on the line route
  without partial applications): the same for a body certified by `ClosureCasesReadyOn … paps
  applies [] false spines`, which may also apply a closure in front of its `cases` part
  (`ClosureCasesReadyOn.applyCases`) when `tagged` selects no parameter at `applies = true`, and
  whose `cases` blocks may read fields projected from its parameters
  (`ClosureCasesReadyOn.projection`, `ClosureCasesReadyOn.objectCasesSpine`), for the callers whose
  arguments moreover are spine values at those positions (`ParametersSpines spines`); at
  `spines := []` it is the claim above (`ModuleEntryClosureSpinesRefines.owned`), and
  `Closing.moduleEntryClosureOwnedRefines_closed` is the second at `applies := false` and no spine.

All results hold for every program, runtime, module, predicates `keep`, `tagged` and `shared`,
list of spines, room and closure applications. Compiler IR → C refinement.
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
`ModuleEntryClosureSpinesRuns globals P declaration body keep tagged shared spines room closures
applyClosure run`: in the model of the top-half primitives with the closure applications
`applyClosure`, the partial applications at the arities `globals` and the calls of the module `P`
closed, every terminating run of `body`, entered with arguments of the parameter types of
`declaration` bound in the frame `Source.Model.enter state`, to `result` in `bodyState`, satisfies
`run` at the entries of the arguments at the parameters that are not void (`nonvoidEntries`),
`state`, `Source.Model.leave state bodyState` and `result`, when the arguments of the parameters
that `keep` selects are `Runtime.ArgumentsReady` at `closures` in `state` (`keptArguments`), the
counts of `state` have room for `room` increments (`CountsFit room`), the arguments of the
parameters that `tagged` selects are constructor values in `state` (`ObjectTagDiscriminant`), the
arguments of the parameters that `shared` selects are `Runtime.SharedValues` in `state` and the
arguments are spine values at the positions that `spines` gives their parameters
(`ParametersSpines spines`) in `state`. `ModuleEntryClosureSpinesRefines` (a counted run) and
`ModuleEntryClosureSpinesRefinesTo` (a run back to the closure blocks) are its instances.
-/
def ModuleEntryClosureSpinesRuns (globals : GlobalInfo) (P : List (Decl .impure))
    (declaration : Decl .impure) (body : Code .impure) (keep tagged shared : Param .impure → Bool)
    (spines : List (FVarId × List Nat)) (room : Nat) (closures : Bool)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (run :
      List CertiLean.Runtime.Value → CertiLean.Runtime.State → CertiLean.Runtime.State →
        CertiLean.Runtime.Value → Prop) : Prop :=
  ∀ arguments state entryState result bodyState,
    CertiLean.Runtime.ArgumentsReady (keptArguments keep declaration.params.toList arguments)
        state closures →
    CountsFit room state →
    (∀ value ∈ keptArguments tagged declaration.params.toList arguments,
      ObjectTagDiscriminant state value) →
    CertiLean.Runtime.SharedValues (keptArguments shared declaration.params.toList arguments)
        state →
    ParametersSpines spines state declaration.params.toList arguments →
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
        .empty entryState body (.returned result bodyState) →
    run (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/--
`ModuleEntryClosureOwnedRuns globals P declaration body keep tagged shared room closures
applyClosure run`: `ModuleEntryClosureSpinesRuns … keep tagged shared spines room closures
applyClosure run` without the premise on spines: every terminating run of `body` from a state
where the arguments are ready, the counts fit, the tagged arguments are constructor values and the
shared arguments are `Runtime.SharedValues` satisfies `run`. `ModuleEntryClosureOwnedRefines` (a
counted run) and `ModuleEntryClosureOwnedRefinesAt` (a run back to the closure blocks) are its
instances.
-/
def ModuleEntryClosureOwnedRuns (globals : GlobalInfo) (P : List (Decl .impure))
    (declaration : Decl .impure) (body : Code .impure) (keep tagged shared : Param .impure → Bool)
    (room : Nat) (closures : Bool)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (run :
      List CertiLean.Runtime.Value → CertiLean.Runtime.State → CertiLean.Runtime.State →
        CertiLean.Runtime.Value → Prop) : Prop :=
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
    run (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/-- **At no spine the claim is the claim without spines**, for every conclusion `run`:
`ParametersSpines []` holds of all arguments. -/
theorem ModuleEntryClosureSpinesRuns.owned {globals : GlobalInfo} {P : List (Decl .impure)}
    {declaration : Decl .impure} {body : Code .impure} {keep tagged shared : Param .impure → Bool}
    {room : Nat} {closures : Bool}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {run :
      List CertiLean.Runtime.Value → CertiLean.Runtime.State → CertiLean.Runtime.State →
        CertiLean.Runtime.Value → Prop}
    (refines :
      ModuleEntryClosureSpinesRuns globals P declaration body keep tagged shared [] room closures
        applyClosure run) :
    ModuleEntryClosureOwnedRuns globals P declaration body keep tagged shared room closures
      applyClosure run :=
  fun arguments state entryState result bodyState ready fits tags sharedArguments =>
    refines arguments state entryState result bodyState ready fits tags sharedArguments
      (fun _ _ _ _ member => nomatch member)

/--
`ModuleEntryClosureOwnedRefines program runtime projectionIds globals P function declaration body
code keep tagged shared room closures applyClosure`: in the model of the top-half primitives with
the closure applications `applyClosure`, the partial applications at the arities `globals` and the
calls of the module `P` closed, every terminating run of `body`, entered with arguments of the
parameter types of `declaration` bound in the frame `Source.Model.enter state`, to `result` in
`bodyState`, is a `ClosureCountedCallRun` of `function` in `clightModel program runtime`, at the
projection identifiers `projectionIds`, the code map `code` and headroom 0, from the entries of
the arguments at the parameters that are not void (`nonvoidEntries`, the arguments of the C
function, which has no parameter at a void one), from `state` to
`Source.Model.leave state bodyState` with `result`, when the arguments of the parameters that
`keep` selects are `Runtime.ArgumentsReady` at `closures` in `state` (`keptArguments`; at
`closures := true` a counted object they reach may be a closure), the counts of `state` have room
for `room` increments (`CountsFit room`), the arguments of the parameters that `tagged`
selects are constructor values in `state` (`ObjectTagDiscriminant`) and the arguments of the
parameters that `shared` selects are `Runtime.SharedValues` in `state`: each object they name is a
single-threaded object other than a constructor whose count is above the number of times they name
it. Compiler IR → C refinement.
-/
def ModuleEntryClosureOwnedRefines (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (body : Code .impure) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (room : Nat) (closures : Bool)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ModuleEntryClosureOwnedRuns globals P declaration body keep tagged shared room closures
    applyClosure
    (ClosureCountedCallRun program runtime projectionIds function
      (GeneratedValueType · declaration.type) code 0)

/--
`ModuleEntryClosureSpinesRefines … keep tagged shared spines room closures applyClosure`: the claim
`ModuleEntryClosureOwnedRefines … keep tagged shared room closures applyClosure` for the callers
whose arguments moreover are spine values at the positions that `spines` gives their parameters
(`ParametersSpines spines`) in `state`. Compiler IR → C refinement.
-/
def ModuleEntryClosureSpinesRefines (program : CheckedProgram)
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
    (ClosureCountedCallRun program runtime projectionIds function
      (GeneratedValueType · declaration.type) code 0)

section Owned

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {globals : GlobalInfo}
  {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
  {body : Code .impure} {code : Name → Value} {keep tagged shared : Param .impure → Bool}
  {room : Nat} {closures : Bool}
  {applyClosure :
    CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}

/-- **At no spine the claim is the owned claim** (`ModuleEntryClosureSpinesRuns.owned` at the
counted run). -/
theorem ModuleEntryClosureSpinesRefines.owned
    (refines :
      ModuleEntryClosureSpinesRefines program runtime projectionIds globals P function declaration
        body code keep tagged shared [] room closures applyClosure) :
    ModuleEntryClosureOwnedRefines program runtime projectionIds globals P function declaration
      body code keep tagged shared room closures applyClosure :=
  ModuleEntryClosureSpinesRuns.owned refines

end Owned

/--
`ModuleEntryClosureSpinesRefinesAt … keep tagged shared spines room closures applyClosure extra`:
for the callers of `ModuleEntryClosureSpinesRefines … keep tagged shared spines room closures
applyClosure`, every terminating run of `body` is a `CountedClightCallRunAboveTo` of `function` at
headroom 0 from every caller world whose memory relates the closure objects of the source heap to
their blocks by `code` (`EmbeddedClosureHeapRelation`) and meets every premise of `extra`, to the
counts at headroom 0 after the return. At `extra := []` it gives
`ModuleEntryClosureSpinesRefines` (`ClosureCountedCallRun.of_aboveTo`). Compiler IR → C refinement.
-/
def ModuleEntryClosureSpinesRefinesAt (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (body : Code .impure) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (spines : List (FVarId × List Nat)) (room : Nat)
    (closures : Bool)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)) : Prop :=
  ∀ arguments state entryState result bodyState,
    CertiLean.Runtime.ArgumentsReady (keptArguments keep declaration.params.toList arguments)
        state closures →
    CountsFit room state →
    (∀ value ∈ keptArguments tagged declaration.params.toList arguments,
      ObjectTagDiscriminant state value) →
    CertiLean.Runtime.SharedValues (keptArguments shared declaration.params.toList arguments)
        state →
    ParametersSpines spines state declaration.params.toList arguments →
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
        .empty entryState body (.returned result bodyState) →
    CountedClightCallRunAboveTo (fun _ _ _ => True)
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory ∧
          ∀ premise ∈ extra, premise allocation sourceState memory)
      (fun _ _ _ => True) program runtime projectionIds function
      (GeneratedValueType · declaration.type) 0 0
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/-- `ModuleEntryClosureSpinesRefinesAt … []` gives `ModuleEntryClosureSpinesRefines`: the counts
after the return are dropped (`ClosureCountedCallRun.of_aboveTo`). -/
theorem ModuleEntryClosureSpinesRefinesAt.spines {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {globals : GlobalInfo} {P : List (Decl .impure)} {function : Clight.Function}
    {declaration : Decl .impure} {body : Code .impure} {code : Name → Value}
    {keep tagged shared : Param .impure → Bool} {spines : List (FVarId × List Nat)} {room : Nat}
    {closures : Bool}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines :
      ModuleEntryClosureSpinesRefinesAt program runtime projectionIds globals P function
        declaration body code keep tagged shared spines room closures applyClosure []) :
    ModuleEntryClosureSpinesRefines program runtime projectionIds globals P function declaration
      body code keep tagged shared spines room closures applyClosure := by
  intro arguments state entryState result bodyState ready fits tags sharedArguments spined typed
    bound execution
  refine ClosureCountedCallRun.of_aboveTo (after := fun _ _ _ => True) (finalHeadroom := 0) ?_
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary aboveHolds relation counts closureBlocks valid related casted
  exact refines arguments state entryState result bodyState ready fits tags sharedArguments spined
    typed bound execution reserved allocation memory argumentValues caller callerLocals callerTemps
    continuation temporary aboveHolds relation counts
    ⟨closureBlocks, fun _ member => nomatch member⟩ valid related casted

namespace Closing

/--
**A body that releases owned parameters, applies closures, cases on its parameters and on fields
projected from them, or calls contract functions refines under closed calls that refine, from
callers with further premises (compiler IR → C refinement).**

For a body certified by `ClosureCasesReadyOn … paps applies [] false spines contracts`, which may
also apply closures in front of its `cases` part when `applies` holds, under the premise that
`tagged` then selects no parameter (`untagged`), whose `cases` blocks may read the locals of
`spines` (`ClosureCasesReadyOn.projection`, `ClosureCasesReadyOn.objectCasesSpine`) and whose
contract call `let`s call the functions of the map `contracts` (`ClosureCasesReadyOn.contractLet`),
for every list `extra` of further caller premises whose members the closure applications keep
(`applicationsWith`), that have the laws of the counted closure runs (`preserves`, `decrements`,
`releases`, `erases`, `frees`, `increments`, `letAssigns`) and read the source state through its
heap only (`heaps`), when the typed calls of the primitives refine over `contracts` from the worlds
of `CountsReady 0`, the closure blocks and `extra` (`contractsRefine`, which holds by default at the
empty map `contracts := fun _ => none`): `function` refines `body` from the callers whose arguments
are moreover `ParametersSpines spines` and whose worlds meet `extra`
(`ModuleEntryClosureSpinesRefinesAt … extra`). At `applies = true` the objects of the tagged
arguments are apart from those of the kept ones (`keptArguments_false`), and the run is
`ClosureCasesReadyOn.closureCountedCallRunToOn` at no kinded parameter (`kinded := fun _ => false`).
-/
theorem moduleEntryClosureSpinesRefinesAt_closed {applies : Bool}
    {spines : List (FVarId × List Nat)} {contracts : Name → Option Clight.Function}
    {input : Input} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    (checkedProgramInput : program.input = input.programCertificate.program)
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function} {globals : GlobalInfo}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refined :
      CountedCallsRefine program runtime projectionIds P functions 0
        (Source.closedCall
          (rt := CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
          P ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call
          Source.Model.enter Source.Model.leave))
    (entries :
      CountedCallsRefineEntries program runtime projectionIds P functions 0
        (Source.closedCall
          (rt := CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
          P ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call
          Source.Model.enter Source.Model.leave))
    {code : Name → Value}
    (applications : CountedApplicationsRefine runtime projectionIds code applyClosure 0)
    (resultsObjects :
      ∀ {closureValue : CertiLean.Runtime.Value} {values : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        applyClosure closureValue values state finalState result → result.IsObject)
    {extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (applicationsWith :
      CountedApplicationsRefineWith runtime projectionIds code applyClosure 0 extra)
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (decrements : ∀ premise ∈ extra, KeepsDecrement premise)
    (releases : ∀ premise ∈ extra, KeepsRelease premise)
    (erases : ∀ premise ∈ extra, KeepsErase premise)
    (frees : ∀ premise ∈ extra, KeepsFree premise)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    (heaps :
      ∀ premise ∈ extra, ∀ ⦃allocation : BlockAllocation⦄ ⦃source later : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄,
        premise allocation source memory → later.heap = source.heap →
          premise allocation later memory)
    {function : Clight.Function} {declaration : Decl .impure} {body : Code .impure}
    (keep tagged shared : Param .impure → Bool) {room : Nat} {closures : Bool}
    (paramsNodup : (declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (sharedClosures : closures = true → ∀ param, shared param = false)
    (untagged : applies = true → ∀ param, tagged param = false)
    {paps : List Name}
    (entry :
      ∃ callee : GeneratedCallee program runtime,
        callee.declaration = declaration ∧
          callee.baseContext = input.resolved.context input.runtime ∧
          callee.lowered.function = function ∧
          ClosureCasesReadyOn input.programCertificate program runtime projectionIds P
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals)
            functions callee paps applies [] false spines contracts
            ((callee.declaration.params.toList.filter keep).map Param.fvarId) []
            ((callee.declaration.params.toList.filter tagged).map Param.fvarId)
            ((callee.declaration.params.toList.filter shared).map Param.fvarId) callee.code ∧
            ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
              (source :
                CertiLean.EmitC.Simulation.PartialApplicationSourceFunction callee.directContext
                  LP64ClightContext.context f info) block,
              (clightModel program runtime).findSymbol source.identifier = some block →
                code f = .pointer block Offset.zero)
    (value : declaration.value = .code body)
    (contractsRefine :
      CallsRefineAt (WithCounts 0 (ClosureHeapAnd code extra)) program runtime projectionIds P
        contracts ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call
        := by exact fun _ _ _ _ _ _ _ mapped => nomatch mapped) :
    ModuleEntryClosureSpinesRefinesAt program runtime projectionIds globals P function declaration
      body code keep tagged shared spines room closures applyClosure extra := by
  intro arguments state entryState result bodyState ready fits tags sharedArguments spined typed
    bound execution
  obtain ⟨callee, declaration_eq, baseContext_eq, function_eq, bodyReady, codePointers⟩ := entry
  have code_eq : callee.code = body := by
    have calleeValue := callee.value
    rw [declaration_eq, value] at calleeValue
    exact (DeclValue.code.inj calleeValue).symm
  subst declaration_eq function_eq code_eq
  have none_eq :
      (callee.declaration.params.toList.filter fun _ => false).map Param.fvarId = [] := by
    simp
  exact ClosureCasesReadyOn.closureCountedCallRunToOn checkedProgramInput
    (fun _ _ _ _ _ call => call) refined entries applications resultsObjects (fun _ _ _ => True)
    callee applicationsWith preserves decrements releases erases frees increments letAssigns heaps
    baseContext_eq codePointers keep tagged shared (fun _ => false)
    (by rw [none_eq]; exact bodyReady) (fun nonempty => absurd none_eq nonempty)
    ready (fits.mono (Nat.zero_le _)) tags
    (by rw [keptArguments_false typed]; exact fun _ member => nomatch member) spined
    (fun allowed => by
      rw [show tagged = fun _ => false from funext (untagged allowed), keptArguments_false typed]
      intro _ member
      cases member)
    sharedArguments sharedClosures paramsNodup typed bound execution
    (contractsRefine := contractsRefine)

/--
**A body that releases owned parameters, applies closures, or cases on its parameters and on fields
projected from them refines under closed calls that refine (compiler IR → C refinement).**

`moduleEntryClosureOwnedRefines_closed` for a body certified by `ClosureCasesReadyOn … paps
applies [] false spines`, which may also apply closures in front of its `cases` part when
`applies` holds, under the premise that `tagged` then selects no parameter (`untagged`), and whose
`cases` blocks may read the locals of `spines` (`ClosureCasesReadyOn.projection`,
`ClosureCasesReadyOn.objectCasesSpine`), for callers whose arguments are moreover
`ParametersSpines spines`: at `applies = true` the objects of the tagged arguments are apart from
those of the kept ones (`keptArguments_false`), and the run is
`moduleEntryClosureSpinesRefinesAt_closed` at no further caller premise (`extra := []`) and no
contract function, without the counts after the return (`ModuleEntryClosureSpinesRefinesAt.spines`).
-/
theorem moduleEntryClosureSpinesRefines_closed {applies : Bool} {spines : List (FVarId × List Nat)}
    {input : Input} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    (checkedProgramInput : program.input = input.programCertificate.program)
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function} {globals : GlobalInfo}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refined :
      CountedCallsRefine program runtime projectionIds P functions 0
        (Source.closedCall
          (rt := CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
          P ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call
          Source.Model.enter Source.Model.leave))
    (entries :
      CountedCallsRefineEntries program runtime projectionIds P functions 0
        (Source.closedCall
          (rt := CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
          P ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call
          Source.Model.enter Source.Model.leave))
    {code : Name → Value}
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
            ((callee.declaration.params.toList.filter shared).map Param.fvarId) callee.code ∧
            ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
              (source :
                CertiLean.EmitC.Simulation.PartialApplicationSourceFunction callee.directContext
                  LP64ClightContext.context f info) block,
              (clightModel program runtime).findSymbol source.identifier = some block →
                code f = .pointer block Offset.zero)
    (value : declaration.value = .code body) :
    ModuleEntryClosureSpinesRefines program runtime projectionIds globals P function declaration
      body code keep tagged shared spines room closures applyClosure :=
  ModuleEntryClosureSpinesRefinesAt.spines
    (moduleEntryClosureSpinesRefinesAt_closed checkedProgramInput refined entries applications
      resultsObjects (extra := []) applications (fun _ member => nomatch member)
      (fun _ member => nomatch member) (fun _ member => nomatch member)
      (fun _ member => nomatch member) (fun _ member => nomatch member)
      (fun _ member => nomatch member) (fun _ member => nomatch member)
      (fun _ member => nomatch member) keep tagged shared paramsNodup sharedClosures untagged entry
      value)

/--
**A body that releases owned parameters before it applies closures refines under closed calls
that refine (compiler IR → C refinement).**

For calls of the module `P` under the primitives with the closure applications `applyClosure`
and the partial applications at the arities `globals` that refine the calls of the functions
`functions` at headroom 0, from all the arguments (`refined`) and from the arguments that the C
functions take (`entries`), for a counted module `moduleClosedCallsRefine_linked`,
applications of `applyClosure` that refine the external call of `lean_apply_n` at `code` and
headroom 0 (`applications`) with object results (`resultsObjects`), and a generated callee of
`declaration`, emitted in the context of the function section of `input` and lowered to
`function`, whose body `body` (`value`) is certified by `ClosureCasesReady … paps` on the owned
parameters that `keep` selects, no borrowed local and the parameters that `tagged`
and `shared` select, with `code` at the emitted C functions of the partially applied functions
`paps` (`entry`), under parameters with distinct names (`paramsNodup`): `function` refines `body`
under the closed calls of `P` (`ModuleEntryClosureOwnedRefines … keep tagged shared room closures
applyClosure`) at every `closures` that is `false` when `shared` selects a parameter
(`sharedClosures`), by `ClosureCasesReadyWith.closureCountedCallRunTo` at the non-void entries
without the counts after the return (`ClosureCountedCallRun.of_aboveTo`). It is
`moduleEntryClosureSpinesRefines_closed` at `applies := false` and no spine
(`ModuleEntryClosureSpinesRefines.owned`).
-/
theorem moduleEntryClosureOwnedRefines_closed {input : Input} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    (checkedProgramInput : program.input = input.programCertificate.program)
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function} {globals : GlobalInfo}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refined :
      CountedCallsRefine program runtime projectionIds P functions 0
        (Source.closedCall
          (rt := CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
          P ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call
          Source.Model.enter Source.Model.leave))
    (entries :
      CountedCallsRefineEntries program runtime projectionIds P functions 0
        (Source.closedCall
          (rt := CertiLean.Runtime.model
            ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals))
          P ((Source.Model.prims.withApplyClosure applyClosure).withPartialApply globals).call
          Source.Model.enter Source.Model.leave))
    {code : Name → Value}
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
            ((callee.declaration.params.toList.filter shared).map Param.fvarId) callee.code ∧
            ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
              (source :
                CertiLean.EmitC.Simulation.PartialApplicationSourceFunction callee.directContext
                  LP64ClightContext.context f info) block,
              (clightModel program runtime).findSymbol source.identifier = some block →
                code f = .pointer block Offset.zero)
    (value : declaration.value = .code body) :
    ModuleEntryClosureOwnedRefines program runtime projectionIds globals P function declaration
      body code keep tagged shared room closures applyClosure :=
  (moduleEntryClosureSpinesRefines_closed (applies := false) (spines := []) checkedProgramInput
    refined entries applications resultsObjects keep tagged shared paramsNodup sharedClosures nofun
    entry value).owned

/--
**A body at the inline-closure header that releases owned parameters before it applies a closure
parameter, after partial applications, refines from callers whose selected arguments are ready and
whose counts have room (compiler IR → C refinement).**

`moduleEntryClosureOwnedRefines_closed` for an input with the entry facts of the callee route
(`Input.CalleeEntryReady`) and the facts `body` of its body (`Input.CalleeBody`) evaluated with the
inline-closure header (`inline`), at the program `input.headerProgram inline`, the runtime
`ClosureApplicationRuntimeLayer.extend` of `input.headerRuntime inline` with the generated-main
projection identifiers, the links `links` of `lean.h` names to Clight functions with
`Header.ExternLink` of each (`linked`), and the matched saturating applications of a call relation
`call` whose calls are counted runs of the functions that `code` points to (`callees`) that keep
the locals of the caller (`reads`) and return objects (`results`), for members as in
`LineCalleeReady.entryClosureCountedRefines` (`memberCallees`, `notExtern`, `nodup`), a list
`paps` of partially applied functions that `code` maps to the blocks of their emitted C functions
(`pointers`), and the body `input.code` certified by `ClosureCasesReady … paps` over the
generated callee `ready.callee body` on the owned parameters that `keep` selects, no borrowed
local and the parameters that `tagged` and `shared` select (`bodyReady`), under
parameters with distinct names (`paramsNodup`): `input.function` refines `input.code`
(`ModuleEntryClosureOwnedRefines … keep tagged shared room closures (MatchedApplyClosure call)`),
at every `closures` that is `false` when `shared` selects a parameter (`sharedClosures`). The
bodies of
the line route (`Input.LineCalleeReady.headerEntryClosureSpinesRefines`, at `paps = []`) and of the
line route after partial applications (`Input.PapLineCalleeReady.calleeBody`) give `body`. The
members also pass the setter check at `calls = false` (`guarded`, `Runtime.declsGuarded false`).
-/
theorem Input.CalleeEntryReady.headerEntryClosureOwnedPapRefines {input : Input}
    (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    (inline : input.inlineClosure = true) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {members : List Input}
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
              (members.map Input.declaration)
              ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
                globals)
              (moduleLinkedFunctions members links) callee true [] callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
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
      ClosureCasesReady input.programCertificate (input.headerProgram inline)
        (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
          (input.headerRuntime inline))
        Program.GeneratedMainInlineHeader.identifiers.projection (members.map Input.declaration)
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
      (members.map Input.declaration) input.function input.declaration input.code code keep
      tagged shared room closures (MatchedApplyClosure call) :=
  moduleEntryClosureOwnedRefines_closed rfl
    (moduleClosedCallsRefine_linked rfl links linked memberCallees notExtern nodup
      fun _ => guarded).1
    (moduleClosedCallsRefine_linked rfl links linked memberCallees notExtern nodup
      fun _ => guarded).2
    (countedApplicationsRefine callees reads) (MatchedApplyClosure.isObject results) keep
    tagged shared paramsNodup sharedClosures ⟨_, rfl, rfl, rfl, bodyReady, pointers⟩ ready.value

/--
**A body of the line route at the inline-closure header that releases owned parameters, applies
closures, or cases on its parameters and on fields projected from them refines from callers whose
selected arguments are ready, whose counts have room and whose arguments are spine values
(compiler IR → C refinement).**

`moduleEntryClosureSpinesRefines_closed` for an input on the line route (`Input.LineCalleeReady`)
evaluated with the inline-closure header (`inline`), at the program `input.headerProgram inline`,
the runtime `ClosureApplicationRuntimeLayer.extend` of `input.headerRuntime inline` with the
generated-main projection identifiers, the links `links` of `lean.h` names to Clight functions with
`Header.ExternLink` of each (`linked`), and the matched saturating applications of a call relation
`call` whose calls are counted runs of the functions that `code` points to (`callees`) that keep the
locals of the caller (`reads`) and return objects (`results`), for members as in
`LineCalleeReady.entryClosureCountedRefines` (`memberCallees`, `notExtern`, `nodup`) and the body
`input.code` certified by `ClosureCasesReadyOn … [] applies [] false spines` over the generated
callee `ready.callee` on the owned parameters that `keep` selects, no borrowed local and
the parameters that `tagged` and `shared` select (`bodyReady`), under parameters with
distinct names (`paramsNodup`) and the premise that `tagged` selects no parameter at `applies =
true` (`untagged`): `input.function` refines `input.code` (`ModuleEntryClosureSpinesRefines … keep
tagged shared spines room closures (MatchedApplyClosure call)`), at every `closures` that is `false`
when `shared` selects a parameter (`sharedClosures`). At `spines := []` it gives
`ModuleEntryClosureOwnedRefines …` (`ModuleEntryClosureSpinesRefines.owned`), the claim of the line
route's owned and `cases` heads. The members also pass the setter check at `calls = false`
(`guarded`, `Runtime.declsGuarded false`).
-/
theorem Input.LineCalleeReady.headerEntryClosureSpinesRefines {input : Input}
    (ready : input.LineCalleeReady) (inline : input.inlineClosure = true)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {members : List Input}
    {globals : GlobalInfo} (keep tagged shared : Param .impure → Bool)
    (spines : List (FVarId × List Nat)) (room : Nat)
    (closures : Bool) (sharedClosures : closures = true → ∀ param, shared param = false)
    (applies : Bool) (untagged : applies = true → ∀ param, tagged param = false)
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
              (members.map Input.declaration)
              ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
                globals)
              (moduleLinkedFunctions members links) callee true [] callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    (paramsNodup : (input.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (bodyReady :
      ClosureCasesReadyOn input.programCertificate (input.headerProgram inline)
        (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
          (input.headerRuntime inline))
        Program.GeneratedMainInlineHeader.identifiers.projection (members.map Input.declaration)
        ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
          globals)
        (moduleLinkedFunctions members links)
        (ready.callee (input.headerProgram inline)
          (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
            (input.headerRuntime inline)))
        [] applies [] false spines (fun _ => none)
        ((input.declaration.params.toList.filter keep).map Param.fvarId) []
        ((input.declaration.params.toList.filter tagged).map Param.fvarId)
        ((input.declaration.params.toList.filter shared).map Param.fvarId) input.code)
    (guarded : CertiLean.Runtime.declsGuarded false (members.map Input.declaration) = true) :
    ModuleEntryClosureSpinesRefines (input.headerProgram inline)
      (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
        (input.headerRuntime inline))
      Program.GeneratedMainInlineHeader.identifiers.projection globals
      (members.map Input.declaration) input.function input.declaration input.code code keep
      tagged shared spines room closures (MatchedApplyClosure call) :=
  moduleEntryClosureSpinesRefines_closed rfl
    (moduleClosedCallsRefine_linked rfl links linked memberCallees notExtern nodup
      fun _ => guarded).1
    (moduleClosedCallsRefine_linked rfl links linked memberCallees notExtern nodup
      fun _ => guarded).2
    (countedApplicationsRefine callees reads) (MatchedApplyClosure.isObject results) keep
    tagged shared paramsNodup sharedClosures untagged
    ⟨_, rfl, rfl, rfl, bodyReady, fun member => by cases member⟩ ready.value

end Closing

end CertiLean.EndToEnd
