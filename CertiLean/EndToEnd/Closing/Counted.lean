/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Module
public import CertiLean.Simulation.Concrete.Body.Counted.Validate
public import CertiLean.Simulation.Concrete.Heap.Header.Calls
public import CertiLean.Source.ClosureApplication.Shared

/-!
# The counted route of the closing theorem

The validator route (`Closing.Input.CalleeReady.callRefines`) certifies bodies that
`BodyModule.validate` accepts; a nonpersistent increment `inc x n c false` is not among them, as
its step writes the count word of an object, which `ClightCallRun` does not ask of the caller's
memory. This module certifies a body with nonpersistent increments anywhere in it
(`CalleeBodyReadyAt … true`, which `BodyModule.checkAt_sound` at `counted = true` gives) under the
further premise on the caller's memory that `EntryCountedCallRun` states.

* `EntryCountedRefines program function declaration code headroom globals`: in the model of the
  top-half primitives with the partial applications at the arities `globals`, by default those of
  `declaration` alone (its calls are the primitive calls, not the closed calls of `declaration`;
  the counted route passes the declarations of the functions of the C file that the body
  partially applies besides `declaration`), every terminating run of `code` entered
  with arguments of the parameter types is an `EntryCountedCallRun` of `function` at `headroom`
  in `clightModel program (dispatcher program)`: a `ClightCallRun` from every caller whose memory
  has, besides `AllocationStateRelation`, `CountsReady headroom` (every heap object has a count
  word `m_rc` that encodes its count, has room for `headroom` more increments, and is writable).
* `EntryCountedRefinesWith program function declaration code headroom globals applyClosure`:
  `EntryCountedRefines … globals` in the model whose closure applications are `applyClosure`
  (`Primitives.withApplyClosure`). `EntryCountedRefines` is its instance at the closure
  applications of `Source.Model.prims`, which relate nothing; at
  `Runtime.saturatingApplyClosure call` the saturating applications of `lean_apply_n` have runs.
* `Closing.Input.CalleeEntryReady.entryCountedRefines` and its forms
  `CalleeReady.entryCountedRefines` and `LineCalleeReady.entryCountedRefines`: a body that is
  `CalleeBodyReadyAt … counted` over the generated callee of the declaration, for either value of
  `counted`, has `EntryCountedRefines` at headroom 0 (compiler IR → C refinement, with the premise
  `CountsReady 0` at the entry: it accepts stuck counts and asks no room for the increments of the
  body, since an encoded count has room for no increment, `RefCount.Encodes.incrementFits_zero`).
  The calls of the body are primitive calls of no generated function
  (`CountedCallsRefine.of_eq_none`), so the counted premise on the calls holds at headroom 0.
  A `CountedBodyReady` body without shapes at the zero floor is such a body
  (`CountedBodyReady.calleeBodyReadyAt`).
* `Closing.Input.CalleeEntryReady.entryCountedRefines_linked` and
  `LineCalleeReady.entryCountedRefines_linked`: the same over the function map of the declaration
  linked with the table bodies of header-row externs and narrow conversions and with the header's
  `lean_usize_to_nat` for `USize.toNat` and its alias `USize.toBitVec`,
  or the body of `lean_uint64_to_nat` for `UInt64.toNat` and its alias `UInt64.toBitVec`
  (`Header.ExternLink`,
  `Input.linkedFunctions`), whose calls are counted runs that keep the counts of the caller
  (`Header.countedCallsRefine_externLinks`).
  `CalleeEntryReady.entryCountedRefines` is the form with no link.
* `ModuleEntryCountedRefines program P function declaration code headroom`: `EntryCountedRefines`
  with the calls of the module `P` closed, in the model `Primitives.closeCalls P` of
  `ModuleCallRefines`, whose calls of a declaration of `P` run its body;
  `ModuleEntryCountedRefinesAt` is the same claim at a runtime interface and projection
  identifiers, which `ModuleEntryCountedRefines` fixes to `dispatcher program` and `dispatcherIds`;
  `ModuleEntryCountedRefinesWith … globals P …` is `ModuleEntryCountedRefinesAt` with the closures
  of the partial applications allocated at the arities of `globals`
  (`Primitives.closeCallsAt globals P`), for bodies that partially apply functions that are not
  declarations of `P`; `ModuleEntryCountedRefinesAt` is its case `GlobalInfo.ofDecls P`.
* `Closing.MemberCountedRefines … member` and `Closing.moduleCountedRefinesWith_of_members`: the
  members of a module with distinct names, each with a generated callee whose body is
  `CalleeBodyReadyAt … counted` or given with its refinement under the closed calls of the module
  from headroom 0 to headroom 0 (`CountedBodyRefines`, `Heap/CountedSteps.lean`), all have that
  refinement (compiler IR → C refinement), by the knot `CertifiedSignaturesAt.countedCallsRefine` with the given
  members (`GivenCountedAt`): a member that it certifies is a given member of the same module.
* `Closing.moduleEntryCountedRefinesWith_linked`: the theorem below at a checked program assembled
  from the program certificate, a runtime interface, projection identifiers and the arities
  `globals` of the partial applications, the case of `Closing.moduleCountedRefinesWith_of_members`
  where every member has a callee; `Closing.moduleEntryCountedRefinesAt_linked` is its case
  `GlobalInfo.ofDecls (members.map Input.declaration)`.
* `Closing.moduleEntryCountedRefines_linked` and `Closing.moduleEntryCountedRefines`: the members
  of a module with distinct names, each with a generated callee whose body is
  `CalleeBodyReadyAt … counted` over the module (`Input.CalleeEntryReady.exists_countedCallee`
  gives one from the readiness of its input), have `ModuleEntryCountedRefines` at headroom 0
  (compiler IR → C refinement, with the premise `CountsReady 0` at the entry). The closed calls are counted runs
  at headroom 0 by the knot `ReadySignaturesAt.countedCallsRefine` (`Heap/CountedSteps.lean`).

`EntryCountedRefines` differs from `CallRefines` in two ways, both stated: the caller's memory has
`CountsReady headroom`, and the source runs are those of the primitive calls, so a call of the
declaration itself is a primitive call (none is answered, as the declaration is not an extern of
`Source.primNames`).
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/--
`EntryCountedRefinesWith program function declaration code headroom globals applyClosure`:
`EntryCountedRefines program function declaration code headroom globals` in the model of the
top-half primitives with the partial applications at the arities `globals` and the closure
applications `applyClosure` (`(Source.Model.prims.withPartialApply globals).withApplyClosure
applyClosure`): every terminating run of `code` in that model, entered with arguments of the
parameter types of `declaration` bound in the frame `Source.Model.enter state`, to `result` in
`bodyState`, is an `EntryCountedCallRun` of `function` in `clightModel program (dispatcher
program)`, at the projection identifiers `dispatcherIds` and `headroom`, from the arguments of the
parameters that are not void (`nonvoidEntries declaration.params.toList arguments`, the arguments
that the C function takes), from `state` to `Source.Model.leave state bodyState` with `result`.
At `Runtime.saturatingApplyClosure call` the
saturating closure applications of `lean_apply_n` have runs that call `call`.
-/
def EntryCountedRefinesWith (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) (headroom : Nat) (globals : GlobalInfo)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withPartialApply globals).withApplyClosure applyClosure))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withPartialApply globals).withApplyClosure applyClosure))
        .empty entryState code (.returned result bodyState) →
    EntryCountedCallRun program (dispatcher program) dispatcherIds function
      (GeneratedValueType · declaration.type) headroom
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/--
`EntryCountedRefines program function declaration code headroom globals`: the Clight function
`function` of the checked program `program` refines the impure LCNF body `code` of the
declaration `declaration` from every caller whose memory has the counts of the source state with
room for `headroom` more increments. In the model of the top-half primitives with the partial
applications at the arities `globals` (`Source.Model.prims.withPartialApply globals`, whose calls
are the primitive calls; by default `GlobalInfo.ofDecls [declaration]`, the arity of
`declaration` alone, and on the counted route `GlobalInfo.ofDecls (declaration :: targets)` with
the declarations `targets` of the functions of the C file that `code` partially applies), every
terminating run of `code` entered with arguments of the parameter types
of `declaration`, bound in the frame `Source.Model.enter state`, to `result` in `bodyState` is an
`EntryCountedCallRun` of `function` in `clightModel program (dispatcher program)`, at the
projection identifiers `dispatcherIds` and `headroom`, from the arguments of the parameters that
are not void (`nonvoidEntries`; all of them when no parameter is void), from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type of the result
type of `declaration`: a `ClightCallRun` from every caller memory with `CountsReady headroom`
(every heap object has a count word `m_rc` that encodes its count, has room for `headroom` more
increments, and is a writable `int32`).

It is `EntryCountedRefinesWith` at the closure applications of `Source.Model.prims`, which relate
nothing: a body whose runs must pass a closure application meets it vacuously.
-/
def EntryCountedRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) (headroom : Nat)
    (globals : GlobalInfo := GlobalInfo.ofDecls [declaration]) : Prop :=
  EntryCountedRefinesWith program function declaration code headroom globals
    Source.Model.prims.applyClosure

/-- The declarations of the definitions of `evaluation` at the positions `positions`, in their
order; a position past the last definition gives none. The counted route states
`EntryCountedRefines` with the partial applications at the arities
`GlobalInfo.ofDecls (declaration :: evaluation.declarationsAt targets)`, where `targets` are the
positions of the other definitions of the C file that the body partially applies. -/
def Evaluation.declarationsAt (evaluation : Evaluation) (positions : List Nat) :
    List (Decl .impure) :=
  positions.filterMap fun position =>
    (evaluation.definitions[position]?).map FunctionEvaluation.declaration

/--
`ModuleEntryCountedRefinesAt program runtime projectionIds P function declaration code headroom`:
the Clight function `function` of the checked program `program` refines the impure LCNF body
`code` of the declaration `declaration` with the calls of the module `P` closed, from every caller
whose memory has the counts of the source state with room for `headroom` more increments. In the
model of the top-half primitives whose calls of a declaration of `P` run its body
(`Primitives.closeCalls P`, as in `ModuleCallRefines`), every terminating run of `code` entered
with arguments of the parameter types of `declaration`, bound in the frame
`Source.Model.enter state`, to `result` in `bodyState` is an `EntryCountedCallRun` of `function`
in `clightModel program runtime`, at the projection identifiers `projectionIds` and `headroom`,
from the arguments of the parameters that are not void (`nonvoidEntries`), from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type of
the result type of `declaration`, as in `EntryCountedRefines`, whose source calls are the
primitive calls.
-/
def ModuleEntryCountedRefinesAt (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (headroom : Nat) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls P)) .empty entryState code
        (.returned result bodyState) →
    EntryCountedCallRun program runtime projectionIds function
      (GeneratedValueType · declaration.type) headroom
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/--
`ModuleEntryCountedRefinesWith program runtime projectionIds globals P function declaration code
headroom`: `ModuleEntryCountedRefinesAt` with the arities of the partial applications read from
`globals` (`Primitives.closeCallsAt globals P`), so that the bodies of the module `P` may partially
apply functions that are not declarations of `P`, as `EntryCountedRefines … globals` for one
declaration. At `globals := GlobalInfo.ofDecls P` it is `ModuleEntryCountedRefinesAt` by
definition.
-/
def ModuleEntryCountedRefinesWith (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) (headroom : Nat) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCallsAt globals P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (Source.Model.prims.closeCallsAt globals P)) .empty entryState
        code (.returned result bodyState) →
    EntryCountedCallRun program runtime projectionIds function
      (GeneratedValueType · declaration.type) headroom
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/--
`ModuleEntryCountedRefines program P function declaration code headroom`: the Clight function
`function` of the checked program `program` refines the impure LCNF body `code` of the declaration
`declaration` with the calls of the module `P` closed, from every caller whose memory has the counts
of the source state with room for `headroom` more increments: `ModuleEntryCountedRefinesAt` in
`clightModel program (dispatcher program)`, at the projection identifiers `dispatcherIds`.
-/
def ModuleEntryCountedRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (headroom : Nat) : Prop :=
  ModuleEntryCountedRefinesAt program (dispatcher program) dispatcherIds P function declaration code
    headroom

namespace Closing

namespace Input

variable {input : Input}

/--
**A certified body with increments and header-row calls refines from callers with the counts
(compiler IR → C refinement).**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body (`CalleeBody`) and a list
`links` of extern names with Clight functions, each the function of the table body of its name over
an injective naming, the table body of a narrow conversion `UInt8.toNat`, `UInt16.toNat` or
`UInt32.toNat`, or the header's `lean_usize_to_nat` for `USize.toNat` and its alias `USize.toBitVec`,
or the body of `lean_uint64_to_nat` for `UInt64.toNat` and its alias `UInt64.toBitVec`
(`Header.ExternLink`), at the runtime of the closed theorems `EndToEnd.dispatcher input.program`
with its projection identifiers `EndToEnd.dispatcherIds`, if the body `input.code` is
`CalleeBodyReadyAt … counted`, for either value of `counted`, over the generated callee
`ready.callee body` of the declaration for the top-half primitives with the partial applications at
the arities `globals` and the function map `input.linkedFunctions links`, then the Clight function
`input.function` refines the body from every caller memory with `CountsReady 0`
(`EntryCountedRefines` at headroom 0 and `globals`), in the model with the same partial
applications, which asks no room beyond the encoding (`RefCount.Encodes.incrementFits_zero`): stuck
counts are accepted, and the nonpersistent increments of the body ask no room
(`CalleeBodyReadyAt.countedClightCallRun_zero`). The calls of the body are primitive calls of
modeled externs; `input.functions` maps none of them, as the declaration is not one of them, and the
calls of the linked names are counted runs at headroom 0 that keep the counts of the caller
(`Header.countedCallsRefine_externLinks` at the literal header of the configuration,
`Closing.Input.headerCertificates`). A counted body (`counted = true`) also has its setters guarded
(`guarded`, `Runtime.setsGuarded`), since `CountsReady` asks writability only of counted objects.
-/
theorem CalleeEntryReady.entryCountedRefines_linked (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {globals : GlobalInfo}
    {counted : Bool}
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply globals)
        (input.linkedFunctions links) (ready.callee body input.program (dispatcher input.program))
        counted [] input.code)
    (guarded : counted = true → CertiLean.Runtime.setsGuarded true [] [] input.code = true :=
      by exact fun allowed => absurd allowed Bool.false_ne_true) :
    EntryCountedRefines input.program input.function input.declaration input.code 0 globals := by
  obtain ⟨header⟩ := input.headerCertificates.2
  have refined :
      CountedCallsRefine input.program (dispatcher input.program) dispatcherIds
        [input.declaration] (input.linkedFunctions links) 0
        (Source.Model.prims.withPartialApply globals).call :=
    Header.countedCallsRefine_externLinks input.programCertificate input.program rfl header
      (dispatcher input.program) dispatcherIds linked ready.undeclared
      (fun _ _ _ _ _ call => call) fun name _ _ _ _ primitive =>
        ite_eq_right fun same : name = input.declaration.name =>
          ready.notExtern (same ▸ Source.Model.Prim.mem_primNames primitive)
  intro arguments state entryState result bodyState typed bound execution
  exact (CalleeBodyReadyAt.countedClightCallRun_zero rfl
    (R := (Source.Model.prims.withPartialApply globals).call)
    (fun _ _ _ _ _ call => Source.closedCall_prim call) refined
    (ready.callee body input.program (dispatcher input.program))
    (fun _ _ => refined.entries fun _ _ _ _ _ call d member named =>
      ready.undeclared d member (named ▸ Source.Model.Prim.mem_primNames call))
    rfl bodyReady typed bound execution
    (keeps := fun _ => Source.Model.prims_keepsCounted.withPartialApply globals)
    (guarded := guarded)).readyCallRun

/--
**A certified body with increments refines from callers with the counts (compiler IR → C refinement).**

`CalleeEntryReady.entryCountedRefines_linked` with no link: for an input whose `CalleeEntryReady`
holds and the facts `body` of its body (`CalleeBody`), at the runtime of the closed theorems
`EndToEnd.dispatcher input.program` with its projection identifiers `EndToEnd.dispatcherIds`, if
the body `input.code` is `CalleeBodyReadyAt … counted`, for either value of `counted`, over the
generated callee `ready.callee body` of the declaration for the top-half primitives with the
partial applications at the arities `globals` (which `BodyModule.validateAt_sound` gives), then
the Clight function `input.function` refines the body from every caller memory with
`CountsReady 0` (`EntryCountedRefines` at headroom 0 and `globals`): stuck counts are accepted, and the
nonpersistent increments of the body ask no room. The calls of the body are primitive calls of
modeled externs, which `input.functions` does not map, as the declaration is not one of them.
-/
theorem CalleeEntryReady.entryCountedRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {globals : GlobalInfo}
    {counted : Bool}
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply globals)
        input.functions (ready.callee body input.program (dispatcher input.program)) counted []
        input.code)
    (guarded : counted = true → CertiLean.Runtime.setsGuarded true [] [] input.code = true :=
      by exact fun allowed => absurd allowed Bool.false_ne_true) :
    EntryCountedRefines input.program input.function input.declaration input.code 0 globals :=
  ready.entryCountedRefines_linked body []
    (Header.externLinks_of_headerLinks Header.headerLinks_nil)
    (input.linkedFunctions_nil ▸ bodyReady) guarded

/-- `CalleeEntryReady.entryCountedRefines` for an input whose `calleeCheck` holds
(`CalleeReady`), at the facts `CalleeReady.calleeBody` of its body: a body that is
`CalleeBodyReadyAt … counted` over the generated callee `ready.callee` has `EntryCountedRefines`
at headroom 0 (compiler IR → C refinement, with `CountsReady 0` at the entry). -/
theorem CalleeReady.entryCountedRefines (ready : input.CalleeReady) {globals : GlobalInfo}
    {counted : Bool}
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply globals)
        input.functions (ready.callee input.program (dispatcher input.program)) counted []
        input.code)
    (guarded : counted = true → CertiLean.Runtime.setsGuarded true [] [] input.code = true :=
      by exact fun allowed => absurd allowed Bool.false_ne_true) :
    EntryCountedRefines input.program input.function input.declaration input.code 0 globals :=
  ready.toCalleeEntryReady.entryCountedRefines ready.calleeBody bodyReady guarded

/-- `CalleeEntryReady.entryCountedRefines` for an input on the line route (`LineCalleeReady`), at
the facts `LineCalleeReady.calleeBody` of its body: a body that is `CalleeBodyReadyAt … counted`
over the generated callee `ready.callee` has `EntryCountedRefines` at headroom 0 (compiler IR → C refinement,
with `CountsReady 0` at the entry). -/
theorem LineCalleeReady.entryCountedRefines (ready : input.LineCalleeReady) {globals : GlobalInfo}
    {counted : Bool}
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply globals)
        input.functions (ready.callee input.program (dispatcher input.program)) counted []
        input.code)
    (guarded : counted = true → CertiLean.Runtime.setsGuarded true [] [] input.code = true :=
      by exact fun allowed => absurd allowed Bool.false_ne_true) :
    EntryCountedRefines input.program input.function input.declaration input.code 0 globals :=
  ready.toCalleeEntryReady.entryCountedRefines ready.calleeBody bodyReady guarded

/-- `CalleeEntryReady.entryCountedRefines_linked` for an input on the line route
(`LineCalleeReady`), at the facts `LineCalleeReady.calleeBody` of its body: a body that is
`CalleeBodyReadyAt … counted` over the generated callee `ready.callee` and the function map
`input.linkedFunctions links` of header-row and conversion links `links` (`Header.ExternLink`) has
`EntryCountedRefines` at headroom 0 (compiler IR → C refinement, with `CountsReady 0` at the entry). -/
theorem LineCalleeReady.entryCountedRefines_linked (ready : input.LineCalleeReady)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {globals : GlobalInfo}
    {counted : Bool}
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply globals)
        (input.linkedFunctions links) (ready.callee input.program (dispatcher input.program))
        counted [] input.code)
    (guarded : counted = true → CertiLean.Runtime.setsGuarded true [] [] input.code = true :=
      by exact fun allowed => absurd allowed Bool.false_ne_true) :
    EntryCountedRefines input.program input.function input.declaration input.code 0 globals :=
  ready.toCalleeEntryReady.entryCountedRefines_linked ready.calleeBody links linked bodyReady
    guarded

/-- The callee of an input in a module of `moduleEntryCountedRefines_linked`: for an input whose
`CalleeEntryReady` holds, the facts `body` of its body, a function map `functions` that maps its
name to its Clight function (`lookup`) and a body `CalleeBodyReadyAt … counted` over the generated
callee `ready.callee body` (`bodyReady`), that callee is a generated callee of its declaration,
emitted in the context of the function section, whose lowered function `functions` maps its name
to and whose body is certified. -/
theorem CalleeEntryReady.exists_countedCallee (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {counted : Bool} (lookup : functions input.declaration.name = some input.function)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds P primitives functions
        (ready.callee body input.program (dispatcher input.program)) counted [] input.code) :
    ∃ callee : GeneratedCallee input.program (dispatcher input.program),
      callee.declaration = input.declaration ∧
        callee.baseContext = input.resolved.context input.runtime ∧
        functions input.declaration.name = some callee.lowered.function ∧
        CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
          dispatcherIds P primitives functions callee counted [] callee.code :=
  ⟨ready.callee body input.program (dispatcher input.program), rfl, rfl, lookup, bodyReady⟩

end Input

/--
`MemberCountedRefines input members program runtime projectionIds globals functions counted
member`: the member `member` of the module `members` is certified with the counts in one of two
ways, over the top-half primitives with the partial applications at the arities `globals`:

* it has a generated callee of its declaration over `program` and `runtime`, emitted in the
  context of the function section of `input`, whose lowered function `functions` maps its name to,
  whose body is `CalleeBodyReadyAt … counted` for the module `members.map Input.declaration` and
  the function map `functions`, and whose body passes the setter check `setsGuarded true` at
  `counted = true`; or
* it comes with its refinement under the closed calls of the module from headroom 0 to headroom 0
  (`CountedBodyRefines` over `Source.Model.prims.closeCallsAt globals`, the conclusion of
  `moduleCountedRefinesWith_of_members`), its declaration has the body `member.code`, `functions`
  maps its name to `member.function`, and that function has one C parameter per parameter of the
  declaration that is not void.

The second case is the claim of a member certified by another route, or by
`moduleCountedRefinesWith_of_members` on the same module: a caller is certified from it without a
body certificate for the member.
-/
def MemberCountedRefines (input : Input) (members : List Input) (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (functions : Name → Option Clight.Function) (counted : Bool)
    (member : Input) : Prop :=
  (∃ callee : GeneratedCallee program runtime,
      callee.declaration = member.declaration ∧
        callee.baseContext = input.resolved.context input.runtime ∧
        functions member.declaration.name = some callee.lowered.function ∧
        CalleeBodyReadyAt input.programCertificate program runtime projectionIds
          (members.map Input.declaration) (Source.Model.prims.withPartialApply globals) functions
          callee counted [] callee.code ∧
        (counted = true → CertiLean.Runtime.setsGuarded true [] [] callee.code = true)) ∨
    (CountedBodyRefines program runtime projectionIds
        (Source.Model.prims.closeCallsAt globals (members.map Input.declaration)) member.function
        member.declaration member.code 0 ∧
      member.declaration.value = .code member.code ∧
      functions member.declaration.name = some member.function ∧
      (member.declaration.params.toList.filter fun parameter => !parameter.type.isVoid).length =
        member.function.parameters.length)

/--
**The members of a module refine with the counts when each has a counted body or comes with its
counted refinement (compiler IR → C refinement).**

Let `members` be inputs of C definitions whose programs and program certificates are those of
`input`, with distinct declaration names (`nodup`), none named by a modeled extern (`notExtern`),
`links` header-row and conversion links (`Header.ExternLink`), and let every member be certified
with the counts over a checked program `program` assembled from the program certificate of `input`
(`checkedProgramInput`), the function map `moduleLinkedFunctions members links` and the arities
`globals` of the partial applications (`callees`, `MemberCountedRefines`): by a generated callee
with a `CalleeBodyReadyAt … counted` body, or by its refinement `CountedBodyRefines` under the
closed calls of the module from headroom 0 to headroom 0. Then for every member `member` whose
declaration has the body `member.code` (`value`) and whose name the map sends to its Clight
function (`lookup`), that function refines the body under the closed calls of the module from
headroom 0 to headroom 0 (`CountedBodyRefines` over `Source.Model.prims.closeCallsAt globals`):
from every caller memory with `CountsReady 0`, stuck counts accepted, the call returns to the
caller with `CountsReady 0` of the final state, which is the claim of a given member, so a member
that it certifies is a given member of the same module.

The members with callees give certified signatures (`CertifiedSignaturesAt.exists_of_chosen`),
whose primitive calls are header-row or conversion runs that keep the counts
(`Header.countedCallsRefine_externLinks`); the other members of the module are given
(`GivenCountedAt`), so the closed calls are counted runs at headroom 0 by the knot
(`CertifiedSignaturesAt.countedCallsRefine`), and the body of a member with a callee under them is
a counted run from headroom 0 to headroom 0 (`CalleeBodyReadyAt.countedClightCallRun_zero`).
-/
theorem moduleCountedRefinesWith_of_members {input : Input} {members : List Input}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {counted : Bool}
    {globals : GlobalInfo}
    (callees :
      ∀ member ∈ members,
        MemberCountedRefines input members program runtime projectionIds globals
          (moduleLinkedFunctions members links) counted member)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    {member : Input} (mem : member ∈ members)
    (value : member.declaration.value = .code member.code)
    (lookup : moduleLinkedFunctions members links member.declaration.name = some member.function) :
    CountedBodyRefines program runtime projectionIds
      (Source.Model.prims.closeCallsAt globals (members.map Input.declaration)) member.function
      member.declaration member.code 0 := by
  have undeclared : ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames := by
    intro d declarationMem
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
    exact notExtern other otherMem
  obtain ⟨header⟩ := input.headerCertificates.2
  rw [moduleLinkedFunctions_eq_or] at callees lookup
  have outside :
      ∀ name arguments state finalState result,
        (Source.Model.prims.withPartialApply globals).call name arguments state finalState result →
          ∀ d ∈ members.map Input.declaration, d.name ≠ name :=
    primsCall_outside undeclared
  obtain ⟨signatures, signed, unchosen⟩ :=
    CertifiedSignaturesAt.exists_of_chosen (certified := input.programCertificate)
      (primitives := Source.Model.prims.withPartialApply globals)
      (functions := fun name => (moduleFunctions members name).or (links.lookup name))
      (counted := counted) checkedProgramInput
      (fun d => ∃ callee : GeneratedCallee program runtime,
        callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
          (moduleFunctions members d.name).or (links.lookup d.name) =
            some callee.lowered.function ∧
          CalleeBodyReadyAt input.programCertificate program runtime projectionIds
            (members.map Input.declaration) (Source.Model.prims.withPartialApply globals)
            (fun name => (moduleFunctions members name).or (links.lookup name)) callee counted []
            callee.code ∧
          (counted = true → CertiLean.Runtime.setsGuarded true [] [] callee.code = true))
      (fun _ _ ⟨callee, declaration_eq, baseContext_eq, calleeLookup, bodyReady, _⟩ =>
        ⟨callee, declaration_eq, baseContext_eq, calleeLookup, bodyReady⟩)
      (by rw [List.map_map]; exact nodup) outside
      (fun _ _ =>
        Header.countedCallsRefine_externLinks input.programCertificate program
          checkedProgramInput header runtime projectionIds linked undeclared
          (fun _ _ _ _ _ call => call) fun _ _ _ _ _ primitive =>
            moduleFunctions_eq_none_of_mem_primNames notExtern
              (Source.Model.Prim.mem_primNames primitive))
      (guarded := fun allowed =>
        ⟨true, Source.Model.prims_keepsCounted.withPartialApply globals,
          fun _ _ ⟨callee, declaration_eq, _, _, _, guard⟩ body bodyValue => by
            have calleeValue := callee.value
            rw [declaration_eq, bodyValue] at calleeValue
            rw [DeclValue.code.inj calleeValue]
            exact guard allowed⟩)
  have given :
      GivenCountedAt program runtime projectionIds (members.map Input.declaration)
        (Source.Model.prims.withPartialApply globals)
        (fun name => (moduleFunctions members name).or (links.lookup name)) signatures 0 := by
    intro d declarationMem body bodyValue none_eq function functionLookup
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp declarationMem
    rcases callees other otherMem with ready | ⟨refines, otherValue, otherLookup, length⟩
    · exact absurd ready (unchosen _ declarationMem none_eq)
    · rw [bodyValue] at otherValue
      rw [otherLookup] at functionLookup
      cases DeclValue.code.inj otherValue
      cases functionLookup
      exact ⟨length, refines⟩
  rcases callees member mem with
    ⟨callee, declaration_eq, baseContext_eq, calleeLookup, bodyReady, guard⟩ | ⟨refines, _⟩
  · intro arguments state entryState result bodyState typed bound execution
    have code_eq : callee.code = member.code := by
      have calleeValue := callee.value
      rw [declaration_eq, value] at calleeValue
      exact (DeclValue.code.inj calleeValue).symm
    rw [lookup] at calleeLookup
    rw [Option.some.inj calleeLookup, ← declaration_eq]
    rw [← declaration_eq] at typed bound
    rw [← code_eq] at execution
    exact CalleeBodyReadyAt.countedClightCallRun_zero checkedProgramInput
      (fun _ _ _ _ _ call => call)
      (signed.countedCallsRefine (DeclaredNonvoid.of_outside outside) given
        (show 1 + 0 < 2 ^ 31 by decide) fun _ => rfl)
      callee (fun _ _ => signed.countedCallsRefineEntries (DeclaredNonvoid.of_outside outside)
        given (show 1 + 0 < 2 ^ 31 by decide) fun _ => rfl)
      baseContext_eq bodyReady typed bound execution
      (keeps := fun _ =>
        (Source.Model.prims_keepsCounted.withPartialApply globals).closedCall
          fun _ _ _ _ _ call => call)
      guard
  · exact refines

/--
**The members of a module with counted bodies, header-row calls and partial applications at the
arities `globals` refine under its closed calls from callers with the counts (compiler IR → C refinement).**

As `moduleEntryCountedRefinesAt_linked`, with the arities of the partial applications of the
top-half primitives read from `globals` instead of the declarations of the module: let every member
have a generated callee whose body is `CalleeBodyReadyAt … counted` for the module
`members.map Input.declaration`, the primitives `Source.Model.prims.withPartialApply globals` and
the function map `moduleLinkedFunctions members links` (`callees`). Then every member's Clight
function refines its body under the closed calls of the module with the closures allocated at the
arities of `globals` (`ModuleEntryCountedRefinesWith … globals` at headroom 0), from every caller
memory with `CountsReady 0`, stuck counts accepted: `globals` lists the arities of the functions
the bodies partially apply, members or not (for the counted route, the members and the functions
of the C file their bodies partially apply). It is `moduleCountedRefinesWith_of_members` with every
member in its first case, whose setters are guarded (`guarded`, `Runtime.declsGuarded` of the
declarations), dropping the counts at the return (`CountedClightCallRun.readyCallRun`).
-/
theorem moduleEntryCountedRefinesWith_linked {input : Input} {members : List Input}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {counted : Bool}
    {globals : GlobalInfo}
    (callees :
      ∀ member ∈ members,
        ∃ callee : GeneratedCallee program runtime,
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            CalleeBodyReadyAt input.programCertificate program runtime projectionIds
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply globals)
              (moduleLinkedFunctions members links) callee counted [] callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    {member : Input} (mem : member ∈ members)
    (value : member.declaration.value = .code member.code)
    (lookup : moduleLinkedFunctions members links member.declaration.name = some member.function)
    (guarded :
      counted = true →
        CertiLean.Runtime.declsGuarded true (members.map Input.declaration) = true :=
      by exact fun allowed => absurd allowed Bool.false_ne_true) :
    ModuleEntryCountedRefinesWith program runtime projectionIds globals
      (members.map Input.declaration) member.function member.declaration member.code 0 :=
  fun _ _ _ _ _ typed bound execution =>
    (moduleCountedRefinesWith_of_members checkedProgramInput links linked
      (fun other otherMem =>
        let ⟨callee, declaration_eq, baseContext_eq, calleeLookup, bodyReady⟩ :=
          callees other otherMem
        .inl ⟨callee, declaration_eq, baseContext_eq, calleeLookup, bodyReady,
          fun allowed =>
            CertiLean.Runtime.setsGuarded_of_declsGuarded (guarded allowed) _
              (declaration_eq ▸ List.mem_map_of_mem otherMem) _ callee.value⟩)
      notExtern nodup mem value lookup _ _ _ _ _ typed bound execution).readyCallRun

/--
**The members of a module with counted bodies and header-row calls refine under its closed calls
from callers with the counts, at a checked program, runtime interface and projection identifiers
(compiler IR → C refinement).**

Let `members` be inputs of C definitions whose programs and program certificates are those of
`input` (as for inputs of one evaluation), with distinct declaration names (`nodup`), none named by
a modeled extern (`notExtern`), `links` a list of extern names with Clight functions, each the
function of the table body of its name over an injective naming, the table body of a narrow
conversion `UInt8.toNat`, `UInt16.toNat` or `UInt32.toNat`, or the header's `lean_usize_to_nat` for
`USize.toNat` and its alias `USize.toBitVec`,
or the body of `lean_uint64_to_nat` for `UInt64.toNat` and its alias `UInt64.toBitVec`
(`Header.ExternLink`), and let every member have a
generated callee of its declaration over a checked program `program` assembled from the program
certificate of `input` (`checkedProgramInput`) and a runtime interface `runtime`, emitted in the
context of the function section of `input`, whose lowered function
`moduleLinkedFunctions members links` maps the member's name to, and whose body is
`CalleeBodyReadyAt … counted` at the projection identifiers `projectionIds`, for either value of
`counted`, for the module
`members.map Input.declaration`, the top-half primitives with the partial applications at the
arities of the module and the function map `moduleLinkedFunctions members links` (`callees`;
`Input.CalleeEntryReady.exists_countedCallee`). Then for every member `member` whose declaration has
the body `member.code` (`value`) and whose name the map sends to its Clight function (`lookup`),
that function refines the body under the closed calls of the module from every caller memory with
`CountsReady 0` (`ModuleEntryCountedRefinesAt` at headroom 0), stuck counts accepted:
`moduleEntryCountedRefinesWith_linked` at `globals := GlobalInfo.ofDecls (members.map
Input.declaration)`, where `ModuleEntryCountedRefinesWith` is `ModuleEntryCountedRefinesAt` by
definition.
-/
theorem moduleEntryCountedRefinesAt_linked {input : Input} {members : List Input}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {counted : Bool}
    (callees :
      ∀ member ∈ members,
        ∃ callee : GeneratedCallee program runtime,
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            CalleeBodyReadyAt input.programCertificate program runtime projectionIds
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (moduleLinkedFunctions members links) callee counted [] callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    {member : Input} (mem : member ∈ members)
    (value : member.declaration.value = .code member.code)
    (lookup : moduleLinkedFunctions members links member.declaration.name = some member.function)
    (guarded :
      counted = true →
        CertiLean.Runtime.declsGuarded true (members.map Input.declaration) = true :=
      by exact fun allowed => absurd allowed Bool.false_ne_true) :
    ModuleEntryCountedRefinesAt program runtime projectionIds (members.map Input.declaration)
      member.function member.declaration member.code 0 :=
  moduleEntryCountedRefinesWith_linked checkedProgramInput links linked callees notExtern nodup mem
    value lookup guarded

/--
**The members of a module with counted bodies and header-row calls refine under its closed calls
from callers with the counts (compiler IR → C refinement).**

`moduleEntryCountedRefinesAt_linked` at the program `input.program`, the runtime
`dispatcher input.program` and the projection identifiers `dispatcherIds`: for inputs `members` of
one evaluation with distinct declaration names, none named by a modeled extern, header-row and
conversion links `links` (`Header.ExternLink`), and a generated callee of each member over
`input.program` and `dispatcher input.program` whose body is `CalleeBodyReadyAt … counted` for the
module `members.map Input.declaration` and the function map `moduleLinkedFunctions members links`
(`callees`;
`Input.CalleeEntryReady.exists_countedCallee`), every member's Clight function refines its body
under the closed calls of the module from every caller memory with `CountsReady 0`
(`ModuleEntryCountedRefines` at headroom 0).
-/
theorem moduleEntryCountedRefines_linked {input : Input} {members : List Input}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {counted : Bool}
    (callees :
      ∀ member ∈ members,
        ∃ callee : GeneratedCallee input.program (dispatcher input.program),
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
              dispatcherIds (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (moduleLinkedFunctions members links) callee counted [] callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    {member : Input} (mem : member ∈ members)
    (value : member.declaration.value = .code member.code)
    (lookup : moduleLinkedFunctions members links member.declaration.name = some member.function)
    (guarded :
      counted = true →
        CertiLean.Runtime.declsGuarded true (members.map Input.declaration) = true :=
      by exact fun allowed => absurd allowed Bool.false_ne_true) :
    ModuleEntryCountedRefines input.program (members.map Input.declaration) member.function
      member.declaration member.code 0 :=
  moduleEntryCountedRefinesAt_linked rfl links linked callees notExtern nodup mem value lookup
    guarded

/--
**The members of a module with counted bodies refine under its closed calls from callers with the
counts (compiler IR → C refinement).**

`moduleEntryCountedRefines_linked` with no link: for inputs `members` of one evaluation with
distinct declaration names, none named by a modeled extern, each with a generated callee whose
body is `CalleeBodyReadyAt … counted` for the module `members.map Input.declaration` and the
function map `moduleFunctions members` (`callees`), every member's Clight function refines its body
under the closed calls of the module from every caller memory with `CountsReady 0`
(`ModuleEntryCountedRefines` at headroom 0).
-/
theorem moduleEntryCountedRefines {input : Input} {members : List Input} {counted : Bool}
    (callees :
      ∀ member ∈ members,
        ∃ callee : GeneratedCallee input.program (dispatcher input.program),
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleFunctions members member.declaration.name = some callee.lowered.function ∧
            CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
              dispatcherIds (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (moduleFunctions members) callee counted [] callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    {member : Input} (mem : member ∈ members)
    (value : member.declaration.value = .code member.code)
    (lookup : moduleFunctions members member.declaration.name = some member.function)
    (guarded :
      counted = true →
        CertiLean.Runtime.declsGuarded true (members.map Input.declaration) = true :=
      by exact fun allowed => absurd allowed Bool.false_ne_true) :
    ModuleEntryCountedRefines input.program (members.map Input.declaration) member.function
      member.declaration member.code 0 := by
  rw [← moduleLinkedFunctions_nil] at callees lookup
  exact moduleEntryCountedRefines_linked []
    (Header.externLinks_of_headerLinks Header.headerLinks_nil) callees notExtern nodup mem value
    lookup guarded

end Closing

end CertiLean.EndToEnd
