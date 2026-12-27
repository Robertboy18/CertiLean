/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Module

/-!
# The calls of a module into a certified module

Lean keeps no impure LCNF of imported modules, so a caller module `N` cannot close its calls of a
function `g` of another module `M` by running `g`'s body: the certificate that `certilean`
proves for `g` in `M` is the contract of those calls. This file states that contract as the
`CallsRefine` premise of the caller's body theorem (`lower_refines_of_callsRefine`), inside one
checked program:

* `Primitives.importModule P primitives` are the primitives of a caller of the module `P`: a call
  of a declaration of `P` with arguments of its parameter types runs its body under the closed
  calls of `P` (`typedCalls P` of `Primitives.closeCalls P`), every other call is a step of
  `primitives`;
* `ModuleCertified program P functions`: every declaration of `P` with a body that `functions`
  maps refines under the closed calls of `P` (`ModuleCallRefines`), what `certilean`
  proves for each declaration it certifies (`Input.CalleeEntryReady.moduleCertified`);
* `callsRefine_importModule`: from the certificates of `P`, when no top-half primitive answers a
  name that `functions` maps and the result types of `P` agree with the caller's typing context
  `Q` (`ResultTypesAgree`: `Q` names no declaration of `P` (`NamesDisjoint.resultTypesAgree`),
  or `Q = P` (`resultTypesAgree_self`)), the typed calls of `importModule P` refine over `functions` for
  `Q` (compiler IR → C refinement); `Input.CalleeEntryReady.callsRefine_importModule` is its case of one
  declaration certified on the line or validator route;
* `SignaturesAgree signatures P`: the signatures that the caller's recording keeps for the
  functions of other modules (`Recording.otherModuleDeclarations`) have the parameter and result
  types of the declarations of `P` with their names. Then a call that the caller makes with
  arguments of the types of its signature is a call of `importModule P` whenever it is a closed
  call of `P` (`SignaturesAgree.importModule_call`): the typing of the import removes no call of
  the caller.

Both certificates are over the runtime of the closed theorems `dispatcher program`, one fixed
interface, so the callee's runtime is the caller's. `callsRefine_importModule` holds in every
checked program in which the declarations of `P` are certified (`ModuleCertified`), the program of
a link included. The two C files of two modules are two checked programs, and the program in which
both run is their link. CompCert 3.18's `link_prog` links two programs exactly when they are
`Clight.ProgramInput.Linkable` (for programs whose composite environments build), and
`Clight.ProgramInput.linkInPlace?` is a link with CompCert's definition map but not CompCert's
order of definitions, so not its block numbering. CompCert does not link the C files of two Lean
modules, which both define the `static` variable `_G_initialized` of the module initializer
(`LinkCaller.not_linkable`, tests/CertiLeanTest/Certify/LinkCaller.lean).
Where an in-place link succeeds, its global environment keeps the symbols and internal functions
of the first program and resolves its declarations to the functions of the second
(`Global.ofProgram_linkInPlace_findSymbol`, `ofProgram_linkInPlace_findFunction`,
`ofProgram_linkInPlace_resolved`).

The certificates of the callee move into a link that keeps its blocks:

* `ClightCallRun.ofProgramExtension`: a `ClightCallRun` in the checked program `program` is one in
  `program.withInput input compositeTypes` (the checked program of `input`,
  `checkProgram_withInput`) whenever the global environment of `input` has the symbols and the
  functions of that of `program` at the same blocks and values (`Steps.ofProgramExtension`);
* `dispatcher_eq_of_composites_eq`: the dispatcher reads the program only through its composite
  environment, so the dispatcher of `program.withInput input compositeTypes` is that of `program`;
* `ModuleCertified.ofProgramExtension`, `ModuleCertified.ofLinkInPlace`: so `ModuleCertified`
  moves into such a program, and into the in-place link of the callee's program first with a
  program `second` that changes no definition of it (`Clight.linkEntry`) and adds no composite
  type. `callsRefine_importModule` then gives the contract of the calls into the callee in the
  program of the link, at its dispatcher (`LinkCaller.calleeFirst_callsRefine`, with the program
  of the caller's declaration of the callee as `second`).

The runs of the caller move into the in-place link with the caller's program first, renamed by an
injective `names` (the callee-first link numbers the caller's blocks after the callee's, and no
theorem moves a run to other blocks):

* `linkResolution`: the concrete model of the caller resolves into that link
  (`ClightSemantics.Model.Resolution`). Internal functions are renamed, and each external
  declaration to which `imports` assigns an internal function is that function
  (`Clight.Fundef.resolveImport`), given that each external call of the caller to it is a run of
  the function in the link with the trace of the call in one step and empty traces in the others
  (`realizes`, `ClightSemantics.Model.EventsEq`);
* `ClightCallRun.ofResolution`: a `ClightCallRun` of the caller moves along every resolution
  (`ClightSemantics.Steps.resolve`).

In the caller-first link the callee's blocks move, so the premise `realizes` of `linkResolution`
is a run of the callee at other blocks than in the callee's program, and no theorem here obtains
it from the callee's certificate there. `ImportRuntimeLayer.linkResolution`
(CertiLean/EndToEnd/Closing/Import.lean) proves it for the import runtime whose import calls run
the imported functions in the program of the link itself. In the caller's own checked program the
callee is an `EF_external` declaration, not an internal function
(`LinkCaller.tagIdentifier_not_internal`): the call nodes of the body validator (`CallTarget`,
`CallLetTarget`) ask for an internal function at the callee's identifier, and `dispatcher` steps an
external call only by a rule of the runtime layers it stacks (`externalCall_dispatcher_iff`), which
do not include the callee's contract. The link of two
Lean C files is refuted: `link_prog` rejects two programs that both define `_G_initialized` without
making it public (`Clight.ProgramInput.not_linkable_of_private`, `LinkCaller.not_linkable`).
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean.Compiler.LCNF

/-- The primitives of a caller of the module `P` over the primitives `primitives`: a call of a
declaration of `P` whose arguments have the parameter types of the declarations of `P` with its
name (`typedCalls P`) runs its body under the closed calls of `P` (`Primitives.closeCalls P`), and
every other call is a step of `primitives.call`; the partial applications are those of
`closeCalls P primitives`. -/
def Primitives.importModule (P : List (Decl .impure)) (primitives : Primitives) : Primitives :=
  { primitives.closeCalls P with
    call := CompCert.V318.Concrete.Runtime.typedCalls P (primitives.closeCalls P).call }

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.EmitC

/-- Arguments of the generated types of the parameters `parameters` have the generated types of
every parameter list `others` with the same types. -/
theorem ParametersTyped.of_types_eq {parameters others : List (Param .impure)}
    {arguments : List CertiLean.Runtime.Value} (typed : ParametersTyped parameters arguments)
    (same : parameters.map Param.type = others.map Param.type) :
    ParametersTyped others arguments := by
  induction typed generalizing others with
  | nil =>
      cases others with
      | nil => exact .nil
      | cons _ _ => cases same
  | cons head _ tail =>
      cases others with
      | nil => cases same
      | cons other others =>
          simp only [List.map_cons, List.cons.injEq] at same
          exact .cons (same.1 ▸ head) (tail same.2)

/-- A constructor call of the layer over `program` is one of the layer over every checked program
with the composite environment of `program`: the layer reads the program only through its
composite environment. -/
theorem ConstructorRuntimeLayer.Call.of_composites_eq {base : Interface}
    {program program' : CheckedProgram} {ids : ProjectionHeaderClight.Identifiers}
    (composites : program.composites = program'.composites) {external : Clight.ExternalFunction}
    {arguments : List Value} {memory finalMemory : Memory.State} {trace : base.Trace}
    {result : Value}
    (call :
      ConstructorRuntimeLayer.Call base program ids external arguments memory trace result
        finalMemory) :
    ConstructorRuntimeLayer.Call base program' ids external arguments memory trace result
      finalMemory := by
  cases call with
  | allocation tagFit objectFieldsFit scalarBytesFit external_eq arguments_eq trace_eq result_eq
      transition =>
      exact .allocation tagFit objectFieldsFit scalarBytesFit external_eq arguments_eq trace_eq
        result_eq transition
  | setter indexFit external_eq arguments_eq trace_eq result_eq assignment =>
      exact .setter indexFit external_eq arguments_eq trace_eq result_eq
        (composites ▸ assignment)

/-- The constructor layer over `program` is the layer over every checked program with the
composite environment of `program`. -/
theorem ConstructorRuntimeLayer.extend_eq_of_composites_eq (base : Interface)
    {program program' : CheckedProgram} (ids : ProjectionHeaderClight.Identifiers)
    (composites : program.composites = program'.composites) :
    ConstructorRuntimeLayer.extend base program ids =
      ConstructorRuntimeLayer.extend base program' ids := by
  have calls : ConstructorRuntimeLayer.Call base program ids =
      ConstructorRuntimeLayer.Call base program' ids := by
    funext external arguments memory trace result finalMemory
    exact propext ⟨(·.of_composites_eq composites), (·.of_composites_eq composites.symm)⟩
  unfold ConstructorRuntimeLayer.extend
  rw [calls]

/-- A scalar-setter call of the layer over `program` is one of the layer over every checked
program with the composite environment of `program`: the layer reads the program only through its
composite environment. -/
theorem ScalarSetRuntimeLayer.Call.of_composites_eq {base : Interface}
    {program program' : CheckedProgram} (composites : program.composites = program'.composites)
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (call :
      ScalarSetRuntimeLayer.Call base program external arguments memory trace result
        finalMemory) :
    ScalarSetRuntimeLayer.Call base program' external arguments memory trace result
      finalMemory := by
  cases call with
  | scalar type offsetFit external_eq arguments_eq trace_eq result_eq assignment =>
      exact .scalar type offsetFit external_eq arguments_eq trace_eq result_eq
        (composites ▸ assignment)
  | usize indexFit external_eq arguments_eq trace_eq result_eq assignment =>
      exact .usize indexFit external_eq arguments_eq trace_eq result_eq (composites ▸ assignment)
  | setTag tagFit external_eq arguments_eq trace_eq result_eq assignment =>
      exact .setTag tagFit external_eq arguments_eq trace_eq result_eq (composites ▸ assignment)

/-- The scalar-setter layer over `program` is the layer over every checked program with the
composite environment of `program`. -/
theorem ScalarSetRuntimeLayer.extend_eq_of_composites_eq (base : Interface)
    {program program' : CheckedProgram} (composites : program.composites = program'.composites) :
    ScalarSetRuntimeLayer.extend base program = ScalarSetRuntimeLayer.extend base program' := by
  have calls : ScalarSetRuntimeLayer.Call base program =
      ScalarSetRuntimeLayer.Call base program' := by
    funext external arguments memory trace result finalMemory
    exact propext ⟨(·.of_composites_eq composites), (·.of_composites_eq composites.symm)⟩
  unfold ScalarSetRuntimeLayer.extend
  rw [calls]

/-- For fixed projection identifiers, the data runtime reads only the composite environment. -/
theorem dataRuntime_eq_of_composites_eq (base : Interface) (ids : ProjectionHeaderClight.Identifiers)
    {program program' : CheckedProgram} (composites : program.composites = program'.composites) :
    DataRuntime base program ids = DataRuntime base program' ids := by
  unfold DataRuntime
  rw [ConstructorRuntimeLayer.extend_eq_of_composites_eq _ _ composites,
    ScalarSetRuntimeLayer.extend_eq_of_composites_eq _ composites]

/-- Values fixed by the casts of the concrete model of `program.withInput input compositeTypes`
over `base.withExternalCall externalCall` are fixed by those of the concrete model of `program`
over `base`: the two models cast alike. -/
theorem ArgumentsCasted.of_withInput {program : CheckedProgram} {base : Interface}
    {input : Clight.ProgramInput}
    {compositeTypes : input.compositeTypes = program.input.compositeTypes}
    {externalCall :
      Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
        Memory.State → Prop}
    {memory : Memory.State} {types : List Clight.CType} {values : List Value}
    (casted :
      ArgumentsCasted (program.withInput input compositeTypes)
        (base.withExternalCall externalCall) memory types values) :
    ArgumentsCasted program base memory types values := by
  induction casted with
  | nil => exact .nil
  | cons cast _ inductionHypothesis => exact .cons cast inductionHypothesis

/--
**A call run of a program is one of every program extension.** A `ClightCallRun` of `function`
in the concrete model of `program` over `base` is one in the concrete model of
`program.withInput input compositeTypes` over `base.withExternalCall externalCall` when the global
environment of `input` has the symbols and the functions of that of the input of `program`, each
at the same block and value, and `externalCall` contains the external calls of `base`
(`Steps.ofProgramExtension`).
-/
theorem ClightCallRun.ofProgramExtension {program : CheckedProgram} {base : Interface}
    {input : Clight.ProgramInput}
    {compositeTypes : input.compositeTypes = program.input.compositeTypes}
    {externalCall :
      Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
        Memory.State → Prop}
    (symbols :
      ∀ {identifier block}, (Global.ofProgram program.input).findSymbol identifier = some block →
        (Global.ofProgram input).findSymbol identifier = some block)
    (functions :
      ∀ {value function},
        (Global.ofProgram program.input).findFunction value = some function →
          (Global.ofProgram input).findFunction value = some function)
    (includes :
      ∀ {external arguments memory trace result memory'},
        base.externalCall external arguments memory trace result memory' →
          externalCall external arguments memory trace result memory')
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (run :
      ClightCallRun program base projectionIds function resultTyped arguments state finalState
        result) :
    ClightCallRun (program.withInput input compositeTypes) (base.withExternalCall externalCall)
      projectionIds function resultTyped arguments state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary related valid argumentsRelated casted
  let globals := clightGlobals program base input externalCall
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, rest⟩ :=
    run reserved allocation memory argumentValues caller callerLocals callerTemps
      (continuation.restrict globals) temporary related valid argumentsRelated casted.of_withInput
  refine ⟨resultValue, finalMemory, finalAllocation, traces, ?_, rest⟩
  have moved :=
    Steps.ofProgramExtension (compositeTypes := compositeTypes) symbols functions includes steps
  rw [← ClightSemantics.Continuation.withGlobals_restrict (globals := globals) continuation]
  exact moved


/--
**The resolution of a program into its link.** The concrete model of `program` over `base`
resolves into the global environment of `linked`, the in-place link of
`program.input.rename names` with `second` (`Clight.ProgramInput.linkInPlace?`), over the external
calls `externalCall` (`ClightSemantics.Model.Resolution`): each internal function is renamed by
`names`, and each external function to which `imports` assigns an internal function is that
function (`Clight.Fundef.resolveImport`). It holds for an injective `names` that fixes the
parameters and local variables of each internal function of the program (as `clightRenaming`),
external calls `externalCall` that contain those of `base`, and imports such that

* the link with the definitions of `second` (`Clight.linkEntry`) of each external declaration of
  the program, under its new name, is the definition of its resolution (`imported`);
* each imported internal function has the type of the declaration that it resolves (`typed`, as
  `Clight.GlobDef.DeclaresFunction` states);
* each external call of `base` to a function that `imports` assigns is a run of the assigned
  function in the checked program of `linked` over `externalCall`, from its call with the
  continuation `stop` to the return of the result in the final memory of the call, whose step
  traces are the trace of the call and empty traces (`realizes`,
  `ClightSemantics.Model.EventsEq`).
-/
def linkResolution (program : CheckedProgram) (base : Interface)
    {names : Clight.Ident → Clight.Ident}
    (injective : ∀ {left right}, names left = names right → left = right)
    (fixes : ∀ identifier function,
      (identifier, .function (.internal function)) ∈ program.input.definitions →
        function.FixesLocals names)
    {second linked : Clight.ProgramInput}
    (link : (program.input.rename names).linkInPlace? second = some linked)
    (compositeTypes : linked.compositeTypes = program.input.compositeTypes)
    {externalCall :
      Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
        Memory.State → Prop}
    (includes :
      ∀ {external arguments memory trace result memory'},
        base.externalCall external arguments memory trace result memory' →
          externalCall external arguments memory trace result memory')
    (imports : Clight.Fundef → Option Clight.Function)
    (imported : ∀ identifier external arguments result callingConvention,
      (identifier, .function (.external external arguments result callingConvention)) ∈
          program.input.definitions →
        (Clight.linkEntry second.definitions (names identifier,
            .function (.external external arguments result callingConvention))).2 =
          .function ((Clight.Fundef.external external arguments result
            callingConvention).resolveImport imports))
    (typed : ∀ {function definition}, imports function = some definition →
      ClightSemantics.fundefType (.internal definition) = ClightSemantics.fundefType function)
    (realizes : ∀ {external argumentTypes resultType convention definition arguments memory trace
        result memory'},
      imports (.external external argumentTypes resultType convention) = some definition →
      base.externalCall external arguments memory trace result memory' →
      ∃ traces, ClightSemantics.Steps
        (clightModel (program.withInput linked compositeTypes) (base.withExternalCall externalCall))
        (Laws.Clight1FunctionEntry (program.withInput linked compositeTypes)
          (base.withExternalCall externalCall))
        (.calling (.internal definition) arguments .stop memory) traces
        (.returning result .stop memory') ∧
      (clightModel program base).EventsEq [trace] traces) :
    (clightModel program base).Resolution (clightGlobals program base linked externalCall)
      (Laws.Clight1FunctionEntry program base)
      (Laws.Clight1FunctionEntry (program.withInput linked compositeTypes)
        (base.withExternalCall externalCall)) where
  names := names
  Renamable := Clight.Function.FixesLocals names
  symbols found := Global.ofProgram_linkInPlace_findSymbol link
    ((Global.ofProgram_rename_findSymbol injective _ _).trans found)
  resolve function := (function.rename names).resolveImport imports
  functions found := Global.ofProgram_linkInPlace_findFunction_of_linkEntry link
    (resolve := Clight.Fundef.resolveImport imports) (fun identifier function member => by
      obtain ⟨⟨original, definition⟩, originalMember, named⟩ := List.mem_map.mp member
      simp only [Prod.mk.injEq] at named
      obtain ⟨rfl, renamed⟩ := named
      cases definition with
      | «variable» _ => cases renamed
      | function function' =>
          cases renamed
          cases function' with
          | internal _ =>
              rw [Clight.linkEntry_of_link?_getD (Clight.GlobDef.link?_getD_of_isInternal rfl)]
              rfl
          | external _ _ _ _ => exact imported _ _ _ _ _ originalMember)
    ((Global.ofProgram_rename_findFunction injective _ _).trans (congrArg (Option.map _) found))
  resolve_internal _ := rfl
  resolve_external external arguments result callingConvention := by
    rcases Clight.Fundef.resolveImport_external imports external arguments result
        callingConvention with ⟨-, kept⟩ | ⟨function, -, internal⟩
    · exact .inl kept
    · exact .inr ⟨function, internal⟩
  resolve_type function := by
    cases function with
    | internal _ => rfl
    | external external arguments result callingConvention =>
        rcases Clight.Fundef.resolveImport_external imports external arguments result
            callingConvention with ⟨-, kept⟩ | ⟨function, assigned, internal⟩
        · exact congrArg ClightSemantics.fundefType kept
        · exact (congrArg ClightSemantics.fundefType internal).trans (typed assigned)
  renamable found := by
    obtain ⟨identifier, member⟩ := Global.ofProgram_findFunction_mem found
    exact fixes identifier _ member
  includes call := includes call
  realizes resolved call := fun isCall => by
    rcases Clight.Fundef.resolveImport_external imports _ _ _ _ with
      ⟨-, kept⟩ | ⟨function, assigned, internal⟩
    · exact nomatch kept.symm.trans resolved
    · obtain rfl := Clight.Fundef.internal.inj (internal.symm.trans resolved)
      obtain ⟨traces, run, same⟩ := realizes assigned call
      exact ⟨traces, run.rebase isCall, same⟩
  entry _ entered := Laws.Clight1FunctionEntry.rename names entered
  entryFixes fixesLocals entered := Laws.Clight1FunctionEntry.fixes injective fixesLocals entered

/--
**A call run moves under a resolution.** A `ClightCallRunBetween pre post` of `function` in the
concrete model of `program` over `base` is one of the function renamed by `resolved.names` in
`program.withInput input compositeTypes` over `base.withExternalCall externalCall`, for every
resolution `resolved` of the concrete model into the global environment of `input` and the
external calls `externalCall` (`ClightSemantics.Model.Resolution`, such as `linkResolution`)
under which `function` is renamable: the run returns to `stop`
(`ClightSemantics.Steps.returning_of_callReturn`), its resolution returns to `stop` in the
extension (`ClightSemantics.Steps.resolve`), in which each external call that the resolution makes
internal is the run of `Model.Resolution.realizes`, and it returns from there to every caller frame
(`ClightSemantics.Steps.callReturn`). The allocations and memories witnessing `pre` and `post`
are unchanged by this transport.
-/
theorem ClightCallRunBetween.ofResolution {program : CheckedProgram} {base : Interface}
    {input : Clight.ProgramInput}
    {compositeTypes : input.compositeTypes = program.input.compositeTypes}
    {externalCall :
      Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
        Memory.State → Prop}
    (resolved :
      (clightModel program base).Resolution (clightGlobals program base input externalCall)
        (Laws.Clight1FunctionEntry program base)
        (Laws.Clight1FunctionEntry (program.withInput input compositeTypes)
          (base.withExternalCall externalCall)))
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    {pre post : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (renamable : resolved.Renamable function)
    (run :
      ClightCallRunBetween pre post program base projectionIds function resultTyped arguments
        state finalState result) :
    ClightCallRunBetween pre post (program.withInput input compositeTypes)
      (base.withExternalCall externalCall) projectionIds (function.rename resolved.names)
      resultTyped arguments state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary related entry valid argumentsRelated casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, rest⟩ :=
    run reserved allocation memory argumentValues function
      (ClightSemantics.emptyLocalEnvironment _) (fun _ => none) .stop .one related entry valid
      argumentsRelated casted.of_withInput
  obtain ⟨before, returned⟩ := steps.returning_of_callReturn
  have fixes : ClightSemantics.State.Fixes resolved.names resolved.Renamable
      (.calling (.internal function) argumentValues .stop memory :
        ClightSemantics.State (clightModel program base)) :=
    ⟨fun _ internal => by cases internal; exact renamable, trivial⟩
  obtain ⟨traces', moved, -, -, -⟩ :=
    ClightSemantics.Steps.resolve resolved fixes trivial returned
  have moved' : ClightSemantics.Steps
      (clightModel (program.withInput input compositeTypes) (base.withExternalCall externalCall))
      (Laws.Clight1FunctionEntry (program.withInput input compositeTypes)
        (base.withExternalCall externalCall))
      (.calling (.internal (function.rename resolved.names)) argumentValues .stop memory) traces'
      (.returning resultValue .stop finalMemory) := by
    rw [← resolved.resolve_internal]
    exact moved
  exact ⟨resultValue, finalMemory, finalAllocation, _,
    moved'.callReturn (some temporary) caller callerLocals callerTemps continuation, rest⟩

/-- Transport an unconditional call run along the same resolution. -/
theorem ClightCallRun.ofResolution {program : CheckedProgram} {base : Interface}
    {input : Clight.ProgramInput}
    {compositeTypes : input.compositeTypes = program.input.compositeTypes}
    {externalCall :
      Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value → Memory.State → Prop}
    (resolved :
      (clightModel program base).Resolution (clightGlobals program base input externalCall)
        (Laws.Clight1FunctionEntry program base)
        (Laws.Clight1FunctionEntry (program.withInput input compositeTypes)
          (base.withExternalCall externalCall)))
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (renamable : resolved.Renamable function)
    (run : ClightCallRun program base projectionIds function resultTyped arguments state
      finalState result) :
    ClightCallRun (program.withInput input compositeTypes) (base.withExternalCall externalCall)
      projectionIds (function.rename resolved.names) resultTyped arguments state finalState result := by
  have unconditional := run.when (good := fun _ _ => True) (by intros; trivial)
  unfold ClightCallRunWhen ClightCallRunAt at unconditional
  have moved := ClightCallRunBetween.ofResolution resolved renamable unconditional
  intro reserved allocation memory values caller locals temps continuation temporary related valid
    args casted
  obtain ⟨answer, final, later, traces, steps, extendsWorld, frame, states, _, value, typed⟩ :=
    moved reserved allocation memory values caller locals temps continuation temporary related
      trivial valid args casted
  exact ⟨answer, final, later, traces, steps, extendsWorld, frame, states, value, typed⟩

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- No declaration of `P` has the name of a declaration of `Q`. -/
def NamesDisjoint (P Q : List (Decl .impure)) : Prop :=
  ∀ d ∈ P, ∀ e ∈ Q, d.name ≠ e.name

/-- `ResultTypesAgree P Q`: a value of the generated type of the result type of a declaration of
`P` has the result type of the declarations of `Q` with its name (`ModuleResultTyped Q`). It holds
when no declaration of `Q` is named like one of `P` (`NamesDisjoint.resultTypesAgree`) and at
`Q = P` (`resultTypesAgree_self`). -/
def ResultTypesAgree (P Q : List (Decl .impure)) : Prop :=
  ∀ d ∈ P, ∀ result, GeneratedValueType result d.type → ModuleResultTyped Q d.name result

/-- With no declaration of `Q` named like one of `P`, the result types agree: `ModuleResultTyped
Q` asks nothing at the names of `P`. -/
theorem NamesDisjoint.resultTypesAgree {P Q : List (Decl .impure)}
    (disjoint : NamesDisjoint P Q) : ResultTypesAgree P Q :=
  fun d member _ _ ⟨e, eMember, named⟩ => absurd named.symm (disjoint d member e eMember)

/-- The result types of `P` agree with themselves. -/
theorem resultTypesAgree_self (P : List (Decl .impure)) : ResultTypesAgree P P :=
  fun d member _ typed _ => ⟨d, member, rfl, typed⟩

/-- The signatures `signatures` have the parameter types and the result type of every declaration
of `P` with their name. -/
def SignaturesAgree (signatures : List (Signature .impure)) (P : List (Decl .impure)) : Prop :=
  ∀ signature ∈ signatures, ∀ d ∈ P, signature.name = d.name →
    signature.params.toList.map Param.type = d.params.toList.map Param.type ∧
      signature.type = d.type

/-- The certificates of the module `P` in the checked program `program` at the function map
`functions`: every declaration of `P` with the body `code` that `functions` maps to `function`
refines under the closed calls of `P` (`ModuleCallRefines`). -/
def ModuleCertified (program : CheckedProgram) (P : List (Decl .impure))
    (functions : Name → Option Clight.Function) : Prop :=
  ∀ d ∈ P, ∀ code, d.value = .code code → ∀ function, functions d.name = some function →
    ModuleCallRefines program P function d code

/--
**The certificates of a module are the contract of the calls into it (compiler IR → C refinement).**

Let every declaration of the module `P` that `functions` maps refine under the closed calls of
`P` in the checked program `program` (`ModuleCertified`), no call of the top-half primitives
answer a name that `functions` maps (`notPrimitive`), and the result types of `P` agree with the
typing context `Q` (`ResultTypesAgree`: `Q` names no declaration of `P`, or `Q = P`). Then the typed calls of the primitives
of a caller of `P` (`Primitives.importModule P`) refine over `functions` for `Q`
(`CallsRefine`, at the runtime `dispatcher program` and the identifiers `dispatcherIds`): a call
of a declaration `d` of `P` with arguments of its parameter types runs its body, and the function
that `functions` maps `d`'s name to has a `ClightCallRun` from the caller's state to the state
the body returns to, with the caller's local reads kept.
-/
theorem callsRefine_importModule {program : CheckedProgram} {P Q : List (Decl .impure)}
    {functions : Name → Option Clight.Function} (certified : ModuleCertified program P functions)
    (nonvoid : ∀ d ∈ P, d.params.toList.all (fun parameter => !parameter.type.isVoid) = true)
    (notPrimitive :
      ∀ name arguments state finalState result,
        Source.Model.prims.call name arguments state finalState result → functions name = none)
    (agree : ResultTypesAgree P Q) :
    CallsRefine program (dispatcher program) dispatcherIds Q functions
      (Source.Model.prims.importModule P).call := by
  rintro name arguments state finalState result ⟨-, typed, closed⟩ function mapped
  rcases Source.closedCall_cases closed with
    primitive | ⟨d, member, rfl, body, value, entryState, bodyState, bound, execution, rfl⟩
  · rw [notPrimitive name arguments state finalState result primitive] at mapped
    cases mapped
  · refine ⟨fun _ => rfl, ?_⟩
    have run :=
      (certified d member body value function mapped).allArguments (nonvoid d member) arguments
        state entryState result bodyState (typed d member rfl)
        ((Source.bindParams_withCall
          (rt := CertiLean.Runtime.model
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
          (Source.Model.prims.closeCalls P).call _ _ _).trans bound)
        execution
    exact run.mono (agree d member _)

/-- **The dispatcher reads a program only through its composite environment**: the dispatcher of
`program` is the dispatcher of every checked program with the composite environment of
`program`, whose constructor and scalar-setter layers are those of `program`
(`ConstructorRuntimeLayer.extend_eq_of_composites_eq`,
`ScalarSetRuntimeLayer.extend_eq_of_composites_eq`). -/
theorem dispatcher_eq_of_composites_eq {program program' : CheckedProgram}
    (composites : program.composites = program'.composites) :
    dispatcher program = dispatcher program' :=
  dataRuntime_eq_of_composites_eq _ _ composites

/--
**The certificates of a module move into every program extension (compiler IR → C refinement).** When every
declaration of `P` that `functions` maps refines under the closed calls of `P` in the checked
program `program` (`ModuleCertified`), and the global environment of `input` has the symbols and
the functions of that of the input of `program`, each at the same block and value, the
declarations refine so in `program.withInput input compositeTypes`, the checked program of `input`
(`checkProgram_withInput`), whose dispatcher is that of `program`
(`dispatcher_eq_of_composites_eq`): each `ClightCallRun` moves (`ClightCallRun.ofProgramExtension`).
-/
theorem ModuleCertified.ofProgramExtension {program : CheckedProgram}
    {input : Clight.ProgramInput}
    {compositeTypes : input.compositeTypes = program.input.compositeTypes}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    (symbols :
      ∀ {identifier block}, (Global.ofProgram program.input).findSymbol identifier = some block →
        (Global.ofProgram input).findSymbol identifier = some block)
    (found :
      ∀ {value function},
        (Global.ofProgram program.input).findFunction value = some function →
          (Global.ofProgram input).findFunction value = some function)
    (certified : ModuleCertified program P functions) :
    ModuleCertified (program.withInput input compositeTypes) P functions := by
  intro d member code value function mapped arguments state entryState result bodyState typed
    bound execution
  have run := (certified d member code value function mapped arguments state entryState result
    bodyState typed bound execution).ofProgramExtension (compositeTypes := compositeTypes)
      (externalCall := (dispatcher program).externalCall) symbols found fun call => call
  rwa [show (dispatcher program).withExternalCall (dispatcher program).externalCall =
      dispatcher (program.withInput input compositeTypes) from
    dispatcher_eq_of_composites_eq rfl] at run

/--
**The certificates of a module move into its in-place link (compiler IR → C refinement).** When the in-place
link of the input of `program` with `second` is `linked`, every definition of the input of
`program` is its own link with the definitions of `second` (`Clight.linkEntry`: `second` defines
no internal function that the input of `program` declares), and `linked` has the composite types
of the input of `program`, every declaration of `P` that refines in `program`
(`ModuleCertified`) refines in `program.withInput linked compositeTypes`, the checked program of
`linked` (`checkProgram_withInput`): the global environment of `linked` keeps the symbols and the
functions of that of `program` (`Global.ofProgram_linkInPlace_findSymbol`,
`Global.ofProgram_linkInPlace_findFunction_of_linkEntry_eq`).
-/
theorem ModuleCertified.ofLinkInPlace {program : CheckedProgram}
    {second linked : Clight.ProgramInput} (link : program.input.linkInPlace? second = some linked)
    (unchanged :
      ∀ entry ∈ program.input.definitions, Clight.linkEntry second.definitions entry = entry)
    (compositeTypes : linked.compositeTypes = program.input.compositeTypes)
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    (certified : ModuleCertified program P functions) :
    ModuleCertified (program.withInput linked compositeTypes) P functions :=
  certified.ofProgramExtension (Global.ofProgram_linkInPlace_findSymbol link)
    (Global.ofProgram_linkInPlace_findFunction_of_linkEntry_eq link unchanged)

namespace SignaturesAgree

variable {signatures : List (Signature .impure)} {P : List (Decl .impure)}

/-- Under `SignaturesAgree signatures P`, a closed call of `P` of the name of a signature of
`signatures` whose arguments have the types of its parameters is a call of the primitives of a
caller of `P` (`Primitives.importModule P`), over every primitive set. -/
theorem importModule_call (agree : SignaturesAgree signatures P)
    {primitives : CertiLean.Runtime.Primitives} {signature : Signature .impure}
    (mem : signature ∈ signatures) {arguments : List CertiLean.Runtime.Value}
    (typed : ParametersTyped signature.params.toList arguments)
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call : (primitives.closeCalls P).call signature.name arguments state finalState result) :
    (primitives.importModule P).call signature.name arguments state finalState result :=
  ⟨fun d member named => typed.of_types_eq (agree signature mem d member named.symm).1, call⟩

end SignaturesAgree

namespace Closing.Input

variable {input : Input}

/-- The `CallRefines` of an input whose `CalleeEntryReady` holds, as `certilean` states it
on the line and validator routes, is the certificate of the module of its declaration alone at
its function map (`ModuleCertified`). -/
theorem CalleeEntryReady.moduleCertified (ready : input.CalleeEntryReady)
    (refines : CallRefines input.program input.function input.declaration input.code) :
    ModuleCertified input.program [input.declaration] input.functions := by
  intro d member code value function mapped
  rw [List.mem_singleton] at member
  subst member
  obtain rfl : input.code = code := DeclValue.code.inj (ready.value.symm.trans value)
  obtain rfl : input.function = function :=
    Option.some.inj ((ite_eq_left rfl : input.functions input.declaration.name = _).symm.trans
      mapped)
  exact refines

/--
**The certificate of a declaration is the contract of the calls into it (compiler IR → C refinement).**

For an input whose `CalleeEntryReady` holds and whose function refines its body as
`certilean` states it on the line and validator routes (`CallRefines`), and a typing
context `Q` with which the result type of the declaration agrees (`ResultTypesAgree`: `Q` names
no declaration like the input's, or `Q = [input.declaration]`), the typed calls of the
primitives of a caller of the declaration (`Primitives.importModule [input.declaration]`) refine
over `input.functions` for `Q` (`callsRefine_importModule`): the declaration is no modeled
extern, so no top-half primitive answers its name.
-/
theorem CalleeEntryReady.callsRefine_importModule (ready : input.CalleeEntryReady)
    (refines : CallRefines input.program input.function input.declaration input.code)
    (nonvoid : input.declaration.params.toList.all (fun parameter => !parameter.type.isVoid) = true)
    {Q : List (Decl .impure)} (agree : ResultTypesAgree [input.declaration] Q) :
    CallsRefine input.program (dispatcher input.program) dispatcherIds Q input.functions
      (Source.Model.prims.importModule [input.declaration]).call :=
  EndToEnd.callsRefine_importModule (ready.moduleCertified refines)
    (List.forall_mem_singleton.2 nonvoid)
    (fun name _ _ _ _ primitive =>
      ite_eq_right fun same : name = input.declaration.name =>
        ready.notExtern (same ▸ Source.Model.Prim.mem_primNames primitive))
    agree

end Closing.Input

end CertiLean.EndToEnd
