/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Object
public import CertiLean.Simulation.Concrete.Body.Callee
public import CertiLean.Simulation.Concrete.Call.ExternLink

/-!
# The validator route of the closing theorem

The closing theorem `Closing.Input.refines` takes parameters of the scalar rows only
(`ParameterReady`). This module certifies the generated function of a recorded declaration
whose parameters are scalars of those rows or objects of any object type (`obj`, `tobj`,
`tagged`, and the erased type `◾` of type parameters and proofs), through the module theorem of
the call simulation (`bodiesRefine_of_moduleCallees`).

* `Closing.Input.calleeCheck input` is a `Bool` computed from the input. It holds when the
  declaration is an active code declaration whose C definition unpacks no parameter, its body is
  a straight-line body or a body with `cases` blocks on bytes (`Fragment.casesLine`) after
  increments and `let`s of field projections, of `UInt32` unboxes, of partial applications, of
  constructors and of boxes of scalars (`ProjectedLineReady`, stated in `EndToEnd.Closing.Object`)
  that passes `lexicalCheck` from the parameters and whose boxes read bound locals
  (`boxesCheck`), each parameter is lowered to the C parameter of its position
  as a scalar of its row or as a `lean_object *` local of its own type (`CalleeParameterReady`),
  the body is emitted and lowered, the C names are distinct, and the declaration is not named by
  a modeled extern (`externNameCheck`).
  `of_calleeCheck` turns it into `Closing.Input.CalleeReady`.
* `Closing.Input.CalleeReady.callee ready program runtime` is the `GeneratedCallee` of the
  declaration: its base context, emitter context, declaration, body and lowered function are those
  of the input, so that the kernel evaluates the body validator (`BodyModule.validate`) on it.
* `Closing.Input.CalleeReady.bodiesRefine`: from a certificate of the body over the callee
  (`CalleeBodyReady`, the conclusion of `BodyModule.validate_sound`), the declaration alone is a
  module whose body refines (`BodiesRefine`) at the function `input.functions`, the Clight
  function of the declaration at its name.
* `Closing.Input.BodyReady input runtime projectionIds functions callee` is the premise of the
  refinement theorems below: `CalleeBodyReady` of the body as the module `[input.declaration]`
  for the top-half primitives with the partial applications at the arities of the declaration.
* `Closing.Input.CalleeReady.callRefines`: at the runtime of the closed theorems
  (`EndToEnd.dispatcher`), with the top-half primitives, the Clight function refines the body
  with the calls of the declaration closed (`EndToEnd.CallRefines`, compiler IR → C refinement).
* `Closing.Input.CalleeEntryReady.callRefines_linked_at`: in every runtime interface and at every
  projection identifiers at which the body is certified, from a certificate over the function of
  the declaration linked with functions of `lean.h` that are the functions of their table bodies
  (`Closing.Input.linkedFunctions`, `Header.ExternLink`), the Clight function refines the body
  with the calls of the declaration closed there (`EndToEnd.ModuleCallRefinesAt`); the calls of
  the linked names refine by `Header.callsRefine_externLinks`.
  `Closing.Input.CalleeEntryReady.callRefines_linked` is its instance at `EndToEnd.dispatcher`
  (`EndToEnd.ModuleCallRefines` is `ModuleCallRefinesAt` there), and
  `Closing.Input.CalleeReady.callRefines_linked` is that for an input whose `calleeCheck` holds.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.EmitC

/-- Arguments typed by a list of parameters are one per parameter. -/
theorem ParametersTyped.length_eq :
    ∀ {parameters : List (Param .impure)} {arguments : List Runtime.Value},
      ParametersTyped parameters arguments → parameters.length = arguments.length
  | _, _, .nil => rfl
  | _, _, .cons _ tail => congrArg (· + 1) tail.length_eq

/--
A run of a Clight function with one parameter per parameter of `parameters` from typed arguments
is its run from their non-void entries (`nonvoidEntries`): with as many C parameters as source
parameters, the casted argument values make every parameter non-void.
-/
theorem ClightCallRun.nonvoid {program : CheckedProgram} {runtime : Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop} {parameters : List (Param .impure)}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (typed : ParametersTyped parameters arguments)
    (length : parameters.length = function.parameters.length)
    (run : ClightCallRun program runtime projectionIds function resultTyped arguments state
      finalState result) :
    ClightCallRun program runtime projectionIds function resultTyped
      (nonvoidEntries parameters arguments) state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation valid related casted
  have filtered : (parameters.filter fun parameter => !parameter.type.isVoid).length =
      parameters.length := by
    rw [← length_nonvoidEntries typed.length_eq, related.length_eq, ← casted.length_eq,
      List.length_map, length]
  have nonvoid : ∀ parameter ∈ parameters, parameter.type.isVoid = false := fun parameter member =>
    by simpa using List.length_filter_eq_length_iff.1 filtered parameter member
  rw [nonvoidEntries_of_nonvoid nonvoid] at related
  exact run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation valid related casted

end CertiLean.CompCert.V318.Concrete.Runtime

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
The Clight function `function` of the checked program `program` refines the impure LCNF body
`code` of the declaration `declaration` under the closed calls of the module `P`, in the runtime
interface `runtime` at the projection identifiers `projectionIds`: in the model of the top-half
primitives whose calls of the declarations of `P` run their bodies (`Primitives.closeCalls P`),
every terminating run of `code` entered with arguments of the parameter types of `declaration`,
bound in the frame `Source.Model.enter state`, to `result` in `bodyState` is a `ClightCallRun` of
`function` in `clightModel program runtime`, at `projectionIds`, from the arguments of the
non-void parameters (`nonvoidEntries`, the arguments of the C definition, which has no void
parameter) and `state` to `Source.Model.leave state bodyState` with `result`, which has the
generated type of the result type of `declaration`.
-/
def ModuleCallRefinesAt (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls P)) .empty entryState code
        (.returned result bodyState) →
    ClightCallRun program runtime projectionIds function
      (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
      state (Source.Model.leave state bodyState) result

/--
`ModuleCallRefinesAt` of a declaration without a void parameter is a `ClightCallRun` from the
arguments of all of its parameters: there `nonvoidEntries` keeps every argument.
-/
theorem ModuleCallRefinesAt.allArguments {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : ModuleCallRefinesAt program runtime projectionIds P function declaration code)
    (nonvoid : declaration.params.toList.all (fun parameter => !parameter.type.isVoid) = true) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped declaration.params.toList arguments →
      bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls P))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls P)) .empty entryState code
          (.returned result bodyState) →
      ClightCallRun program runtime projectionIds function
        (GeneratedValueType · declaration.type) arguments state
        (Source.Model.leave state bodyState) result := by
  intro arguments state entryState result bodyState typed bound execution
  have run := refines arguments state entryState result bodyState typed bound execution
  rwa [nonvoidEntries_of_nonvoid fun parameter member => by
    simpa using List.all_eq_true.1 nonvoid parameter member] at run

/--
The Clight function `function` of the checked program `program` refines the impure LCNF body
`code` of the declaration `declaration` under the closed calls of the module `P`
(`ModuleCallRefinesAt`) in the runtime interface `dispatcher program` of the closed theorems, at
the projection identifiers `dispatcherIds`: in the model of the top-half primitives whose calls of
the declarations of `P` run their bodies (`Primitives.closeCalls P`), every terminating run of
`code` entered with arguments of the parameter types of `declaration`, bound in the frame
`Source.Model.enter state`, to `result` in `bodyState` is a `ClightCallRun` of `function` in
`clightModel program (dispatcher program)`, at the projection identifiers `dispatcherIds`, from
`state` to `Source.Model.leave state bodyState` with `result`, which has the generated type of the
result type of `declaration`.
-/
def ModuleCallRefines (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ModuleCallRefinesAt program (dispatcher program) dispatcherIds P function declaration code

/--
The Clight function `function` of the checked program `program` refines the impure LCNF body
`code` of the declaration `declaration` with its calls closed: `ModuleCallRefines` at the module
of the declaration alone, so in the model of the top-half primitives whose calls of
`declaration` run its body (`Primitives.closeCalls [declaration]`), every terminating run of
`code` entered with arguments of the parameter types of `declaration`, bound in the frame
`Source.Model.enter state`, to `result` in `bodyState` is a `ClightCallRun` of `function` in
`clightModel program (dispatcher program)`, at the projection identifiers `dispatcherIds`, from
`state` to `Source.Model.leave state bodyState` with `result`, which has the generated type of the
result type of `declaration`.
-/
def CallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ModuleCallRefines program [declaration] function declaration code

namespace Closing

/-! ## The parameters -/

/-- Whether the LCNF type `type` is the constant type of the parameter `parameter`. -/
def sameConstType (parameter : Param .impure) (type : Expr) : Bool :=
  match parameter.type with
  | .const name [] => isConstType name type
  | _ => false

/-- `sameConstType` is sound. -/
theorem eq_of_sameConstType {parameter : Param .impure} {type : Expr}
    (checked : sameConstType parameter type = true) : type = parameter.type := by
  unfold sameConstType at checked
  split at checked
  · next name parameterType => rw [eq_of_isConstType checked, parameterType]
  · cases checked

/--
The object parameter `parameter` is ready for the C parameter `target` in the lowering locals
`locals`: the emitter context gives it its own type, an object type, and emits it as the local
`name` of type `lean_object *`; `name` is bound in `locals` to a variable of type `objectType`
with the identifier of `target`, and `target` has type `objectType`.
-/
def ObjectParameterEntry (directContext : Direct.Context) (locals : List ToClight.LocalBinding)
    (parameter : Param .impure) (target : Clight.Ident × Clight.CType) : Prop :=
  ∃ (name : String) (binding : ToClight.LocalBinding),
    directContext.localType parameter.fvarId = some parameter.type ∧
    Direct.isObjectType parameter.type = true ∧
    directContext.local parameter.fvarId = .ok (.local name Surface.CType.leanObjectPointer) ∧
    ToClight.findLocal? name locals = some binding ∧
    binding.identifier = target.1 ∧ binding.type = objectType ∧
    binding.kind = .variable ∧ target.2 = objectType

/-- The check of `ObjectParameterEntry`. -/
def objectParameterEntry (directContext : Direct.Context) (locals : List ToClight.LocalBinding)
    (parameter : Param .impure) (target : Clight.Ident × Clight.CType) : Bool :=
  match directContext.localType parameter.fvarId, directContext.local parameter.fvarId with
  | some type, .ok (.local name _) =>
      sameConstType parameter type && Direct.isObjectType type &&
        match ToClight.findLocal? name locals with
        | some binding =>
            binding.identifier == target.1 && isObjectCType binding.type &&
              binding.kind == .variable && isObjectCType target.2
        | none => false
  | _, _ => false

/-- `objectParameterEntry` is sound. -/
theorem of_objectParameterEntry {directContext : Direct.Context}
    {locals : List ToClight.LocalBinding} {parameter : Param .impure}
    {target : Clight.Ident × Clight.CType}
    (checked : objectParameterEntry directContext locals parameter target = true) :
    ObjectParameterEntry directContext locals parameter target := by
  unfold objectParameterEntry at checked
  split at checked
  · next type name surfaceType localType emitted =>
      simp only [Bool.and_eq_true] at checked
      obtain ⟨⟨same, objectType⟩, bindingChecked⟩ := checked
      have surface_eq := Direct.Context.local_type_of_isObjectType emitted localType objectType
      subst surface_eq
      have type_eq := eq_of_sameConstType same
      subst type_eq
      split at bindingChecked
      · next binding lookup =>
          simp only [Bool.and_eq_true, beq_iff_eq] at bindingChecked
          obtain ⟨⟨⟨identifier_eq, bindingType⟩, kind_eq⟩, targetType⟩ := bindingChecked
          exact ⟨name, binding, localType, objectType, emitted, lookup, identifier_eq,
            eq_of_isObjectCType bindingType, kind_eq, eq_of_isObjectCType targetType⟩
      · cases bindingChecked
  · cases checked

/--
The parameter `parameter` is ready for the C parameter `target` in the lowering locals `locals`
as a scalar of a row (`ParameterReady`) or as an object
(`ObjectParameterEntry`).
-/
def CalleeParameterReady (directContext : Direct.Context) (locals : List ToClight.LocalBinding)
    (parameter : Param .impure) (target : Clight.Ident × Clight.CType) : Prop :=
  ParameterReady directContext locals parameter target ∨
    ObjectParameterEntry directContext locals parameter target

/-- The check of `CalleeParameterReady` for each parameter and its lowered C parameter. -/
def calleeParametersReady (directContext : Direct.Context) (locals : List ToClight.LocalBinding) :
    List (Param .impure) → List (Clight.Ident × Clight.CType) → Bool
  | [], [] => true
  | parameter :: parameters, target :: targets =>
      (parameterReady directContext locals parameter target ||
          objectParameterEntry directContext locals parameter target) &&
        calleeParametersReady directContext locals parameters targets
  | _, _ => false

/-- `calleeParametersReady` is sound. -/
theorem of_calleeParametersReady {directContext : Direct.Context}
    {locals : List ToClight.LocalBinding} :
    ∀ {parameters : List (Param .impure)} {targets : List (Clight.Ident × Clight.CType)},
      calleeParametersReady directContext locals parameters targets = true →
      List.Forall₂ (CalleeParameterReady directContext locals) parameters targets
  | [], [], _ => .nil
  | [], _ :: _, checked => by simp [calleeParametersReady] at checked
  | _ :: _, [], checked => by simp [calleeParametersReady] at checked
  | _ :: _, _ :: _, checked => by
      simp only [calleeParametersReady, Bool.and_eq_true, Bool.or_eq_true] at checked
      refine .cons ?_ (of_calleeParametersReady checked.2)
      rcases checked.1 with scalar | object
      · exact .inl (of_parameterReady scalar)
      · exact .inr (of_objectParameterEntry object)

/-- The emitter context gives each parameter checked by `CalleeParameterReady` its own type. -/
theorem localType_of_calleeParametersReady {directContext : Direct.Context}
    {locals : List ToClight.LocalBinding} :
    ∀ {parameters : List (Param .impure)} {targets : List (Clight.Ident × Clight.CType)},
      List.Forall₂ (CalleeParameterReady directContext locals) parameters targets →
      ∀ parameter ∈ parameters, directContext.localType parameter.fvarId = some parameter.type
  | [], [], .nil, _, member => by simp at member
  | _ :: _, _ :: _, .cons head tail, parameter, member => by
      rcases List.mem_cons.mp member with rfl | member
      · rcases head with ⟨_, _, _, parameterType, localType, _⟩ | ⟨_, _, localType, _⟩
        · rw [localType, parameterType]
        · exact localType
      · exact localType_of_calleeParametersReady tail parameter member

/-- Lowered C parameters checked by `CalleeParameterReady` have by-value types. -/
theorem byValueType_of_calleeParametersReady {directContext : Direct.Context}
    {locals : List ToClight.LocalBinding} :
    ∀ {parameters : List (Param .impure)} {targets : List (Clight.Ident × Clight.CType)},
      List.Forall₂ (CalleeParameterReady directContext locals) parameters targets →
      ∀ target ∈ targets, ClightSemantics.ByValueType target.2
  | [], [], .nil, _, member => by simp at member
  | _ :: _, _ :: _, .cons head tail, target, member => by
      rcases List.mem_cons.mp member with rfl | member
      · rcases head with ⟨row, _, _, _, _, _, _, _, _, _, targetType⟩ |
          ⟨_, _, _, _, _, _, _, _, _, targetType⟩
        · rw [targetType]
          exact row.byValueType
        · rw [targetType]
          exact .pointer _ _
      · exact byValueType_of_calleeParametersReady tail target member

/-- The lexical origins of the parameters checked by `CalleeParameterReady`, whose Clight
parameters are the lowered C parameters. -/
theorem calleeOrigins {directContext : Direct.Context} {loweringState : ToClight.State} :
    ∀ {parameters : List (Param .impure)} {targets : List (Clight.Ident × Clight.CType)},
      List.Forall₂ (CalleeParameterReady directContext loweringState.locals) parameters
        targets →
      ∃ origins :
        ParameterVariableData
          (LocalBindingOrigin directContext LP64ClightContext.context loweringState)
          parameters,
        origins.clightParameters = targets
  | [], [], .nil => ⟨.nil, rfl⟩
  | _ :: _, (identifier, type) :: _, .cons head tail => by
      obtain ⟨rest, rest_eq⟩ := calleeOrigins tail
      rcases head with ⟨row, name, binding, _, _, emitted, lookup, identifier_eq, bindingType,
          kind, targetType⟩ |
        ⟨name, binding, _, _, emitted, lookup, identifier_eq, bindingType, kind, targetType⟩
      · refine ⟨.cons {
          sourceName := name
          sourceSurfaceType := row.surfaceType
          binding := binding
          localEmission := emitted
          bindingLookup := lookup
          typeTranslation := by rw [bindingType]; exact row.ofType_eq
          variableKind := kind } rest, ?_⟩
        simp only at identifier_eq targetType
        rw [ParameterVariableData.clightParameters, rest_eq, identifier_eq,
          bindingType, targetType]
      · refine ⟨.cons {
          sourceName := name
          sourceSurfaceType := Surface.CType.leanObjectPointer
          binding := binding
          localEmission := emitted
          bindingLookup := lookup
          typeTranslation := by rw [bindingType]; exact ofType_leanObjectPointer
          variableKind := kind } rest, ?_⟩
        simp only at identifier_eq targetType
        rw [ParameterVariableData.clightParameters, rest_eq, identifier_eq,
          bindingType, targetType]

namespace Input

variable (input : Input)

/-! ## The check -/

/-- The parameters of the declaration that its C definition declares (`emitDefinitionParameters`):
those not of the void type, tested on the UTF-8 bytes of the type's name
(`Utf8.Expr.bytesIsVoid`). -/
def cParameters : List (Param .impure) :=
  input.parameters.filter fun parameter => !Utf8.Expr.bytesIsVoid parameter.type

/-- `cParameters` are the parameters of the declaration that are not of the void type. -/
theorem cParameters_eq :
    input.cParameters =
      input.declaration.params.toList.filter fun parameter => !parameter.type.isVoid := by
  rw [cParameters, Utf8.Expr.bytesIsVoid_eq]
  rfl

section NameBytes

attribute [local instance high] EmitC.Utf8.Name.bytesDecEq

/-- Whether the parameters bind distinct free variables, whose names are compared by the UTF-8
bytes of their components (`EmitC.Utf8.Name.bytesDecEq`). -/
def parameterNamesCheck : Bool :=
  decide (input.parameters.map (·.fvarId.name)).Nodup

end NameBytes

/-- Whether the emitter context gives the local of each void parameter, which the C definition does
not declare, the parameter's own type (`sameConstType`). -/
def voidTypesCheck : Bool :=
  input.parameters.all fun parameter =>
    !Utf8.Expr.bytesIsVoid parameter.type ||
      match input.directContext.localType parameter.fvarId with
      | some type => sameConstType parameter type
      | none => false

/-- `voidTypesCheck` is sound. -/
theorem voidTypes_of_voidTypesCheck (checked : input.voidTypesCheck = true) :
    ∀ parameter ∈ input.declaration.params.toList, parameter.type.isVoid = true →
      input.directContext.localType parameter.fvarId = some parameter.type := by
  intro parameter member isVoid
  have passed := List.all_eq_true.1 checked parameter member
  rw [Utf8.Expr.bytesIsVoid_eq, isVoid] at passed
  simp only [Bool.not_true, Bool.false_or] at passed
  split at passed
  · next type localType => rw [localType, eq_of_sameConstType passed]
  · cases passed

open CertiLean.EmitC.SemanticBridge CertiLean.Tactic.LoweringCases in
/-- The emitter puts an active function with no unpacking under a single entry label.
Inverting the already checked lowering gives the successful lowering of that label's
body in exactly the state obtained by lowering the parameters. -/
private theorem bodyCheck_of_lowered
    {parameters : List (Clight.Ident × Clight.CType)} {state : ToClight.State}
    (params : (input.definition.parameters.mapM (ToClight.addParameter LP64ClightContext.context)).run
        { stringTable := input.stringTable } = .ok (parameters, state)) :
    (input.isCode && input.functionCheck || input.bodyCheck state) = input.bodyCheck state := by
  cases guard : input.isCode && input.functionCheck with
  | false => rfl
  | true =>
    obtain ⟨code, active⟩ := Bool.and_eq_true_iff.mp guard
    obtain ⟨info, found, usable, unpacked⟩ := input.of_functionCheck active
    obtain ⟨unpack, body, unpack_eq, emitted, shape⟩ :=
      emitFunctionDefinition_body found usable (input.value_of_isCode code) input.definition_eq
    have nil : unpack = [] := (Except.ok.inj (unpacked.symm.trans unpack_eq)).symm
    have complete := input.lowered_eq
    unfold ToClight.lowerFunction at complete
    obtain ⟨_, computation, _⟩ := bind_ok.mp complete
    obtain ⟨_, _, entry, rest⟩ := run_bind_ok.mp computation
    rw [params] at entry
    cases Except.ok.inj entry
    obtain ⟨_, _, translated, _⟩ := run_bind_ok.mp rest
    rw [shape, nil, List.nil_append] at translated
    obtain ⟨_, label, _⟩ := ToClight.lowerStatements_singleton_success translated
    obtain ⟨_, _, _, lowered, _⟩ := lower_label_resolution_success label
    change Direct.emitCode input.directContext input.code = .ok body at emitted
    simp only [bodyCheck, emitted, lowered, Bool.true_or]

/-- Use one resolver for the local names and types of the parameters of
every member of a recording. The C function, lowered parameters and code
checks are still those of the particular member. -/
def calleeEntryAt (reference : Input) : Bool :=
  (match (input.definition.parameters.mapM (ToClight.addParameter LP64ClightContext.context)).run
      { stringTable := input.stringTable } with
  | .ok (_, parameterState) =>
      calleeParametersReady reference.directContext parameterState.locals input.cParameters
          input.function.parameters &&
        identifiersAgree parameterState &&
        (input.isCode && input.functionCheck || input.bodyCheck parameterState)
  | .error _ => false) && input.parameterNamesCheck && input.voidTypesCheck

/--
Whether the parameters lower, each parameter of the C definition (`cParameters`) is ready for the C
parameter of its position as a scalar or an object (`calleeParametersReady`), the lowering
identifiers agree with the LP64 identifier map, the body is emitted and lowered, the parameters
bind distinct free variables (`parameterNamesCheck`) and the void parameters have their own types
in the emitter context (`voidTypesCheck`). For an active code declaration the checked
translation of the whole function already certifies its body (`bodyCheck_of_lowered`).
Otherwise the entry test still checks the body directly.
-/
def calleeEntryCheck : Bool := input.calleeEntryAt input

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- The check that the declaration is not named by a modeled extern (`Source.primNames`),
whose calls the source model answers by an extern step (`Source.Model.Prim`); the names are compared by the UTF-8
bytes of their components (`EmitC.Utf8.Name.bytesBEq`). -/
def externNameCheck : Bool :=
  decide (input.declaration.name ∉ Source.primNames)

end ByteComparisons

/-- The check that the functions of the partial applications of the body resolve to identifiers
that are no locals of the Clight function of the declaration (`ProjectedLineReady.localCheck`). -/
def papLocalCheck : Bool :=
  ProjectedLineReady.localCheck input.directContext LP64ClightContext.context
    input.lowered.function input.code

/-- The check that each `box` among the leading `let`s and increments of the body reads a parameter
or the variable of an earlier `let` (`ProjectedLineReady.boxesBound`). -/
def boxesCheck : Bool :=
  ProjectedLineReady.boxesBound (input.cParameters.map (·.fvarId)) input.code

/-- The readiness check of the validator route. -/
def calleeCheck : Bool :=
  input.isCode && ProjectedLineReady.check input.directContext input.code &&
    lexicalCheckBody input.code (input.cParameters.map (·.fvarId)) input.code &&
    input.functionCheck && input.calleeEntryCheck && input.namesCheck && input.localNamesCheck &&
    input.externNameCheck && input.papLocalCheck && input.boxesCheck

/--
The facts the generated callee of the declaration needs, except those of its body: the
declaration has the body `input.code`; it is an active function whose C definition unpacks no
parameter; the parameters lower to a lowering state in which each parameter is ready for its C
parameter as a scalar or an object (`CalleeParameterReady`), one per parameter that is not of
the void type, and whose identifiers agree with the LP64 map, and from which the emitted body
lowers; the C names of the function and of the local table are distinct; the declaration is not
named by a modeled extern; its parameters bind distinct free variables; and the emitter context
gives the local of each void parameter the parameter's own type.
-/
structure CalleeEntryReady : Prop where
  value : input.declaration.value = .code input.code
  function :
    ∃ info,
      Direct.requireFunction (input.resolved.context input.runtime) input.declaration.name =
          .ok info ∧
        ¬(info.hasInitAttribute || info.declarationMode = .simpleGround) ∧
        ConstructorCorrespondence.emitDefinitionUnpack input.directContext
            (input.declaration.params.size > input.directContext.closureMaxArgs &&
              info.boxedName)
            input.declaration =
          .ok []
  entry :
    ∃ parameters parameterState,
      (input.definition.parameters.mapM (ToClight.addParameter LP64ClightContext.context)).run
          { stringTable := input.stringTable } =
        .ok (parameters, parameterState) ∧
      List.Forall₂ (CalleeParameterReady input.directContext parameterState.locals)
        (input.declaration.params.toList.filter fun parameter => !parameter.type.isVoid)
        input.function.parameters ∧
      parameterState.SourceIdentifiersAgree LP64ClightContext.context ∧
      ∃ body, Direct.emitCode input.directContext input.code = .ok body ∧
        ∃ statements finalState,
          (ToClight.lowerStatements LP64ClightContext.context [body]).run parameterState =
            .ok (statements, finalState)
  namesNodup : ((input.function.parameters ++ input.function.variables).map Prod.fst).Nodup
  localNamesNodup : ((localCNames input.resolved.internalized.locals).map Prod.snd).Nodup
  notExtern : input.declaration.name ∉ Source.primNames
  parametersNodup : (input.declaration.params.toList.map (·.fvarId.name)).Nodup
  voidTypes :
    ∀ parameter ∈ input.declaration.params.toList, parameter.type.isVoid = true →
      input.directContext.localType parameter.fvarId = some parameter.type

/--
The facts the generated callee of the declaration needs (`CalleeEntryReady`), and of its body: a
straight-line body or a body with `cases` blocks on bytes in the emitter context
`input.directContext` after increments and `let`s of field projections, of `UInt32` unboxes, of
partial applications, of constructors and of boxes of scalars (`ProjectedLineReady`) that binds no
variable twice, whose increments, partial applications, constructors and boxes read bound variables
and whose `cases` blocks inspect bound variables with the tags of
`bodyGlobals input.code (lineArity input.directContext)`, and whose partial applications pass
`ProjectedLineReady.localCheck` in the lowered Clight function.
-/
structure CalleeReady : Prop extends input.CalleeEntryReady where
  body : ProjectedLineReady input.directContext input.code
  lexical :
    lexicalCheck (bodyGlobals input.code (lineArity input.directContext))
      (input.cParameters.map (·.fvarId)) input.code = true
  localReady : input.papLocalCheck = true
  boxes : input.boxesCheck = true

/-- The checks of `CalleeEntryReady` are sound: whether the declaration has a body
(`isCode`), the function check, the entry check, the two name checks and the extern-name check. -/
theorem of_calleeEntryChecks (isCode : input.isCode = true)
    (function : input.functionCheck = true) (entry : input.calleeEntryCheck = true)
    (names : input.namesCheck = true) (localNames : input.localNamesCheck = true)
    (externName : input.externNameCheck = true) : input.CalleeEntryReady := by
  unfold calleeEntryCheck calleeEntryAt at entry
  rw [Bool.and_eq_true, Bool.and_eq_true] at entry
  obtain ⟨⟨entry, parameterNames⟩, voidTypes⟩ := entry
  refine {
    value := input.value_of_isCode isCode
    function := input.of_functionCheck function
    entry := ?_
    namesNodup := nodup_of_natNodupCheck_map _ names
    localNamesNodup := nodup_of_natNodupCheck_map _ localNames
    notExtern := by simpa only [externNameCheck, decide_eq_true_eq] using externName
    parametersNodup := by
      simp only [parameterNamesCheck, decide_eq_true_eq] at parameterNames
      exact parameterNames
    voidTypes := input.voidTypes_of_voidTypesCheck voidTypes }
  split at entry
  · next parameters parameterState lowered =>
      rw [input.bodyCheck_of_lowered lowered] at entry
      simp only [Bool.and_eq_true] at entry
      rw [← input.cParameters_eq]
      exact ⟨parameters, parameterState, lowered, of_calleeParametersReady entry.1.1,
        sourceIdentifiersAgree_of_check entry.1.2, input.of_bodyCheck entry.2⟩
  · cases entry

/-- `calleeCheck` is sound. -/
theorem of_calleeCheck (checked : input.calleeCheck = true) : input.CalleeReady := by
  simp only [calleeCheck, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨isCode, accepts⟩, lexical⟩, function⟩, entry⟩, names⟩, localNames⟩, externName⟩,
    localReady⟩, boxes⟩ := checked
  exact {
    toCalleeEntryReady := of_calleeEntryChecks input isCode function entry names localNames
      externName
    body := ProjectedLineReady.of_check accepts
    lexical := lexicalCheck_of_lexicalCheckBody lexical
    localReady
    boxes }

/--
`of_calleeCheck` with the test run on the input with an evaluation equal to its own
(`withEvaluation`), whose source identifiers the certifier gives by their digits.
-/
theorem of_calleeCheck_of_evaluation_eq {evaluation : Evaluation}
    (evaluation_eq : input.evaluation = evaluation)
    (checked : (input.withEvaluation evaluation evaluation_eq).calleeCheck = true) :
    input.CalleeReady := by
  have ready := of_calleeCheck _ checked
  rwa [withEvaluation_eq] at ready

/-! ## The generated callee -/

/--
The data of the generated callee of the declaration that is not read off the input, for the
checked program `program` and the runtime interface `runtime`: the function information of the
declaration, the placement of its C definition with the continuation `.stop`, and the lexical
origins of the parameters at `_start`, with their facts.
-/
structure CalleeEntry (program : CheckedProgram) (runtime : Concrete.Runtime.Interface) :
    Type where
  info : Direct.FunctionInfo
  functionInfo :
    Direct.requireFunction (input.resolved.context input.runtime) input.declaration.name =
      .ok info
  active : ¬(info.hasInitAttribute || info.declarationMode = .simpleGround)
  placement :
    EmittedFunctionStartPlacement input.directContext input.code LP64ClightContext.context
      input.lowered (.stop : ClightSemantics.Continuation (clightModel program runtime))
  outerEmpty : placement.surfaceOuterBefore = []
  functionEmission :
    Direct.emitFunctionDefinition (input.resolved.context input.runtime) input.declaration =
      .ok (some placement.definition)
  origins :
    ParameterVariableData
      (LocalBindingOrigin input.directContext LP64ClightContext.context
        placement.bodyInitialLoweringState)
      (input.declaration.params.toList.filter fun parameter => !parameter.type.isVoid)
  parameters_eq : input.lowered.function.parameters = origins.clightParameters
  parametersByValue :
    ∀ parameter ∈ input.lowered.function.parameters, ClightSemantics.ByValueType parameter.2
  loweringIdentifiers :
    placement.bodyInitialLoweringState.SourceIdentifiersAgree LP64ClightContext.context

variable {input}

/-- An input whose `CalleeEntryReady` holds has the entry data of its generated callee, for
every checked program and runtime interface. -/
theorem CalleeEntryReady.calleeEntry (ready : input.CalleeEntryReady) (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) : Nonempty (input.CalleeEntry program runtime) := by
  obtain ⟨info, functionInfo, active, unpacked⟩ := ready.function
  obtain ⟨parameters, parameterState, parametersLowering, parametersReady, identifiersAgree,
    body, bodyEmission, statements, finalState, bodyLowering⟩ := ready.entry
  obtain ⟨unpack, codeStatement, unpack_eq, codeEmission, definitionBody⟩ :=
    emitFunctionDefinition_body functionInfo active ready.value input.definition_eq
  have unpack_nil : unpack = [] := Except.ok.inj (unpacked.symm.trans unpack_eq) |>.symm
  have codeStatement_eq : codeStatement = body :=
    Except.ok.inj (codeEmission.symm.trans bodyEmission)
  obtain ⟨origins, origins_eq⟩ := calleeOrigins parametersReady
  exact ⟨{
    info := info
    functionInfo := functionInfo
    active := active
    placement := {
      definition := input.definition
      stringTable := input.stringTable
      parameters := parameters
      parameterState := parameterState
      bodyInitialLoweringState := parameterState
      bodyFinalLoweringState := finalState
      surfaceOuterBefore := []
      body := body
      entryName := "_start"
      entryLabel := LP64ClightContext.sourceIdentifier "_start"
      clightOuterBefore := []
      bodyStatements := statements
      bodyEmission := bodyEmission
      definitionBody := by rw [definitionBody, unpack_nil, codeStatement_eq]
      parametersLowering := parametersLowering
      entryIdentifier := rfl
      outerBeforeLowering := by
        rw [ToClight.lowerStatements]
        rfl
      bodyLowering := bodyLowering
      functionLowering := input.lowered_eq
      outerLabelsAbsent := by
        intro statement member
        simp at member }
    outerEmpty := rfl
    functionEmission := input.definition_eq
    origins := origins
    parameters_eq := origins_eq.symm
    parametersByValue := byValueType_of_calleeParametersReady parametersReady
    loweringIdentifiers := identifiersAgree }⟩

variable (input) in
/-- The partial-application readiness of the body of a declaration with a code value, in the
Clight model of the certified program of its C file, at every runtime interface: the callable
readiness of the function section (`Program.Certificate.clight.partialApplications`) holds it for
every member of the section (`DeclarationsReady.declReady_of_mem`), and `CodeReady.ofSurface` turns
it into the readiness in the model, for a body that creates partial applications too. -/
theorem partialApplicationsReadyAt (value : input.declaration.value = .code input.code)
    (runtime : Concrete.Runtime.Interface) :
    Nonempty
      (PartialApplicationReadiness.CodeReady (clightModel input.program runtime)
        input.directContext LP64ClightContext.context input.code) := by
  obtain ⟨declReady⟩ :=
    input.programCertificate.clight.partialApplications.declarations.declReady_of_mem
      input.declaration_mem
  have valueReady := declReady.value
  rw [value] at valueReady
  exact ⟨PartialApplicationReadiness.CodeReady.ofSurface input.programCertificate
    (globalEnvironmentAtEveryMemory input.program runtime) input.directContext valueReady⟩

variable (input) in
/--
The facts of the body `input.code` that the generated callee of the declaration needs beyond
those of the function-section certificate of the recording (which gives the partial-application
readiness in the Clight model, `partialApplicationsReadyAt`): the emitter emits no join point
for the body; the body makes no self call; it meets the function-local partial-application
obligations of the Clight function `input.lowered.function`; and it is ready for the compiler in
the scope of the parameters that are not of the void type, with the globals `globals`, which the
emitter context covers.
-/
structure CalleeBody : Type where
  joinPoints : Direct.emitJoinPoints input.directContext input.code = .ok []
  selfCallsReady :
    Readiness.CodeSelfCallsReady input.directContext.currentFunction
      input.directContext.currentParameters.toList input.code
  localPartialApplicationsReady :
    Nonempty
      (PartialApplicationLocalReadiness.CodeReady input.directContext
        LP64ClightContext.context input.lowered.function input.code)
  globals : GlobalInfo
  globalsCovered : Readiness.ContextCoversGlobals input.directContext globals
  ready :
    CodeReady globals RuntimeLimits.lean64
      (Scope.empty.addParams
        (input.declaration.params.toList.filter fun parameter => !parameter.type.isVoid))
      input.code

/--
The checked program `program` has the input of the checked program `certified`, so that the two
are equal (`CheckedProgram.eq_of_input`). The generated callee of a body that may create partial
applications (`CalleeEntryReady.callee`, `CalleeReady.callee`) takes it as an instance argument,
because the readiness of its partial applications in the Clight model comes from the certificate
of the C file (`partialApplicationsReadyAt`), at the certified program; `SameInput.refl` gives it
there, at the program of the closing theorems, and at the program of the inline-closure header,
whose input is the same. The callee of the line route does not take it: a line body creates no
partial application (`LineReady.partialApplicationsReady`).
-/
class SameInput (program certified : CheckedProgram) : Prop where
  input_eq : program.input = certified.input

/-- Every checked program `program` has the same input as itself: `SameInput program program`. -/
instance SameInput.refl (program : CheckedProgram) : SameInput program program := ⟨rfl⟩

/--
**The generated callee of a declaration with the facts of its body.**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body (`CalleeBody`) and
the partial-application readiness `partialApplicationsReady` of the body in the Clight model, the
`GeneratedCallee` of every checked program `program` and runtime interface `runtime` whose base
context is the context of the recording's function section and whose emitter context,
declaration, body and lowered function are `input.directContext`, `input.declaration`,
`input.code` and `input.lowered`. Its placement and parameter origins are those of
`CalleeEntryReady.calleeEntry`; its globals and its readiness facts of the body are those of
`body` and `partialApplicationsReady`, the others those of the function-section certificate of the
recording.
-/
noncomputable def CalleeEntryReady.calleeWith (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface)
    (partialApplicationsReady :
      Nonempty
        (PartialApplicationReadiness.CodeReady (clightModel program runtime)
          input.directContext LP64ClightContext.context input.code)) :
    GeneratedCallee program runtime :=
  let entry := Classical.choice (ready.calleeEntry program runtime)
  have functionSection := input.valid.translationUnit.envelope.functionSection
  have member := input.declaration_mem
  { functionSection.bodyReadiness member ready.value with
    baseContext := input.resolved.context input.runtime
    directContext := input.directContext
    declaration := input.declaration
    code := input.code
    info := entry.info
    lowered := input.lowered
    placement := entry.placement
    outerEmpty := entry.outerEmpty
    joinPoints := body.joinPoints
    context_eq := rfl
    functionInfo := entry.functionInfo
    active := entry.active
    value := ready.value
    functionEmission := entry.functionEmission
    selfCallsReady := body.selfCallsReady
    partialApplicationsReady := partialApplicationsReady
    partialApplicationLocalsReady :=
      PartialApplicationLocalReadiness.Environment.empty
        body.localPartialApplicationsReady
    globals := body.globals
    globalsCovered := body.globalsCovered
    ready := body.ready
    origins := entry.origins
    parameters_eq := entry.parameters_eq
    namesNodup := ready.namesNodup
    parametersByValue := entry.parametersByValue
    loweringIdentifiers := entry.loweringIdentifiers
    localNamesInjective := localNamesInjective_forDeclaration ready.localNamesNodup
    parameterTypes := fun parameter member => by
      cases isVoid : parameter.type.isVoid
      · obtain ⟨_, _, _, parametersReady, _⟩ := ready.entry
        exact localType_of_calleeParametersReady parametersReady parameter
          (List.mem_filter.2 ⟨member, by simp [isVoid]⟩)
      · exact ready.voidTypes parameter member isVoid
    parametersNodup := ready.parametersNodup }

/-- The generated callee of `calleeWith` at every checked program with the input of the
certified program `input.program` of the C file (`SameInput`), whose partial-application
readiness `partialApplicationsReadyAt` gives for every body, also one that creates partial
applications. -/
noncomputable def CalleeEntryReady.callee (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) [same : SameInput program input.program] :
    GeneratedCallee program runtime :=
  ready.calleeWith body program runtime
    (CheckedProgram.eq_of_input same.input_eq ▸
      input.partialApplicationsReadyAt ready.value runtime)

/-- The facts of the body of an input whose `calleeCheck` holds (`CalleeReady`), from
`ProjectedLineReady`, the lexical check, `boxesCheck` and `ProjectedLineReady.localCheck`, with
the globals
`bodyGlobals input.code (lineArity input.directContext)`, which the emitter context covers
(`contextCoversGlobals_of_functionArity`). -/
def CalleeReady.calleeBody (ready : input.CalleeReady) : input.CalleeBody where
  joinPoints := ready.body.emitJoinPoints_eq
  selfCallsReady := ready.body.selfCallsReady
  localPartialApplicationsReady := ready.body.localPartialApplicationsReady ready.localReady
  globals := bodyGlobals input.code (lineArity input.directContext)
  globalsCovered := contextCoversGlobals_of_functionArity rfl
  ready := by
    rw [← input.cParameters_eq]
    exact ready.body.codeReady_of_lexicalCheck_parameters id ready.boxes ready.lexical

/--
**The generated callee of a ready declaration.**

For an input whose `calleeCheck` holds (`CalleeReady`), the generated callee
`CalleeEntryReady.callee` of its entry facts and of the facts of its body `CalleeReady.calleeBody`
(from `ProjectedLineReady`), for every checked program `program` with the input of
`input.program` (`SameInput`) and runtime interface `runtime`.
-/
noncomputable def CalleeReady.callee (ready : input.CalleeReady) (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) [same : SameInput program input.program] :
    GeneratedCallee program runtime :=
  ready.toCalleeEntryReady.callee ready.calleeBody program runtime

/-! ## The module theorem of the declaration -/

variable (input) in
/-- The Clight function of the declaration at its name, and no other function. -/
def functions : Name → Option Clight.Function :=
  fun name => if name = input.declaration.name then some input.function else none

/--
**The body of a declaration refines, as a module of one declaration.**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body (`CalleeBody`), a
runtime interface `runtime`, projection-helper identifiers `projectionIds`, a primitive set
`primitives` and a function map `functions` that maps the declaration to `input.function`
(`input.functions`, or `input.linkedFunctions links`), if the body `input.code` is certified over
the generated callee `ready.callee body input.program runtime` of the declaration
(`CalleeBodyReady`, which `BodyModule.validate_sound` gives), then the declaration alone is a
module whose body refines at `functions` (`BodiesRefine`): for every call relation contained in
the closed calls of `[input.declaration]` whose typed calls refine, every terminating run of the
body under it, entered with arguments of the parameter types, is a `ClightCallRun` of the Clight
function `input.function` in `clightModel input.program runtime` whose result has the generated
type of the declaration's result type.
-/
theorem CalleeEntryReady.bodiesRefine (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (own : functions input.declaration.name = some input.function)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program runtime projectionIds [input.declaration]
        primitives functions (ready.callee body input.program runtime) input.code) :
    BodiesRefine input.program runtime projectionIds [input.declaration] primitives functions := by
  by_cases void : ∃ parameter ∈ input.declaration.params.toList, parameter.type.isVoid = true
  · refine bodiesRefine_of_void (fun d member function mapped => ?_) (fun d member => ?_)
    · rw [List.mem_singleton] at member
      subst member
      rw [← Option.some.inj (own.symm.trans mapped)]
      exact (ready.callee body input.program runtime).parameters_length
    · rw [List.mem_singleton] at member
      subst member
      exact void
  refine bodiesRefine_of_moduleCallees fun declaration member => ?_
  rw [List.mem_singleton] at member
  subst member
  exact ModuleCallee.ofReady (certified := input.programCertificate) (ready.callee body input.program runtime)
    rfl rfl own bodyReady fun _ _ d member parameter parameterMember => by
      rw [List.mem_singleton] at member
      subst member
      cases isVoid : parameter.type.isVoid
      · rfl
      · exact absurd ⟨parameter, parameterMember, isVoid⟩ void

variable (input) in
/-- The Clight function of the declaration at its name, and at every other name the function of
the list `links` (`List.lookup`): the module of the declaration linked with the functions of its
callees that the lowered file defines, such as the table bodies of `lean.h` functions. -/
def linkedFunctions (links : List (Name × Clight.Function)) : Name → Option Clight.Function :=
  fun name => (input.functions name).or (links.lookup name)

/-- With no link, `linkedFunctions` is `input.functions`. -/
theorem linkedFunctions_nil : input.linkedFunctions [] = input.functions := by
  funext name
  simp only [linkedFunctions, List.lookup, Option.or_none]

/-- `linkedFunctions` maps the declaration to its Clight function. -/
theorem linkedFunctions_declaration (links : List (Name × Clight.Function)) :
    input.linkedFunctions links input.declaration.name = some input.function := by
  change (input.functions input.declaration.name).or _ = _
  rw [show input.functions input.declaration.name = some input.function from ite_eq_left rfl,
    Option.some_or]

variable (input) in
/-- The premise of the refinement theorems of the declaration: the certificate `CalleeBodyReady`
of the body `input.code`, as the module `[input.declaration]`, in the runtime interface `runtime`
at the projection identifiers `projectionIds`, for the top-half primitives with the partial
applications at the arities of the declaration (`Source.Model.prims.withPartialApply`), the
function map `functions` and the generated callee `callee`, which `BodyModule.validate_sound`
gives. -/
abbrev BodyReady (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (functions : Name → Option Clight.Function) (callee : GeneratedCallee input.program runtime) :
    Prop :=
  CalleeBodyReady input.programCertificate input.program runtime projectionIds [input.declaration]
    (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])) functions callee
    input.code

/-- The module `[input.declaration]` of an input whose `CalleeEntryReady` holds declares no
modeled extern (`Source.primNames`): its name is no extern of the source model (`notExtern`). -/
theorem CalleeEntryReady.undeclared (ready : input.CalleeEntryReady) :
    ∀ d ∈ [input.declaration], d.name ∉ Source.primNames := by
  intro d member
  rw [List.mem_singleton] at member
  subst member
  exact ready.notExtern

/-- The lookup of a list `links` of header-row and conversion links (`Header.ExternLink`) maps
no declaration of a module `P` that declares no modeled extern (`undeclared`): a linked name is a
modeled extern (`Header.ExternLink.mem_primNames`). It holds for every module. -/
theorem Header.lookup_eq_none_of_externLinks {P : List (Decl .impure)}
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (undeclared : ∀ d ∈ P, d.name ∉ Source.primNames) :
    ∀ d ∈ P, links.lookup d.name = none := by
  intro d member
  cases mapped : links.lookup d.name with
  | none => rfl
  | some function =>
      obtain ⟨before, after, rfl, -⟩ := List.lookup_eq_some_iff.1 mapped
      exact absurd
        (linked (d.name, function) (List.mem_append_right before List.mem_cons_self)).mem_primNames
        (undeclared d member)

/-- The Clight function of an input whose `CalleeEntryReady` holds has one C parameter per
parameter of the declaration that is not of the void type: the entry relates them one to one
(`CalleeParameterReady`). -/
theorem CalleeEntryReady.parameters_length (ready : input.CalleeEntryReady) :
    (input.declaration.params.toList.filter fun parameter => !parameter.type.isVoid).length =
      input.function.parameters.length :=
  let ⟨_, _, _, entry, _⟩ := ready.entry
  forall₂_length entry

/-- The modeled externs of a declaration whose `CalleeEntryReady` holds refine over the lookup of
a list `links` of header-row and conversion links (`Header.ExternLink`), at every runtime
interface: `Header.callsRefine_externLinks` at the program certificate of the input and the
literal header of its configuration (`Closing.Input.headerCertificates`), for the module
`[input.declaration]`, which declares no modeled extern (`CalleeEntryReady.undeclared`). -/
theorem CalleeEntryReady.callsRefine_externLinks (ready : input.CalleeEntryReady)
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers) :
    CallsRefine input.program runtime projectionIds [input.declaration]
      (fun name => links.lookup name) Source.Model.prim := by
  obtain ⟨header⟩ := input.headerCertificates.2
  exact Header.callsRefine_externLinks input.programCertificate input.program rfl header runtime
    projectionIds linked ready.undeclared

/--
**The closed calls of a declaration refine over header links.** For an input whose
`CalleeEntryReady` holds and a list `links` of extern names with Clight functions, each the
function of the table body of its name over an injective naming, the table body of a narrow
conversion `UInt8.toNat`, `UInt16.toNat` or `UInt32.toNat`, or the header's `lean_usize_to_nat` for
`USize.toNat` and its alias `USize.toBitVec`,
or the body of `lean_uint64_to_nat` for `UInt64.toNat` and its alias `UInt64.toBitVec`
(`Header.ExternLink`), in a runtime interface `runtime`
at the projection identifiers `projectionIds`, for all primitives `primitives` whose calls of a
linked name are calls of the source model (`modeled`), the closed calls of the module
`[input.declaration]` over `primitives` refine (`CallsRefine`) over the lookup of `links`: a closed
call of a linked name is no call of the declaration, which is no modeled extern
(`CalleeEntryReady.undeclared`), so it is a primitive call and a linked extern step
(`CalleeEntryReady.callsRefine_externLinks`). The lookup maps no other name, the declaration's own
included.
-/
theorem CalleeEntryReady.callsRefine_links (ready : input.CalleeEntryReady)
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    {primitives : CertiLean.Runtime.Primitives}
    (modeled :
      ∀ name arguments state finalState result, (links.lookup name).isSome = true →
        primitives.call name arguments state finalState result →
          Source.Model.Prim name arguments state finalState result) :
    CallsRefine input.program runtime projectionIds [input.declaration]
      (fun name => links.lookup name)
      (Source.closedCall (rt := CertiLean.Runtime.model primitives) [input.declaration]
        primitives.call Source.Model.enter Source.Model.leave) := by
  intro name arguments state finalState result call function mapped
  have isLinked : (links.lookup name).isSome = true := by
    change links.lookup name = some function at mapped
    rw [mapped]
    rfl
  rcases Source.closedCall_cases call.2 with primitive | ⟨d, member, named, -⟩
  · exact ready.callsRefine_externLinks linked runtime projectionIds
      name arguments state finalState result
      ⟨call.1, modeled name arguments state finalState result isLinked primitive⟩ function mapped
  · change links.lookup name = some function at mapped
    obtain ⟨before, after, rfl, -⟩ := List.lookup_eq_some_iff.1 mapped
    have extern :=
      (linked (name, function) (List.mem_append_right before List.mem_cons_self)).mem_primNames
    rw [← named] at extern
    exact absurd extern (ready.undeclared d member)

/--
**The body of a declaration refines under its closed calls, linked with header-table functions,
in every runtime interface (compiler IR → C refinement).**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body (`CalleeBody`) and a list
`links` of extern names with Clight functions, each the function of the table body of its
name over an injective naming, the table body of a narrow conversion `UInt8.toNat`, `UInt16.toNat`
or `UInt32.toNat`, or the header's `lean_usize_to_nat` for `USize.toNat` and its alias
`USize.toBitVec`,
or the body of `lean_uint64_to_nat` for `UInt64.toNat` and its alias `UInt64.toBitVec`
(`Header.ExternLink`), in a runtime interface `runtime` at the projection
identifiers `projectionIds`, if the body `input.code` is certified over the generated callee
`ready.callee body input.program runtime` of the declaration for the top-half primitives with the
partial applications at the arities of the declaration and the function map
`input.linkedFunctions links` (`BodyReady`, which `BodyModule.validate_sound` gives), then
the Clight function `input.function` refines the body with the calls of the declaration closed, in
`runtime` at `projectionIds`: every terminating run of the body in the model of the closed calls
of the declaration, entered with arguments of its parameter types, is a `ClightCallRun` of
`input.function` from the arguments of its C definition (`ModuleCallRefinesAt`), by
the theorem for the module of the declaration alone (`ModuleCallee.bodyRefines`). The
primitive calls refine over the linked map: a call of the declaration's own name is no primitive
(`notExtern`), and the calls of the linked names are linked extern steps
(`CalleeEntryReady.callsRefine_externLinks`).
-/
theorem CalleeEntryReady.callRefines_linked_at (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (bodyReady : input.BodyReady runtime projectionIds (input.linkedFunctions links)
      (ready.callee body input.program runtime)) :
    ModuleCallRefinesAt input.program runtime projectionIds [input.declaration] input.function
      input.declaration input.code := by
  have own := input.linkedFunctions_declaration links
  have entriesCallee :=
    EntriesCallee.ofReady (certified := input.programCertificate)
      (ready.callee body input.program runtime) rfl rfl own bodyReady
  have entriesCallees :
      ∀ d ∈ [input.declaration],
        EntriesCallee input.program runtime projectionIds [input.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          (input.linkedFunctions links) d := fun d member => by
    rw [List.mem_singleton] at member
    subst member
    exact entriesCallee
  have entries :=
    callsRefineEntries_of_entriesCallees
      (primsCall_outside fun d member => by
        rw [List.mem_singleton] at member
        subst member
        exact ready.notExtern)
      (CallsRefine.or
        (CallsRefine.of_eq_none fun name _ _ _ _ primitive =>
          ite_eq_right fun same : name = input.declaration.name =>
            ready.notExtern (same ▸ Source.Model.Prim.mem_primNames primitive))
        ((ready.callsRefine_externLinks linked runtime projectionIds).mono
          fun _ _ _ _ _ call => call))
      entriesCallees
  have refined :=
    CallsRefineWith.ofEntries (run := ClightCallRun input.program runtime projectionIds)
      (fun _ _ _ _ _ _ _ length filtered ran => ClightCallRun.allArguments length filtered ran)
      (fun d member _ mapped => (entriesCallees d member).parameters_length mapped)
      entries
  intro arguments state entryState result bodyState typed bound execution
  exact entriesCallee.bodyRefines (fun _ _ _ _ _ call => call) refined entries
    input.code ready.value input.function own arguments state entryState result bodyState typed
    ((Source.bindParams_withCall
      (rt := CertiLean.Runtime.model
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])))
      (Source.Model.prims.closeCalls [input.declaration]).call _ _ _).symm.trans bound)
    execution

/--
**The body of a declaration refines under its closed calls, linked with header-table functions,
in every runtime interface, from the arguments of all of its parameters (compiler IR → C refinement).**

`CalleeEntryReady.callRefines_linked_at` from the arguments of all parameters: under the same
premises, every terminating run of the body in the model of the closed calls of the declaration,
entered with arguments of its parameter types, is a `ClightCallRun` of `input.function` from those
arguments, since the function has one C parameter per parameter that is not of the void type
(`CalleeEntryReady.parameters_length`, `ClightCallRun.allArguments`). With a void parameter no
argument values of the C definition relate to all of the arguments.
-/
theorem CalleeEntryReady.callRuns_linked_at (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (bodyReady : input.BodyReady runtime projectionIds (input.linkedFunctions links)
      (ready.callee body input.program runtime)) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped input.declaration.params.toList arguments →
      bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls [input.declaration]))
          input.declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [input.declaration])) .empty
          entryState input.code (.returned result bodyState) →
      ClightCallRun input.program runtime projectionIds input.function
        (GeneratedValueType · input.declaration.type) arguments state
        (Source.Model.leave state bodyState) result :=
  fun arguments state entryState result bodyState typed bound execution =>
    ClightCallRun.allArguments (bindParams_length_eq_of_some bound) ready.parameters_length
      (ready.callRefines_linked_at body links linked runtime projectionIds bodyReady arguments state
        entryState result bodyState typed bound execution)

/--
**The body of a declaration refines under its closed calls, linked with header-table functions
(compiler IR → C refinement).**

`CalleeEntryReady.callRefines_linked_at` at the runtime of the closed theorems
`EndToEnd.dispatcher input.program` with its projection identifiers `EndToEnd.dispatcherIds`: for
an input whose `CalleeEntryReady` holds, the facts `body` of its body (`CalleeBody`) and a list
`links` of extern names with Clight functions, each the function of the table body of its
name over an injective naming, the table body of a narrow conversion `UInt8.toNat`, `UInt16.toNat`
or `UInt32.toNat`, or the header's `lean_usize_to_nat` for `USize.toNat` and its alias
`USize.toBitVec`,
or the body of `lean_uint64_to_nat` for `UInt64.toNat` and its alias `UInt64.toBitVec`
(`Header.ExternLink`), if the body `input.code` is certified over the generated
callee `ready.callee body` of the declaration for the top-half primitives with the partial
applications at the arities of the declaration and the function map `input.linkedFunctions links`
(`BodyReady`, which `BodyModule.validate_sound` gives), then the Clight function `input.function`
refines the body with the calls of the declaration closed (`CallRefines`).
-/
theorem CalleeEntryReady.callRefines_linked (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (bodyReady : input.BodyReady (dispatcher input.program) dispatcherIds
      (input.linkedFunctions links) (ready.callee body input.program (dispatcher input.program))) :
    CallRefines input.program input.function input.declaration input.code :=
  ready.callRefines_linked_at body links linked _ _ bodyReady

/--
**The body of a declaration refines under its closed calls (compiler IR → C refinement).**

`CalleeEntryReady.callRefines_linked` with no link: for an input whose `CalleeEntryReady` holds
and the facts `body` of its body (`CalleeBody`), at the runtime of the closed theorems
`EndToEnd.dispatcher input.program` with its projection identifiers `EndToEnd.dispatcherIds`, if
the body `input.code` is certified over the generated callee `ready.callee body` of the declaration
for the top-half primitives with the partial applications at the arities of the declaration
(`BodyReady`, which `BodyModule.validate_sound` gives), then the Clight function
`input.function` refines the body with the calls of the declaration closed (`CallRefines`).
-/
theorem CalleeEntryReady.callRefines (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    (bodyReady : input.BodyReady (dispatcher input.program) dispatcherIds input.functions
      (ready.callee body input.program (dispatcher input.program))) :
    CallRefines input.program input.function input.declaration input.code :=
  ready.callRefines_linked body [] (fun _ member => nomatch member)
    (input.linkedFunctions_nil ▸ bodyReady)

/--
**The body of a ready declaration refines, as a module of one declaration.**

`CalleeEntryReady.bodiesRefine` for an input whose `calleeCheck` holds (`CalleeReady`), at the
facts `CalleeReady.calleeBody` of its body: if the body is certified over the generated callee
`ready.callee input.program runtime` (`CalleeBodyReady`), the declaration alone is a module whose
body refines at `input.functions` (`BodiesRefine`).
-/
theorem CalleeReady.bodiesRefine (ready : input.CalleeReady)
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program runtime projectionIds [input.declaration]
        primitives input.functions (ready.callee input.program runtime) input.code) :
    BodiesRefine input.program runtime projectionIds [input.declaration] primitives
      input.functions :=
  ready.toCalleeEntryReady.bodiesRefine ready.calleeBody (ite_eq_left rfl) bodyReady

/--
**The body of a ready declaration refines under its closed calls (compiler IR → C refinement).**

`CalleeEntryReady.callRefines` for an input whose `calleeCheck` holds (`CalleeReady`), at the
facts `CalleeReady.calleeBody` of its body: at the runtime `EndToEnd.dispatcher input.program`,
if the body `input.code` is certified over the generated callee of the declaration for the
top-half primitives with the partial applications at the arities of the declaration
(`BodyReady`, which `BodyModule.validate_sound` gives), then the Clight function
`input.function` refines the body with the calls of the declaration closed (`CallRefines`).
-/
theorem CalleeReady.callRefines (ready : input.CalleeReady)
    (bodyReady : input.BodyReady (dispatcher input.program) dispatcherIds input.functions
      (ready.callee input.program (dispatcher input.program))) :
    CallRefines input.program input.function input.declaration input.code :=
  ready.toCalleeEntryReady.callRefines ready.calleeBody bodyReady

/--
**The body of a ready declaration refines under its closed calls, linked with header-row functions
(compiler IR → C refinement).**

`CalleeEntryReady.callRefines_linked` for an input whose `calleeCheck` holds (`CalleeReady`), at
the facts `CalleeReady.calleeBody` of its body: for a list `links` of extern names with Clight
functions, each the function of the table body of its name over an injective naming, the table body
of a narrow conversion `UInt8.toNat`, `UInt16.toNat` or `UInt32.toNat`, or the header's
`lean_usize_to_nat` for `USize.toNat` and its alias `USize.toBitVec`,
or the body of `lean_uint64_to_nat` for `UInt64.toNat` and its alias `UInt64.toBitVec`
(`Header.ExternLink`), if the
body `input.code` is certified over the generated callee of the declaration for the top-half
primitives with the partial applications at the arities of the declaration and the function map
`input.linkedFunctions links` (`BodyReady`), then the Clight function `input.function` refines the
body with the calls of the declaration closed (`CallRefines`).
-/
theorem CalleeReady.callRefines_linked (ready : input.CalleeReady)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (bodyReady : input.BodyReady (dispatcher input.program) dispatcherIds
      (input.linkedFunctions links) (ready.callee input.program (dispatcher input.program))) :
    CallRefines input.program input.function input.declaration input.code :=
  ready.toCalleeEntryReady.callRefines_linked ready.calleeBody links linked bodyReady

end Input

end Closing

end CertiLean.EndToEnd
