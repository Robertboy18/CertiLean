/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing
import CertiLean.Simulation.Concrete.Data.Unbox
import CertiLean.EndToEnd.ObjectArgument
import CertiLean.Simulation.Concrete.Cases.ObjTagStraightLine
import CertiLean.Simulation.Concrete.Cases.ObjTagSlice
import CertiLean.Simulation.Concrete.Data.ObjTagArms

/-!
# The closing theorem for a body that branches on the tag of an object parameter

The closing theorem of `EndToEnd.Closing` covers declarations whose parameters
are scalars. This module covers one emitted declaration with a single
`Option UInt32` parameter of an object type whose body is a two-constructor
`cases` on an object (`ObjectTagReady`), in one of two fragments
(`ObjectFragment`): `tag`, with straight-line arms, such as `isSome'`; and
`field`, whose arms may first project a field of an object (`oproj`) and unbox
it to `UInt32` (`ObjectArmReady`), such as `getOr0`.

`ObjectRefines` is the statement: for every base runtime interface `base`,
every primitive set that meets the contract, every choice of
projection-helper identifiers, every `o : Option UInt32`, memory and
continuation, and every source execution of the body from
`objectEntryState parameter o`, the state binding the parameter to the source
representation `(objectSource o).2` of `o`, the call of the Clight function on
the C representation `(objectArgument initialMemory o).2` of `o` from the
memory `(objectArgument initialMemory o).1` in
`clightModel program (IsScalarRuntimeLayer.extend base)` takes Clight steps to
a state related to the same source result by `ResultRelation`.
`ObjectReturns` is the corresponding return statement.

`Closing.Input.objectCheck fragment` is a `Bool` the kernel decides;
`of_objectCheck` turns it into `ObjectReady`, and `objectRefines` proves
`ObjectRefines` under the contract `fragment.Contract` from it.
`objectReturns` derives `ObjectReturns` from it and a run of the body under
`literalPrimitives` computed by `run`, and `objectReturns_uint32` states the
returned `UInt32` read back from a field as `value` instead of
`value.toNat.toUInt32`. The input must be evaluated under
`Config.lp64With true`, whose header supplies the `lean_obj_tag` slice the
object `cases` steps through.

This module also states `Closing.ProjectedLineReady`, the bodies of the
validator route of `EndToEnd.Closing.Callee`: field projections, `UInt32`
unboxes, partial applications, constructors, increments and boxes of scalars
before a `casesLine` body, in an emitter context. An `ObjectArmReady`
arm is one of them in every context (`ObjectArmReady.toProjectedLineReady`),
and its readiness theorems are those of `Closing.ProjectedLineReady`.
-/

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

/-! ## The statements -/

/-- The source state binding `parameter` to the source value of `o`, over the state of `o`. -/
def objectEntryState (parameter : Param .impure) (o : Option UInt32) :
    CertiLean.Runtime.State :=
  (objectSource o).1.write parameter.fvarId (objectSource o).2

/-- `objectEntryState parameter o` binds only the parameter, to the source value of `o`. -/
theorem objectEntryState_read {parameter : Param .impure} {o : Option UInt32}
    {fvarId : FVarId} {value : CertiLean.Runtime.Value}
    (read : (objectEntryState parameter o).read fvarId = some value) :
    fvarId = parameter.fvarId ∧ value = (objectSource o).2 := by
  simp only [objectEntryState, CertiLean.Runtime.State.write,
    CertiLean.Runtime.State.read] at read
  split at read
  · next sameName =>
      refine ⟨?_, (Option.some.inj read).symm⟩
      cases fvarId
      exact congrArg FVarId.mk sameName
  · rw [objectSource_locals] at read
    cases read

/-- The source value of `o` has every impure type that emits as `lean_object *`. -/
theorem generatedValueType_objectSource {type : Expr}
    (emission : Direct.ofImpureType type = .ok Surface.CType.leanObjectPointer)
    (o : Option UInt32) : GeneratedValueType (objectSource o).2 type := by
  cases o with
  | none => exact .tagged 0 type emission
  | some n => exact .heap _ type emission

/-- The source value of `o` is an object-tag discriminant in `objectEntryState parameter o`. -/
theorem objectEntryState_discriminant (parameter : Param .impure) (o : Option UInt32) :
    ObjectTagDiscriminant (objectEntryState parameter o) (objectSource o).2 := by
  cases o with
  | none => exact .tagged 0 (by decide)
  | some n => exact .heap _ _ rfl [.tagged n.toNat] [] [] rfl

/-- The Clight value of `o` is a casted value of type `objectType`. -/
theorem objectArgument_casted {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (initialMemory : Memory.State) (o : Option UInt32) :
    ClightSemantics.CastedValue (clightModel program runtime) objectType
      (objectArgument initialMemory o).2 := by
  cases o <;> intro memory <;> rfl

/-- The contract of the object-tag closing theorem: the literal steps of the
primitive set are steps of the concrete literal relation, for every choice of
projection-helper identifiers. -/
def ObjectTagContract (primitives : CertiLean.Runtime.Primitives)
    (_ : ProjectionHeaderClight.Identifiers) : Prop :=
  CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64

/--
The Clight function `function` of `program` refines the impure LCNF body
`code` with the single object parameter `parameter` on `Option UInt32`
arguments under the contract `contract`: for every base runtime interface
`base`, every primitive set and projection-helper identifiers satisfying
`contract`, every `o : Option UInt32`, memory `initialMemory` and
continuation, and every source execution of `code` from
`objectEntryState parameter o`, the call of `function` on
`(objectArgument initialMemory o).2` from the memory
`(objectArgument initialMemory o).1` in
`clightModel program (IsScalarRuntimeLayer.extend base)` takes Clight steps to
a state related to the same source result by `ResultRelation`
with the return continuation `continuation.callContinuation`.
-/
def ObjectRefines (program : CheckedProgram) (function : Clight.Function)
    (parameter : Param .impure) (code : Code .impure)
    (contract : CertiLean.Runtime.Primitives → ProjectionHeaderClight.Identifiers → Prop) :
    Prop :=
  ∀ (base : Concrete.Runtime.Interface) (primitives : CertiLean.Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers),
    contract primitives projectionIds →
    ∀ (o : Option UInt32) (initialMemory : Memory.State)
      (continuation :
        ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base)))
      (sourceResult : ExecResult (CertiLean.Runtime.model primitives)),
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty
          (objectEntryState parameter o) code sourceResult →
      ∃ entryLocals rootAllocation traces targetState,
        ClightSemantics.Steps (clightModel program (IsScalarRuntimeLayer.extend base))
            (Clight1FunctionEntry program (IsScalarRuntimeLayer.extend base))
            (.calling (.internal function) [(objectArgument initialMemory o).2] continuation
              (objectArgument initialMemory o).1)
            traces targetState ∧
          ResultRelation program (IsScalarRuntimeLayer.extend base) primitives
            projectionIds continuation.callContinuation entryLocals rootAllocation sourceResult
            targetState

/--
The call of the Clight function `function` of `program` on
`(objectArgument initialMemory o).2` from the memory
`(objectArgument initialMemory o).1` returns the Clight value of `result`,
for every base runtime interface `base`, memory `initialMemory` and
continuation in `clightModel program (IsScalarRuntimeLayer.extend base)`. The
returning state carries `continuation.callContinuation`.
-/
def ObjectReturns (program : CheckedProgram) (function : Clight.Function)
    (o : Option UInt32) (result : CertiLean.Runtime.Scalar) : Prop :=
  ∀ (base : Concrete.Runtime.Interface) (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))),
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel program (IsScalarRuntimeLayer.extend base))
        (Clight1FunctionEntry program (IsScalarRuntimeLayer.extend base))
        (.calling (.internal function) [(objectArgument initialMemory o).2] continuation
          (objectArgument initialMemory o).1)
        traces (.returning (scalarValue result) continuation.callContinuation finalMemory)

/--
An object refinement whose contract holds for `literalPrimitives` and some
projection-helper identifiers gives `ObjectReturns` on every `o` on which the
body returns the scalar `result` under `literalPrimitives`.
-/
theorem ObjectRefines.returns
    {program : CheckedProgram} {function : Clight.Function}
    {parameter : Param .impure} {code : Code .impure}
    {contract : CertiLean.Runtime.Primitives → ProjectionHeaderClight.Identifiers → Prop}
    (refines : ObjectRefines program function parameter code contract)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (holds : contract literalPrimitives projectionIds)
    {o : Option UInt32} {result : CertiLean.Runtime.Scalar}
    {finalState : CertiLean.Runtime.State}
    (execution :
      Exec (CertiLean.Runtime.model literalPrimitives) JoinEnv.empty
        (objectEntryState parameter o) code (.returned (.scalar result) finalState)) :
    ObjectReturns program function o result := by
  intro base initialMemory continuation
  obtain ⟨entryLocals, rootAllocation, traces, targetState, steps, related⟩ :=
    refines base literalPrimitives projectionIds holds o initialMemory continuation _
      execution
  cases targetState with
  | returning value finalContinuation finalMemory =>
      obtain ⟨rfl, finalAllocation, _, _, valueRelated⟩ := related
      have same :=
        valueRelated.representation.target_unique (valueRelation_scalarValue _ result)
      subst same
      exact ⟨traces, finalMemory, steps⟩
  | _ => cases related

/-! ## The body fragment -/

/-- A member of a two-element list is one of its elements. -/
theorem mem_pair {α : Type _} {a b c : α} (member : c ∈ [a, b]) : c = a ∨ c = b := by
  simpa using member

/--
An arm the recursive arm theorems simulate: a `StraightLineReady` body, or a
`let` of the field projection `oproj` of a local with an object-represented
destination, or a `let` of the `unbox` of a local to `UInt32`, before such an
arm.
-/
inductive ObjectArmReady : Code .impure → Prop where
  | straightLine {code : Code .impure} (ready : StraightLineReady code) : ObjectArmReady code
  | projection {declaration : LetDecl .impure} {next : Code .impure} {index : Nat}
      {objectId : FVarId}
      (value : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (nextReady : ObjectArmReady next) :
      ObjectArmReady (.let declaration next)
  | unbox {declaration : LetDecl .impure} {next : Code .impure} {valueId : FVarId}
      (value : declaration.value = .unbox valueId)
      (type : declaration.type = ImpureType.uint32)
      (nextReady : ObjectArmReady next) :
      ObjectArmReady (.let declaration next)

namespace Closing

/-! ## The function arities of the emitter context -/

/-- Whether the emitter supports an impure type (`Direct.ofImpureType?` reads a C type). -/
def typeCheck (type : Expr) : Bool :=
  (Direct.ofImpureType? type).isSome

/-- `typeCheck` is sound: the type is one of the supported types. -/
theorem typeReady_of_typeCheck {type : Expr} (checked : typeCheck type = true) :
    Readiness.TypeReady type := by
  -- Over `ofImpureType?`'s own match, not the `ImpureType` patterns, whose match equations stay out of the closure.
  unfold typeCheck Direct.ofImpureType? at checked
  supported_cases at checked <;> first | exact ⟨_, rfl⟩ | cases checked

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesDecEq

/-- Whether a signature is named `name` and has supported result and parameter types; the names are compared by the
UTF-8 bytes of their components (`EmitC.Utf8.Name.bytesDecEq`). -/
def signatureCheck (name : Name) (signature : Signature .impure) : Bool :=
  decide (signature.name = name) && typeCheck signature.type &&
    signature.params.toList.all fun parameter => typeCheck parameter.type

end ByteComparisons

/-- `signatureCheck` is sound. -/
theorem signatureTypesReady_of_signatureCheck {name : Name} {signature : Signature .impure}
    (checked : signatureCheck name signature = true) :
    signature.name = name ∧ Readiness.SignatureTypesReady signature := by
  simp only [signatureCheck, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact ⟨checked.1.1, typeReady_of_typeCheck checked.1.2,
    every_of_all (fun _ passed => typeReady_of_typeCheck passed) checked.2⟩

/-- The arity of the function `name` in the emitter context `context`, when `context` resolves
it with a signature that `signatureCheck` accepts. -/
def lineArity (context : Direct.Context) (name : Name) : Option Nat :=
  match context.functionInfo name with
  | some info => if signatureCheck name info.signature then some info.signature.params.size
      else none
  | none => none

/-- An emitter context covers every global table whose function arities are those of
`lineArity`. -/
theorem contextCoversGlobals_of_functionArity {context : Direct.Context} {globals : GlobalInfo}
    (arities : globals.functionArity = lineArity context) :
    Readiness.ContextCoversGlobals context globals where
  function name arity found := by
    rw [arities] at found
    unfold lineArity at found
    split at found
    · next info lookup =>
        split at found
        · next checked =>
            obtain ⟨named, typesReady⟩ := signatureTypesReady_of_signatureCheck checked
            exact ⟨info, lookup, named, Option.some.inj found, typesReady⟩
        · cases found
    · cases found

/-! ## The bodies of the validator route -/

/--
A body of the validator route: a body of the fragment `casesLine` in the emitter context
`directContext` (`CasesLineReady`), or a `let` of the field projection `oproj` of a local with an
object-represented destination, a `let` of the `unbox` of a local to `UInt32`, a `let` of a
partial application `pap` of a function of `directContext` with fewer arguments than its arity
`lineArity`, a `let` of a constructor `ctor` within the limits `RuntimeLimits.lean64` with one
argument per field, an increment `inc`, or a `let` of the `box` of a local of a scalar type that
Lean boxes (`BoxingScalarType`), before such a body.
-/
inductive ProjectedLineReady (directContext : Direct.Context) : Code .impure → Prop where
  | casesLine {code : Code .impure} (ready : CasesLineReady directContext code) :
      ProjectedLineReady directContext code
  | projection {declaration : LetDecl .impure} {next : Code .impure} {index : Nat}
      {objectId : FVarId}
      (value : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (nextReady : ProjectedLineReady directContext next) :
      ProjectedLineReady directContext (.let declaration next)
  | unbox {declaration : LetDecl .impure} {next : Code .impure} {valueId : FVarId}
      (value : declaration.value = .unbox valueId)
      (type : declaration.type = ImpureType.uint32)
      (nextReady : ProjectedLineReady directContext next) :
      ProjectedLineReady directContext (.let declaration next)
  | partialApplication {declaration : LetDecl .impure} {next : Code .impure}
      {functionName : Name} {arguments : Array (Arg .impure)}
      (value : declaration.value = .pap functionName arguments)
      (arity : ∃ n, lineArity directContext functionName = some n ∧ arguments.size < n)
      (nextReady : ProjectedLineReady directContext next) :
      ProjectedLineReady directContext (.let declaration next)
  | constructor {declaration : LetDecl .impure} {next : Code .impure} {info : CtorInfo}
      {arguments : Array (Arg .impure)}
      (value : declaration.value = .ctor info arguments)
      (ready : CtorReady RuntimeLimits.lean64 info)
      (size : arguments.size = info.size)
      (nextReady : ProjectedLineReady directContext next) :
      ProjectedLineReady directContext (.let declaration next)
  | increment {objectId : FVarId} {count : Nat} {check persistent : Bool} {next : Code .impure}
      (nextReady : ProjectedLineReady directContext next) :
      ProjectedLineReady directContext (.inc objectId count check persistent next)
  | box {declaration : LetDecl .impure} {next : Code .impure} {boxedType : Expr}
      {valueId : FVarId}
      (value : declaration.value = .box boxedType valueId)
      (boxing : BoxingScalarType boxedType)
      (nextReady : ProjectedLineReady directContext next) :
      ProjectedLineReady directContext (.let declaration next)

namespace ProjectedLineReady

/--
Whether a body is a chain of increments and of `let`s of field projections with an object type,
of `unbox`es to `UInt32`, of partial applications below the arity `lineArity directContext` of
their function, of constructors within the limits `RuntimeLimits.lean64` with one argument per
field and of `box`es of a scalar type that Lean boxes (`boxingScalarType?`), followed by a body of
the fragment `casesLine` in the emitter context `directContext`.
-/
def check (directContext : Direct.Context) : Code .impure → Bool
  | .let declaration next =>
      match declaration.value with
      | .oproj _ _ => Direct.isObjectType declaration.type && check directContext next
      | .unbox _ =>
          ScalarRow.ofImpureType? declaration.type == some .uint32 && check directContext next
      | .pap functionName arguments =>
          (match lineArity directContext functionName with
            | some arity => decide (arguments.size < arity)
            | none => false) && check directContext next
      | .ctor info arguments =>
          decide (info.cidx ≤ RuntimeLimits.lean64.maxCtorTag) &&
            decide (info.size < RuntimeLimits.lean64.maxCtorFields) &&
            decide (RuntimeLimits.lean64.wordBytes * info.usize + info.ssize <
              RuntimeLimits.lean64.maxCtorScalarBytes) &&
            arguments.size == info.size && check directContext next
      | .box boxedType _ => boxingScalarType? boxedType && check directContext next
      | _ => Fragment.casesLine.accepts directContext (.let declaration next)
  | .inc _ _ _ _ next _ => check directContext next
  | code => Fragment.casesLine.accepts directContext code

/-- Whether a body has an increment among its leading `let`s: the selection gives such a body to
the line route first when the line route takes it. -/
def hasIncrement : Code .impure → Bool
  | .let _ next => hasIncrement next
  | .inc .. => true
  | _ => false

/-- Whether a body has a constructor among its leading `let`s and increments: the selection gives
such a body to the line route first when the line route takes it. -/
def hasConstructor : Code .impure → Bool
  | .let declaration next =>
      match declaration.value with
      | .ctor .. => true
      | _ => hasConstructor next
  | .inc _ _ _ _ next _ => hasConstructor next
  | _ => false

/-- Whether a body has a `box` among its leading `let`s and increments: the selection gives such a
body to the line route first when the line route takes it. -/
def hasBox : Code .impure → Bool
  | .let declaration next =>
      match declaration.value with
      | .box .. => true
      | _ => hasBox next
  | .inc _ _ _ _ next _ => hasBox next
  | _ => false

/-- Whether a body has a partial application among its leading `let`s, increments and
decrements: the line route takes no such body, and the selection gives it to the validator route
also when its parameters are those of a plain fragment. -/
def hasPartialApplication : Code .impure → Bool
  | .let declaration next =>
      match declaration.value with
      | .pap .. => true
      | _ => hasPartialApplication next
  | .inc _ _ _ _ next _ => hasPartialApplication next
  | .dec _ _ _ _ _ next _ => hasPartialApplication next
  | _ => false

section ByteComparisons

attribute [local instance high] EmitC.Utf8.FVarId.bytesBEq

/-- Whether the local that each `box` among the leading `let`s and increments of a body reads is in
`bound` or bound by an earlier one of these `let`s. The variables are compared by the UTF-8 bytes
of their names (`EmitC.Utf8.FVarId.bytesBEq`). -/
def boxesBound : List FVarId → Code .impure → Bool
  | bound, .let declaration next =>
      (match declaration.value with
        | .box _ valueId => bound.contains valueId
        | _ => true) && boxesBound (declaration.fvarId :: bound) next
  | bound, .inc _ _ _ _ next _ => boxesBound bound next
  | _, _ => true

end ByteComparisons

/-- `boxesBound` passes to the continuation of a `let`, with its variable bound. -/
theorem boxesBound_next {bound : List FVarId} {declaration : LetDecl .impure}
    {next : Code .impure} (boxes : boxesBound bound (.let declaration next) = true) :
    boxesBound (declaration.fvarId :: bound) next = true := by
  simp only [boxesBound, Bool.and_eq_true] at boxes
  exact boxes.2

/-- The local that a `box` that passes `boxesBound` reads is in `bound`. -/
theorem boxesBound_box {bound : List FVarId} {declaration : LetDecl .impure}
    {next : Code .impure} {boxedType : Expr} {valueId : FVarId}
    (value : declaration.value = .box boxedType valueId)
    (boxes : boxesBound bound (.let declaration next) = true) : valueId ∈ bound := by
  simp only [boxesBound, value, Bool.and_eq_true, EmitC.Utf8.FVarId.contains_bytesBEq] at boxes
  exact List.contains_iff_mem.mp boxes.1

/-- A straight-line body has no `box`: it passes `boxesBound` from every list. -/
theorem boxesBound_of_straightLine {code : Code .impure} (ready : StraightLineReady code) :
    ∀ {bound : List FVarId}, boxesBound bound code = true := by
  induction ready with
  | «return» _ => intro bound; rfl
  | erased value _ _ next | natural value _ _ _ next | scalar value _ _ next =>
      intro bound
      simp only [boxesBound, value, Bool.true_and]
      exact next

variable {context : Direct.Context}

/-- `check` is sound. -/
theorem of_check : {code : Code .impure} → check context code = true →
    ProjectedLineReady context code
  | .let declaration next, checked => by
      unfold check at checked
      split at checked
      · next value =>
          simp only [Bool.and_eq_true] at checked
          exact .projection value checked.1 (of_check checked.2)
      · next value =>
          simp only [Bool.and_eq_true, beq_iff_eq] at checked
          exact .unbox value (ScalarRow.eq_of_ofImpureType? checked.1) (of_check checked.2)
      · next functionName arguments value =>
          simp only [Bool.and_eq_true] at checked
          obtain ⟨below, rest⟩ := checked
          split at below
          · next arity found =>
              exact .partialApplication value ⟨arity, found, of_decide_eq_true below⟩
                (of_check rest)
          · cases below
      · next info arguments value =>
          simp only [Bool.and_eq_true, beq_iff_eq] at checked
          obtain ⟨⟨⟨⟨tag, fields⟩, scalars⟩, size⟩, rest⟩ := checked
          exact .constructor value
            ⟨of_decide_eq_true tag, of_decide_eq_true fields, of_decide_eq_true scalars⟩ size
            (of_check rest)
      · next boxedType valueId value =>
          simp only [Bool.and_eq_true] at checked
          exact .box value checked.1 (of_check checked.2)
      · exact .casesLine (Fragment.casesLine_of_accepts (fragment := .casesLine) checked)
  | .inc _ _ _ _ next _, checked =>
      .increment (of_check (code := next) (by simpa only [check] using checked))
  | .return _, checked | .cases _, checked | .fun .., checked | .jp .., checked
  | .jmp .., checked | .unreach _, checked | .oset .., checked | .uset .., checked
  | .sset .., checked | .setTag .., checked | .dec .., checked
  | .del .., checked =>
      .casesLine (Fragment.casesLine_of_accepts (fragment := .casesLine) checked)

/-- A body of the validator route has no join point. -/
theorem emitJoinPoints_eq {code : Code .impure} (ready : ProjectedLineReady context code) :
    Direct.emitJoinPoints context code = .ok [] := by
  induction ready with
  | casesLine ready => exact ready.emitJoinPoints_eq
  | projection _ _ _ nextJoins | unbox _ _ _ nextJoins | partialApplication _ _ _ nextJoins
  | constructor _ _ _ _ nextJoins | increment _ nextJoins | box _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins

/-- A body of the validator route makes no self call. -/
theorem selfCallsReady {currentFunction : Name} {currentParameters : List (Param .impure)}
    {code : Code .impure} (ready : ProjectedLineReady context code) :
    Readiness.CodeSelfCallsReady currentFunction currentParameters code := by
  induction ready with
  | casesLine ready => exact CasesLineReady.selfCallsReady ready
  | projection value _ _ next | unbox value _ _ next | partialApplication value _ _ next
  | constructor value _ _ _ next | box value _ _ next =>
      exact .letDecl (by rw [value]; trivial) next
  | increment _ next => exact .increment next

/--
Whether the function of each partial application of the leading `let`s, increments and
decrements of a body resolves in the emitter context `directContext` (`Direct.requireFunction`) to
a C name with an identifier in `clightContext` that is no parameter or variable of the Clight
function `function`.
-/
def localCheck (directContext : Direct.Context) (clightContext : ToClight.Context)
    (function : Clight.Function) : Code .impure → Bool
  | .let declaration next =>
      (match declaration.value with
        | .pap functionName _ =>
            match Direct.requireFunction directContext functionName with
            | .ok info =>
                match clightContext.identifier info.cName with
                | some identifier =>
                    decide (identifier ∉ (function.parameters ++ function.variables).map Prod.fst)
                | none => false
            | .error _ => false
        | _ => true) && localCheck directContext clightContext function next
  | .inc _ _ _ _ next _ => localCheck directContext clightContext function next
  | .dec _ _ _ _ _ next _ => localCheck directContext clightContext function next
  | _ => true

/-- A body of the validator route whose partial applications pass `localCheck` meets the
function-local partial-application obligations of the Clight function `function`. -/
theorem localPartialApplicationsReady {directContext : Direct.Context}
    {clightContext : ToClight.Context} {function : Clight.Function}
    {code : Code .impure} (ready : ProjectedLineReady context code) :
    localCheck directContext clightContext function code = true →
      Nonempty (PartialApplicationLocalReadiness.CodeReady directContext
        clightContext function code) := by
  induction ready with
  | casesLine ready => exact fun _ => CasesLineReady.localPartialApplicationsReady ready
  | projection value _ _ next | unbox value _ _ next | constructor value _ _ _ next
  | box value _ _ next =>
      intro checked
      simp only [localCheck, Bool.and_eq_true] at checked
      obtain ⟨rest⟩ := next checked.2
      exact ⟨.letDecl (by rw [value]; exact ()) rest⟩
  | partialApplication value _ _ next =>
      intro checked
      simp only [localCheck, Bool.and_eq_true] at checked
      obtain ⟨entry, restChecked⟩ := checked
      obtain ⟨rest⟩ := next restChecked
      rw [value] at entry
      dsimp only at entry
      split at entry
      · next info emission =>
          split at entry
          · next identifier resolution =>
              exact ⟨.letDecl (by
                rw [value]
                exact ⟨info, emission, identifier, resolution, of_decide_eq_true entry⟩) rest⟩
          · cases entry
      · cases entry
  | increment _ next =>
      intro checked
      obtain ⟨rest⟩ := next (by simpa only [localCheck] using checked)
      exact ⟨.increment rest⟩

/-- `lexicalCheck` is sound for the bodies of the validator route whose `box`es read bound locals
(`boxesBound`), with globals that record the arities `lineArity context` of the functions of the
partial applications. -/
theorem codeReady_of_lexicalCheck {globals : GlobalInfo} {code : Code .impure}
    (ready : ProjectedLineReady context code)
    (arities : ∀ {name : Name} {arity : Nat}, lineArity context name = some arity →
      globals.functionArity name = some arity) :
    ∀ {scope : Scope} {bound : List FVarId},
      (∀ fvarId, scope.used fvarId → fvarId ∈ bound) →
      (∀ fvarId ∈ bound, scope.variables fvarId) →
      boxesBound bound code = true →
      lexicalCheck globals bound code = true →
      CodeReady globals RuntimeLimits.lean64 scope code := by
  induction ready with
  | casesLine ready =>
      intro scope bound used variables _ checked
      exact EndToEnd.codeReady_of_lexicalCheck ready used variables checked
  | projection value _ _ next =>
      intro scope bound used variables boxes checked
      simp only [lexicalCheck, Bool.and_eq_true, Bool.not_eq_true'] at checked
      have read := checked.1.2
      rw [value, valueBound_eq] at read
      exact codeReady_let_of_next
        (by rw [value]; exact variables _ (List.contains_iff_mem.mp read))
        used variables checked.1.1.1
        fun used variables => next used variables (boxesBound_next boxes) checked.2
  | unbox value type _ next =>
      intro scope bound used variables boxes checked
      simp only [lexicalCheck, Bool.and_eq_true, Bool.not_eq_true'] at checked
      have read := checked.1.2
      rw [value, valueBound_eq] at read
      exact codeReady_let_of_next
        (by rw [value]; exact ⟨variables _ (List.contains_iff_mem.mp read), by rw [type]; rfl⟩)
        used variables checked.1.1.1
        fun used variables => next used variables (boxesBound_next boxes) checked.2
  | partialApplication value arity _ next =>
      intro scope bound used variables boxes checked
      simp only [lexicalCheck, Bool.and_eq_true, Bool.not_eq_true'] at checked
      have read := checked.1.2
      rw [value, valueBound_eq] at read
      obtain ⟨n, found, below⟩ := arity
      exact codeReady_let_of_next
        (by
          rw [value]
          refine ⟨?_, argsReady_of_argumentsCheck variables read⟩
          rw [arities found]
          exact below)
        used variables checked.1.1.1
        fun used variables => next used variables (boxesBound_next boxes) checked.2
  | constructor value ready size _ next =>
      intro scope bound used variables boxes checked
      simp only [lexicalCheck, Bool.and_eq_true, Bool.not_eq_true'] at checked
      have read := checked.1.2
      rw [value, valueBound_eq] at read
      exact codeReady_let_of_next
        (by rw [value]; exact ⟨ready, size, argsReady_of_argumentsCheck variables read⟩)
        used variables checked.1.1.1
        fun used variables => next used variables (boxesBound_next boxes) checked.2
  | increment _ next =>
      intro scope bound used variables boxes checked
      simp only [lexicalCheck, Bool.and_eq_true] at checked
      simp only [boxesBound] at boxes
      exact .increment (variables _ (List.contains_iff_mem.mp checked.1))
        (next used variables boxes checked.2)
  | box value boxing _ next =>
      intro scope bound used variables boxes checked
      simp only [lexicalCheck, Bool.and_eq_true, Bool.not_eq_true'] at checked
      exact codeReady_let_of_next
        (by rw [value]; exact ⟨variables _ (boxesBound_box value boxes), boxing⟩)
        used variables checked.1.1.1
        fun used variables => next used variables (boxesBound_next boxes) checked.2

/-- `lexicalCheck` from the parameters is sound for the bodies of the validator route whose
`box`es read parameters or earlier locals (`boxesBound`): the body is ready in the scope of the
parameters, with globals that record the arities `lineArity context`. -/
theorem codeReady_of_lexicalCheck_parameters {globals : GlobalInfo} {code : Code .impure}
    (ready : ProjectedLineReady context code)
    (arities : ∀ {name : Name} {arity : Nat}, lineArity context name = some arity →
      globals.functionArity name = some arity)
    {parameters : List (Param .impure)}
    (boxes : boxesBound (parameters.map (·.fvarId)) code = true)
    (checked : lexicalCheck globals (parameters.map (·.fvarId)) code = true) :
    CodeReady globals RuntimeLimits.lean64 (Scope.empty.addParams parameters) code :=
  ready.codeReady_of_lexicalCheck arities
    (fun _ used => (Scope.addParams_used used).resolve_right id)
    (fun _ member => Scope.addParams_variables (.inl member))
    boxes checked

end ProjectedLineReady

end Closing

namespace ObjectArmReady

/--
Whether a body is a chain of `let`s of field projections with an object type
and of `unbox`es to `UInt32`, followed by a body `StraightLineReady.check`
accepts.
-/
def check : Code .impure → Bool
  | .let declaration next =>
      match declaration.value with
      | .oproj _ _ => Direct.isObjectType declaration.type && check next
      | .unbox _ => ScalarRow.ofImpureType? declaration.type == some .uint32 && check next
      | _ => StraightLineReady.check (.let declaration next)
  | code => StraightLineReady.check code

/-- `check` is sound. -/
theorem of_check : {code : Code .impure} → check code = true → ObjectArmReady code
  | .let declaration next, checked => by
      unfold check at checked
      split at checked
      · next value =>
          simp only [Bool.and_eq_true] at checked
          exact .projection value checked.1 (of_check checked.2)
      · next value =>
          simp only [Bool.and_eq_true, beq_iff_eq] at checked
          exact .unbox value (ScalarRow.eq_of_ofImpureType? checked.1) (of_check checked.2)
      · exact .straightLine (StraightLineReady.of_check checked)
  | .return _, checked | .cases _, checked | .fun .., checked | .jp .., checked
  | .jmp .., checked | .unreach _, checked | .oset .., checked | .uset .., checked
  | .sset .., checked | .setTag .., checked | .inc .., checked | .dec .., checked
  | .del .., checked => .straightLine (StraightLineReady.of_check checked)

/-- An arm is a body of the validator route, in every emitter context: its straight-line
tail is in the fragment `casesLine`. -/
theorem toProjectedLineReady {context : Direct.Context} {code : Code .impure}
    (ready : ObjectArmReady code) : Closing.ProjectedLineReady context code := by
  induction ready with
  | straightLine ready =>
      exact .casesLine (CasesLineReady.ofStraightLine (directContext := context) ready)
  | projection value objectType _ next => exact .projection value objectType next
  | unbox value type _ next => exact .unbox value type next

/-- An arm has no nested join point. -/
theorem emitJoinPoints_eq (context : Direct.Context) {code : Code .impure}
    (ready : ObjectArmReady code) : Direct.emitJoinPoints context code = .ok [] :=
  (ready.toProjectedLineReady (context := context)).emitJoinPoints_eq

/-- An arm makes no self call. -/
theorem selfCallsReady {currentFunction : Name} {currentParameters : List (Param .impure)}
    {context : Direct.Context} {code : Code .impure} (ready : ObjectArmReady code) :
    Readiness.CodeSelfCallsReady currentFunction currentParameters code :=
  (ready.toProjectedLineReady (context := context)).selfCallsReady

/-- An arm creates no partial application. -/
theorem partialApplicationsReady {model : ClightSemantics.Model}
    {directContext : Direct.Context} {clightContext : ToClight.Context}
    {context : Direct.Context} {code : Code .impure} (ready : ObjectArmReady code) :
    Nonempty (PartialApplicationReadiness.CodeReady model directContext
      clightContext code) := by
  induction ready with
  | straightLine ready =>
      exact CasesLineReady.partialApplicationsReady
        (CasesLineReady.ofStraightLine (directContext := context) ready)
  | projection value _ _ next | unbox value _ _ next =>
      obtain ⟨rest⟩ := next
      exact ⟨.letDecl (by rw [value]; exact ()) rest⟩

/-- An arm has no function-local partial-application obligation. -/
theorem localPartialApplicationsReady {directContext : Direct.Context}
    {clightContext : ToClight.Context} {function : Clight.Function}
    {context : Direct.Context} {code : Code .impure} (ready : ObjectArmReady code) :
    Nonempty (PartialApplicationLocalReadiness.CodeReady directContext
      clightContext function code) := by
  induction ready with
  | straightLine ready =>
      exact CasesLineReady.localPartialApplicationsReady
        (CasesLineReady.ofStraightLine (directContext := context) ready)
  | projection value _ _ next | unbox value _ _ next =>
      obtain ⟨rest⟩ := next
      exact ⟨.letDecl (by rw [value]; exact ()) rest⟩

/-- An arm has no `box`: it passes `Closing.ProjectedLineReady.boxesBound` from every list. -/
theorem boxesBound {code : Code .impure} (ready : ObjectArmReady code) :
    ∀ {bound : List FVarId}, Closing.ProjectedLineReady.boxesBound bound code = true := by
  induction ready with
  | straightLine ready => exact Closing.ProjectedLineReady.boxesBound_of_straightLine ready
  | projection value _ _ next | unbox value _ _ next =>
      intro bound
      simp only [Closing.ProjectedLineReady.boxesBound, value, Bool.true_and]
      exact next

/-- `lexicalCheck` is sound for arms: an arm is a body of the validator route in an emitter
context that resolves no function, whose arities `lineArity` are none, and it has no `box`. -/
theorem codeReady_of_lexicalCheck {globals : GlobalInfo} {context : Direct.Context}
    {code : Code .impure} (ready : ObjectArmReady code) :
    ∀ {scope : Scope} {bound : List FVarId},
      (∀ fvarId, scope.used fvarId → fvarId ∈ bound) →
      (∀ fvarId ∈ bound, scope.variables fvarId) →
      lexicalCheck globals bound code = true →
      CodeReady globals RuntimeLimits.lean64 scope code := fun used variables checked =>
  (ready.toProjectedLineReady (context := { context with functionInfo := fun _ => none
    })).codeReady_of_lexicalCheck (fun found => by simp [Closing.lineArity] at found) used
    variables ready.boxesBound checked

/--
An arm has a recursive simulation at the generated-main projection
identifiers, under the facts of the straight-line, field-projection and
`unbox` edges: the checked program is the assembled program of `certified` and
defines the source-stage helpers of the replacement header (`certificate`)
with the generated-main layout (`composites_eq`), the emitter context is that
of `functionDeclaration`, the emitted function shadows no runtime helper, the
header supplies `lean_box` and the literal boundaries, and the literal, box and
unbox steps of the primitive set are steps of the concrete relations.
-/
theorem armRecursive
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {functionDeclaration : Decl .impure} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context) directContext lowered.function)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    {code : Code .impure} (ready : ObjectArmReady code) :
    LocatedRecursive program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      continuation continuation targetLocals rootAllocation sourceJoins sourceResult code := by
  induction ready with
  | straightLine ready =>
      intro _ _ _ _ _ located typed extension execution
      exact LocatedEntryRelation.straightLineRecursive (certified := certified)
        (functionDeclaration := functionDeclaration) checkedProgramInput directContext_eq
        functionNames boxHeader literalHeader literalRefinement ready located typed extension
        execution
  | projection value objectType _ next =>
      exact LocatedRecursiveWith.projectionLet (frame := none) (invariant := none) certificate
        composites_eq functionNames compatibility value objectType trivial next
  | unbox value type _ next =>
      exact LocatedRecursiveWith.unboxLet (frame := none) (invariant := none) certificate
        functionNames boxing .uint32 value type trivial next

end ObjectArmReady

/-- The classes of object-tag bodies the object closing theorem covers. -/
inductive ObjectFragment where
  /-- A two-constructor `cases` on an object with `StraightLineReady` arms. -/
  | tag
  /-- A two-constructor `cases` on an object with `ObjectArmReady` arms. -/
  | field
  deriving Repr

/--
The contract of the object-tag closing theorem for `ObjectArmReady` arms: the
literal steps of the primitive set are steps of the concrete literal relation,
its box and unbox steps are steps of the concrete boxing relations
(`BoxingRefinement`), and the projection-helper identifiers are those of the
generated-main header.
-/
def ObjectFieldContract (primitives : CertiLean.Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers) : Prop :=
  CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64 ∧
    CertiLean.Runtime.BoxingRefinement primitives ∧
    projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection

namespace ObjectFragment

/-- The contract of a fragment: `ObjectTagContract` for `tag`, `ObjectFieldContract` for
`field`. -/
def Contract : ObjectFragment → CertiLean.Runtime.Primitives →
    ProjectionHeaderClight.Identifiers → Prop
  | .tag => ObjectTagContract
  | .field => ObjectFieldContract

/-- The arms of a fragment: `StraightLineReady` for `tag`, `ObjectArmReady` for `field`. -/
def Arm : ObjectFragment → Code .impure → Prop
  | .tag, code => StraightLineReady code
  | .field, code => ObjectArmReady code

/-- The check of `Arm`. -/
def armCheck : ObjectFragment → Code .impure → Bool
  | .tag, code => StraightLineReady.check code
  | .field, code => ObjectArmReady.check code

/--
`armCheck` is sound: for every fragment `fragment` and code `code`, `fragment.armCheck code = true`
implies `fragment.Arm code`.
-/
theorem arm_of_armCheck : ∀ {fragment : ObjectFragment} {code : Code .impure},
    fragment.armCheck code = true → fragment.Arm code
  | .tag, _, checked => StraightLineReady.of_check checked
  | .field, _, checked => ObjectArmReady.of_check checked

/-- The arms of every fragment are `ObjectArmReady`. -/
theorem objectArmReady : ∀ {fragment : ObjectFragment} {code : Code .impure},
    fragment.Arm code → ObjectArmReady code
  | .tag, _, ready => .straightLine ready
  | .field, _, ready => ready

/--
`literalPrimitives`, whose literal, box and unbox relations are the concrete
ones, meets the contract of every fragment at the generated-main projection
identifiers.
-/
theorem contract_literalPrimitives : ∀ fragment : ObjectFragment,
    fragment.Contract literalPrimitives Program.GeneratedMainInlineHeader.identifiers.projection
  | .tag => fun _ _ _ _ literal => literal
  | .field => ⟨fun _ _ _ _ literal => literal, ⟨fun _ _ _ _ _ box => box,
      fun _ _ _ _ _ unbox => unbox⟩, rfl⟩

end ObjectFragment

/--
A body that is a two-constructor `cases` on a local whose type in the emitter
context `directContext` is an object type, with arms of the fragment
`fragment` (`ObjectFragment.Arm`).
-/
inductive ObjectTagReady (fragment : ObjectFragment) (directContext : Direct.Context) :
    Code .impure → Prop where
  | intro {typeName : Name} {resultType : Expr} {discriminant : FVarId}
      {firstInfo secondInfo : CtorInfo} {firstBody secondBody : Code .impure}
      {discriminantType : Expr}
      (lookup : directContext.localType discriminant = some discriminantType)
      (objectType : Direct.isObjectType discriminantType = true)
      (firstReady : fragment.Arm firstBody)
      (secondReady : fragment.Arm secondBody) :
      ObjectTagReady fragment directContext
        (.cases (.mk typeName resultType discriminant
          ⟨[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]⟩))

namespace ObjectTagReady

/-- The check of `ObjectTagReady`. -/
def check (fragment : ObjectFragment) (directContext : Direct.Context) : Code .impure → Bool
  | .cases (.mk _ _ discriminant ⟨[.ctorAlt _ firstBody _, .ctorAlt _ secondBody _]⟩) =>
      (match directContext.localType discriminant with
        | some type => Direct.isObjectType type
        | none => false) &&
        fragment.armCheck firstBody && fragment.armCheck secondBody
  | _ => false

/-- `check` is sound. -/
theorem of_check {fragment : ObjectFragment} {directContext : Direct.Context}
    {code : Code .impure} (checked : check fragment directContext code = true) :
    ObjectTagReady fragment directContext code := by
  unfold check at checked
  split at checked
  · simp only [Bool.and_eq_true] at checked
    obtain ⟨⟨objectType, first⟩, second⟩ := checked
    split at objectType
    · next type lookup =>
        exact .intro lookup objectType (ObjectFragment.arm_of_armCheck first)
          (ObjectFragment.arm_of_armCheck second)
    · cases objectType
  · cases checked

/--
The fragment `certilean` uses for an object-tag body: `tag` when
`check .tag` accepts it, and `field` otherwise.
-/
def select (directContext : Direct.Context) (code : Code .impure) : ObjectFragment :=
  if check .tag directContext code then .tag else .field

/-- A body certified by `ObjectTagReady` is a `cases` block whose arms are `ObjectArmReady`. -/
theorem armsReady {fragment : ObjectFragment} {directContext : Direct.Context}
    {code : Code .impure} (ready : ObjectTagReady fragment directContext code) :
    ∃ typeName resultType discriminant alternatives,
      code = .cases (.mk typeName resultType discriminant ⟨alternatives⟩) ∧
        ∀ alternative ∈ alternatives, ObjectArmReady alternative.getCode := by
  cases ready with
  | intro _ _ firstReady secondReady =>
      refine ⟨_, _, _, _, rfl, fun alternative member => ?_⟩
      rcases mem_pair member with rfl | rfl
      · exact ObjectFragment.objectArmReady firstReady
      · exact ObjectFragment.objectArmReady secondReady

/-- A body certified by `ObjectTagReady` makes no self call. -/
theorem selfCallsReady {currentFunction : Name} {currentParameters : List (Param .impure)}
    {fragment : ObjectFragment} {directContext : Direct.Context} {code : Code .impure}
    (ready : ObjectTagReady fragment directContext code) :
    Readiness.CodeSelfCallsReady currentFunction currentParameters code := by
  obtain ⟨_, _, _, _, rfl, arms⟩ := ready.armsReady
  exact .cases fun alternative member =>
    CasesLineReady.altSelfCallsReady
      (ObjectArmReady.selfCallsReady (context := directContext) (arms alternative member))

/-- A body certified by `ObjectTagReady` creates no partial application. -/
theorem partialApplicationsReady {model : ClightSemantics.Model}
    {directContext : Direct.Context} {clightContext : ToClight.Context}
    {fragment : ObjectFragment} {context : Direct.Context} {code : Code .impure}
    (ready : ObjectTagReady fragment context code) :
    Nonempty (PartialApplicationReadiness.CodeReady model directContext
      clightContext code) := by
  obtain ⟨_, _, _, _, rfl, arms⟩ := ready.armsReady
  obtain ⟨alternatives⟩ := CasesLineReady.altsPartialApplicationsReady fun alternative member =>
    ObjectArmReady.partialApplicationsReady (context := context) (arms alternative member)
  exact ⟨.cases alternatives⟩

/-- A body certified by `ObjectTagReady` has no function-local partial-application
obligation. -/
theorem localPartialApplicationsReady {directContext : Direct.Context}
    {clightContext : ToClight.Context} {function : Clight.Function}
    {fragment : ObjectFragment} {context : Direct.Context} {code : Code .impure}
    (ready : ObjectTagReady fragment context code) :
    Nonempty (PartialApplicationLocalReadiness.CodeReady directContext
      clightContext function code) := by
  obtain ⟨_, _, _, _, rfl, arms⟩ := ready.armsReady
  obtain ⟨alternatives⟩ :=
    CasesLineReady.altsLocalPartialApplicationsReady fun alternative member =>
      ObjectArmReady.localPartialApplicationsReady (context := context) (arms alternative member)
  exact ⟨.cases alternatives⟩

/--
A body certified by `ObjectTagReady` that passes `lexicalCheck` from its
parameters is ready from the scope of its parameters.
-/
theorem codeReady {globals : GlobalInfo} {fragment : ObjectFragment}
    {directContext : Direct.Context} {code : Code .impure}
    (ready : ObjectTagReady fragment directContext code) {parameters : List (Param .impure)}
    (checked : lexicalCheck globals (parameters.map (·.fvarId)) code = true) :
    CodeReady globals RuntimeLimits.lean64 (Scope.empty.addParams parameters) code := by
  obtain ⟨_, _, _, alternatives, rfl, arms⟩ := ready.armsReady
  have used : ∀ fvarId, (Scope.empty.addParams parameters).used fvarId →
      fvarId ∈ parameters.map (·.fvarId) :=
    fun _ used => (Scope.addParams_used used).resolve_right id
  have variables : ∀ fvarId ∈ parameters.map (·.fvarId),
      (Scope.empty.addParams parameters).variables fvarId :=
    fun _ member => Scope.addParams_variables (.inl member)
  simp only [lexicalCheck, lexicalCheckAlternatives, Bool.and_eq_true] at checked
  obtain ⟨⟨discriminant, casesChecked⟩, alternativesChecked⟩ := checked
  refine .cases (variables _ (List.contains_iff_mem.mp discriminant))
    (casesReady_of_casesCheck casesChecked) ?_
  intro alternative member
  have alternativeChecked := lexicalCheckAlternativeList_of_mem alternativesChecked _ member
  cases alternative with
  | alt _ _ _ pure => cases pure
  | ctorAlt info code =>
      simp only [lexicalCheckAlternative, Bool.and_eq_true] at alternativeChecked
      exact .constructor (ctorReady_of_ctorCheck alternativeChecked.1)
        (ObjectArmReady.codeReady_of_lexicalCheck (context := directContext) (arms _ member)
          used variables alternativeChecked.2)
  | default code =>
      simp only [lexicalCheckAlternative] at alternativeChecked
      exact .default (ObjectArmReady.codeReady_of_lexicalCheck (context := directContext)
        (arms _ member) used variables alternativeChecked)

end ObjectTagReady

/-! ## The object parameter -/

/-- Whether a Clight type is `lean_object *` in the LP64 context. -/
def isObjectCType : Clight.CType → Bool
  | .pointer (.struct name structAttributes) pointerAttributes =>
      name == LP64ClightContext.sourceIdentifier "lean_object" &&
        structAttributes == Clight.noAttr && pointerAttributes == Clight.noAttr
  | _ => false

/-- `isObjectCType` is sound. -/
theorem eq_of_isObjectCType {type : Clight.CType} (accepted : isObjectCType type = true) :
    type = objectType := by
  unfold isObjectCType at accepted
  split at accepted
  · simp only [Bool.and_eq_true, beq_iff_eq] at accepted
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := accepted
    rfl
  · cases accepted

/-- The LP64 lowering of `lean_object *` is `objectType`. -/
theorem ofType_leanObjectPointer :
    ToClight.ofType LP64ClightContext.context Surface.CType.leanObjectPointer =
      .ok objectType := by
  kernel_rfl

/--
The object parameter `parameter` is ready for the C parameter `target` in the
lowering locals `locals`: its type in the emitter context is an object type,
it is emitted as the local `name` of type `lean_object *`, `name` is bound in
`locals` to a variable of type `objectType` with the identifier of `target`,
and `target` has type `objectType`.
-/
def ObjectParameterReady (directContext : Direct.Context) (locals : List ToClight.LocalBinding)
    (parameter : Param .impure) (target : Clight.Ident × Clight.CType) : Prop :=
  ∃ (type : Expr) (name : String) (binding : ToClight.LocalBinding),
    directContext.localType parameter.fvarId = some type ∧
    Direct.isObjectType type = true ∧
    directContext.local parameter.fvarId = .ok (.local name Surface.CType.leanObjectPointer) ∧
    ToClight.findLocal? name locals = some binding ∧
    binding.identifier = target.1 ∧ binding.type = objectType ∧
    binding.kind = .variable ∧ target.2 = objectType

/-- The check of `ObjectParameterReady`. -/
def objectParameterReady (directContext : Direct.Context) (locals : List ToClight.LocalBinding)
    (parameter : Param .impure) (target : Clight.Ident × Clight.CType) : Bool :=
  match directContext.localType parameter.fvarId, directContext.local parameter.fvarId with
  | some type, .ok (.local name _) =>
      Direct.isObjectType type &&
        match ToClight.findLocal? name locals with
        | some binding =>
            binding.identifier == target.1 && isObjectCType binding.type &&
              binding.kind == .variable && isObjectCType target.2
        | none => false
  | _, _ => false

/-- `objectParameterReady` is sound. -/
theorem of_objectParameterReady {directContext : Direct.Context}
    {locals : List ToClight.LocalBinding} {parameter : Param .impure}
    {target : Clight.Ident × Clight.CType}
    (checked : objectParameterReady directContext locals parameter target = true) :
    ObjectParameterReady directContext locals parameter target := by
  unfold objectParameterReady at checked
  split at checked
  · next type name surfaceType localType emitted =>
      simp only [Bool.and_eq_true] at checked
      obtain ⟨objectType, bindingChecked⟩ := checked
      have surface_eq := Direct.Context.local_type_of_isObjectType emitted localType objectType
      subst surface_eq
      split at bindingChecked
      · next binding lookup =>
          simp only [Bool.and_eq_true, beq_iff_eq] at bindingChecked
          obtain ⟨⟨⟨identifier_eq, bindingType⟩, kind_eq⟩, targetType⟩ := bindingChecked
          exact ⟨type, name, binding, localType, objectType, emitted, lookup, identifier_eq,
            eq_of_isObjectCType bindingType, kind_eq, eq_of_isObjectCType targetType⟩
      · cases bindingChecked
  · cases checked

/-- The check that there is one parameter and one C parameter and `objectParameterReady`
holds of them. -/
def objectParametersReady (directContext : Direct.Context)
    (locals : List ToClight.LocalBinding) :
    List (Param .impure) → List (Clight.Ident × Clight.CType) → Bool
  | [parameter], [target] => objectParameterReady directContext locals parameter target
  | _, _ => false

/-- `objectParametersReady` is sound. -/
theorem of_objectParametersReady {directContext : Direct.Context}
    {locals : List ToClight.LocalBinding} {parameters : List (Param .impure)}
    {targets : List (Clight.Ident × Clight.CType)}
    (checked : objectParametersReady directContext locals parameters targets = true) :
    ∃ parameter target, parameters = [parameter] ∧ targets = [target] ∧
      ObjectParameterReady directContext locals parameter target := by
  unfold objectParametersReady at checked
  split at checked
  · next parameter target => exact ⟨parameter, target, rfl, rfl, of_objectParameterReady checked⟩
  · cases checked

/-- The source object parameter is read from its generated local at entry. -/
noncomputable def objectReads
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {directContext : Direct.Context} {loweringState : ToClight.State}
    {parameter : Param .impure} {name sourceName : String} {identifier : Clight.Ident}
    (emitted :
      directContext.local parameter.fvarId = .ok (.local name Surface.CType.leanObjectPointer))
    (bindingLookup :
      ToClight.findLocal? name loweringState.locals =
        some ⟨sourceName, identifier, objectType, .variable⟩)
    (o : Option UInt32) (initialMemory : Memory.State)
    {blockAllocation : BlockAllocation}
    {entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {entryMemory : Memory.State}
    (represented : blockAllocation.ValueRelation (objectSource o).2 (objectArgument initialMemory o).2)
    (block : Block)
    (lookup : entryLocals identifier = some (block, objectType))
    (stored :
      Memory.dereference objectType entryMemory block Offset.zero .full
        (objectArgument initialMemory o).2) :
    ScopedCapturedReadBoundary program runtime directContext
      (Scope.empty.addParams [parameter]) loweringState entryLocals entryTemps blockAllocation
      entryMemory (objectEntryState parameter o) where
  capture {_} {_} _ sourceRead := Classical.choice (by
    obtain ⟨rfl, rfl⟩ := objectEntryState_read sourceRead
    exact ⟨{
      sourceName := name
      sourceSurfaceType := Surface.CType.leanObjectPointer
      sourceBinding := ⟨sourceName, identifier, objectType, .variable⟩
      readBlock := block
      targetValue := (objectArgument initialMemory o).2
      argumentEmission := emitted
      sourceBindingLookup := bindingLookup
      sourceTypeTranslation := ofType_leanObjectPointer
      sourceKind := rfl
      sourceLocalLookup := lookup
      valueRelated := represented
      targetObjectCasted := fun _ => objectArgument_casted initialMemory o
      evaluation := .lvalue (.local lookup) stored }⟩)

/-- Two checked programs with the same input are equal. -/
theorem CheckedProgram.eq_of_input : ∀ {left right : CheckedProgram},
    left.input = right.input → left = right
  | ⟨_, composites, check⟩, ⟨_, composites', check'⟩, rfl => by
      have same : composites = composites' := Except.ok.inj (check.symm.trans check')
      subst same
      rfl

/-- The header of `Config.lp64WithFacts true` is the build of the inline-closure header. -/
theorem inlineHeader_eq : ∀ {inlineClosure : Bool}, inlineClosure = true →
    GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context [] =
      .ok (Config.lp64WithFacts inlineClosure).header
  | _, rfl => Config.lp64InlineClosureFacts.header_eq

/-- The header of an input evaluated with the inline-closure header is the build of that header
(`inlineHeader_eq`): such an input is not `filtered` (`Closing.Input.unfiltered_of_inline`). -/
theorem Closing.Input.inlineHeader_build_eq (input : Closing.Input)
    (inline : input.inlineClosure = true) :
    GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context [] =
      .ok input.header := by
  rw [input.header_of_unfiltered (input.unfiltered_of_inline inline)]
  exact inlineHeader_eq inline

/-! ## The body theorem -/

/--
The exact body certificate of a located root whose body is in `ObjectTagReady`
for the fragment `fragment`, over the program the inline-closure header
`header` assembles with the C file of `certified`, under the runtime
`IsScalarRuntimeLayer.extend base`, for a primitive set and projection-helper
identifiers that meet the contract of `fragment`: for `tag`,
`body_of_objectTagStraightLine` with the `lean_obj_tag` slice of that
program; for `field`, `body_of_objectTagRecursive` with the recursive
simulations `ObjectArmReady.armRecursive` of the arms.
-/
theorem objectBodyCertificate
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {main : Clight.Ident} {header : Program.HeaderBoundary}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context header main}
    {program : CheckedProgram} {base : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {blockAllocation : BlockAllocation} {outerMemory : Memory.State}
    {sourceState : CertiLean.Runtime.State} {code : Code .impure}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {emitted :
      EmittedFunctionStartPlacement directContext code LP64ClightContext.context lowered
        continuation}
    (root :
      LocatedRoot program (IsScalarRuntimeLayer.extend base) projectionIds
        directContext lowered continuation entryLocals entryTemps blockAllocation outerMemory
        JoinEnv.empty sourceState code emitted)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context [] = .ok header)
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context) directContext lowered.function)
    {fragment : ObjectFragment} (ready : ObjectTagReady fragment directContext code)
    (contract : fragment.Contract primitives projectionIds)
    (objectTagAbsent : entryLocals Program.GeneratedMainInlineHeader.identifiers.objectTag = none)
    (shapes :
      ∀ fvarId value, sourceState.read fvarId = some value →
        ObjectTagDiscriminant sourceState value)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (sourceExecution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty sourceState code sourceResult) :
    Nonempty
      (BodyCertificate
        (ResultRelation program (IsScalarRuntimeLayer.extend base) primitives
          projectionIds continuation.callContinuation entryLocals blockAllocation)
        directContext LP64ClightContext.context
        (Clight1FunctionEntry program (IsScalarRuntimeLayer.extend base)) lowered
        continuation entryLocals entryTemps outerMemory JoinEnv.empty sourceState code
        sourceResult emitted) := by
  have program_eq :=
    CheckedProgram.eq_of_input (right := certified.lp64_headerCheckedProgram [] headerBuilt)
      checkedProgramInput
  subst program_eq
  obtain ⟨box⟩ := GeneratedMain.InlineRuntimeHeaderClight.boxCertificate_of_build _ _ _ headerBuilt
  obtain ⟨literal⟩ :=
    GeneratedMain.InlineRuntimeHeaderClight.literalCertificate_of_build _ _ _ headerBuilt
  have compatibility :=
    programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
  cases ready with
  | intro lookup objectType firstReady secondReady =>
      cases fragment with
      | tag =>
          exact root.body_of_objectTagStraightLine (certified := certified)
            (functionDeclaration := functionDeclaration) checkedProgramInput directContext_eq
            functionNames box literal contract
            (IsScalarRuntimeLayer.clight1ObjectTagSlice_of_certificate certified [] headerBuilt)
            IsScalarRuntimeLayer.objectTag_identifier
            IsScalarRuntimeLayer.leanObjectType_eq_objectType compatibility
            firstReady secondReady objectTagAbsent lookup objectType (shapes _) sourceTyped
            (BlockAllocation.Extends.refl _) sourceExecution
      | field =>
          have fieldContract : ObjectFieldContract primitives projectionIds := contract
          obtain ⟨literalRefinement, boxing, rfl⟩ := fieldContract
          have firstArm : ObjectArmReady _ := firstReady
          have secondArm : ObjectArmReady _ := secondReady
          have certificate :=
            GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram certified []
              headerBuilt
          exact root.body_of_objectTagRecursive
            (IsScalarRuntimeLayer.clight1ObjectTagSlice_of_certificate certified [] headerBuilt)
            IsScalarRuntimeLayer.objectTag_identifier
            IsScalarRuntimeLayer.leanObjectType_eq_objectType compatibility
            (firstArm.emitJoinPoints_eq _) (secondArm.emitJoinPoints_eq _)
            (firstArm.armRecursive (certified := certified)
              (functionDeclaration := functionDeclaration) checkedProgramInput directContext_eq
              functionNames box literal certificate rfl compatibility literalRefinement boxing)
            (secondArm.armRecursive (certified := certified)
              (functionDeclaration := functionDeclaration) checkedProgramInput directContext_eq
              functionNames box literal certificate rfl compatibility literalRefinement boxing)
            objectTagAbsent lookup objectType (shapes _) sourceTyped
            (BlockAllocation.Extends.refl _) sourceExecution

namespace Closing.Input

variable (input : Input)

/-! ## The check -/

/-- The first parameter of the declaration, its only one when `objectCheck` holds. -/
def parameter : Param .impure :=
  input.parameters.headD default

/--
Whether the parameters lower, the declaration has one parameter and the
Clight function one C parameter, the parameter is ready for it
(`objectParametersReady`), the lowering identifiers agree with the LP64
identifier map, and the body is emitted and lowered.
-/
def objectEntryCheck : Bool :=
  match (input.definition.parameters.mapM (ToClight.addParameter LP64ClightContext.context)).run
      { stringTable := input.stringTable } with
  | .ok (_, parameterState) =>
      objectParametersReady input.directContext parameterState.locals input.parameters
          input.function.parameters &&
        identifiersAgree parameterState && input.bodyCheck parameterState
  | .error _ => false

/-- The readiness check of the object-tag closing theorem for the fragment `fragment`. -/
def objectCheck (fragment : ObjectFragment) : Bool :=
  input.inlineClosure && input.isCode &&
    ObjectTagReady.check fragment input.directContext input.code &&
    lexicalCheckBody input.code (input.parameters.map (·.fvarId)) input.code &&
    input.functionCheck && input.objectEntryCheck && input.namesCheck && input.localNamesCheck

/--
The facts `objectRefines` needs about the emitted function: the input is
evaluated with the inline-closure header; the declaration has the body
`input.code`, which is in `ObjectTagReady fragment` in the emitter context
`input.directContext` and passes `lexicalCheck` from the parameters with the
constructor tags `bodyGlobals input.code`; it is an active function whose C
definition unpacks no parameter; the parameters lower to a lowering state in
which the only parameter `input.parameter` is ready for the only C parameter
(`ObjectParameterReady`) and whose identifiers agree with the LP64 map, and
from which the emitted body lowers; and the C names of the function and of the
local table are distinct.
-/
structure ObjectReady (fragment : ObjectFragment) : Prop where
  inlineClosure : input.inlineClosure = true
  value : input.declaration.value = .code input.code
  accepts : ObjectTagReady.check fragment input.directContext input.code = true
  lexical :
    lexicalCheck (bodyGlobals input.code) (input.parameters.map (·.fvarId)) input.code = true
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
      ∃ target, input.parameters = [input.parameter] ∧ input.function.parameters = [target] ∧
        ObjectParameterReady input.directContext parameterState.locals input.parameter target ∧
      parameterState.SourceIdentifiersAgree LP64ClightContext.context ∧
      ∃ body, Direct.emitCode input.directContext input.code = .ok body ∧
        ∃ statements finalState,
          (ToClight.lowerStatements LP64ClightContext.context [body]).run parameterState =
            .ok (statements, finalState)
  namesNodup : ((input.function.parameters ++ input.function.variables).map Prod.fst).Nodup
  localNamesNodup : ((localCNames input.resolved.internalized.locals).map Prod.snd).Nodup

/--
`objectEntryCheck` is sound: when it holds, the parameters of `input.definition` lower from the
lowering state with the string table `input.stringTable` to a lowering state in which the only
parameter `input.parameter` is ready for the only C parameter (`ObjectParameterReady`) and whose
identifiers agree with the LP64 map, and from which the emitted body of `input.code` lowers.
-/
theorem of_objectEntryCheck (checked : input.objectEntryCheck = true) :
    ∃ parameters parameterState,
      (input.definition.parameters.mapM (ToClight.addParameter LP64ClightContext.context)).run
          { stringTable := input.stringTable } =
        .ok (parameters, parameterState) ∧
      ∃ target, input.parameters = [input.parameter] ∧ input.function.parameters = [target] ∧
        ObjectParameterReady input.directContext parameterState.locals input.parameter target ∧
      parameterState.SourceIdentifiersAgree LP64ClightContext.context ∧
      ∃ body, Direct.emitCode input.directContext input.code = .ok body ∧
        ∃ statements finalState,
          (ToClight.lowerStatements LP64ClightContext.context [body]).run parameterState =
            .ok (statements, finalState) := by
  unfold objectEntryCheck at checked
  split at checked
  · next parameters parameterState lowered =>
      simp only [Bool.and_eq_true] at checked
      obtain ⟨parameter, target, parameters_eq, targets_eq, ready⟩ :=
        of_objectParametersReady checked.1.1
      have parameter_eq : input.parameter = parameter := by
        show input.parameters.headD default = parameter
        rw [parameters_eq]
        rfl
      subst parameter_eq
      exact ⟨parameters, parameterState, lowered, target, parameters_eq, targets_eq, ready,
        sourceIdentifiersAgree_of_check checked.1.2, input.of_bodyCheck checked.2⟩
  · cases checked

/-- `objectCheck` is sound. -/
theorem of_objectCheck {fragment : ObjectFragment} (checked : input.objectCheck fragment = true) :
    input.ObjectReady fragment := by
  simp only [objectCheck, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨inlineClosure, isCode⟩, accepts⟩, lexical⟩, function⟩, entry⟩, names⟩,
    localNames⟩ := checked
  exact {
    inlineClosure
    value := input.value_of_isCode isCode
    accepts
    lexical := lexicalCheck_of_lexicalCheckBody lexical
    function := input.of_functionCheck function
    entry := input.of_objectEntryCheck entry
    namesNodup := nodup_of_natNodupCheck_map _ names
    localNamesNodup := nodup_of_natNodupCheck_map _ localNames }

/--
`of_objectCheck` with the test run on the input with an evaluation equal to its own
(`withEvaluation`), as in `of_check_of_evaluation_eq`.
-/
theorem of_objectCheck_of_evaluation_eq {fragment : ObjectFragment} {evaluation : Evaluation}
    (evaluation_eq : input.evaluation = evaluation)
    (checked : (input.withEvaluation evaluation evaluation_eq).objectCheck fragment = true) :
    input.ObjectReady fragment := by
  have ready := of_objectCheck _ checked
  rwa [withEvaluation_eq] at ready

/-! ## The closing theorem -/

/--
**The Clight function of a ready declaration with an object parameter refines
its impure LCNF body.**

For an input whose `objectCheck fragment` holds (`ObjectReady`), the Clight
function `input.function` of the assembled program `input.program` refines the
body `input.code` with the parameter `input.parameter` under the contract
`fragment.Contract` (`ObjectRefines`): for every base runtime interface
`base`, every primitive set and projection-helper identifiers that meet the
contract (for `tag`, `ObjectTagContract`: literal steps are steps of the
concrete literal relation; for `field`, `ObjectFieldContract`: also box and
unbox steps are steps of the concrete boxing relations, at the generated-main
projection identifiers), every `o : Option UInt32`, memory and
continuation, and every source execution of the body from
`objectEntryState input.parameter o`, the call of the function on
`(objectArgument initialMemory o).2` from the memory
`(objectArgument initialMemory o).1` in
`clightModel input.program (IsScalarRuntimeLayer.extend base)` takes Clight
steps to a state related to the same source result by
`ResultRelation` with the return continuation
`continuation.callContinuation`.
-/
theorem objectRefines {fragment : ObjectFragment} (ready : input.ObjectReady fragment) :
    ObjectRefines input.program input.function input.parameter input.code
      fragment.Contract := by
  intro base primitives projectionIds contract o initialMemory continuation sourceResult
    sourceExecution
  obtain ⟨info, functionInfo, active, unpacked⟩ := ready.function
  obtain ⟨parameters, parameterState, parametersLowering, ⟨targetIdentifier, targetType⟩,
    parameters_eq, targets_eq, ⟨type, name, ⟨sourceName, bindingIdentifier, bindingType,
      bindingKind⟩, localType, objectType_eq, emitted, bindingLookup, identifier_eq,
      bindingType_eq, kind_eq, targetType_eq⟩, identifiersAgree, body, bodyEmission,
    statements, finalState, bodyLowering⟩ := ready.entry
  simp only at identifier_eq bindingType_eq kind_eq targetType_eq
  subst identifier_eq bindingType_eq kind_eq targetType_eq
  have tagReady := ObjectTagReady.of_check ready.accepts
  obtain ⟨unpack, codeStatement, unpack_eq, code_eq, definitionBody⟩ :=
    emitFunctionDefinition_body functionInfo active ready.value input.definition_eq
  have unpack_nil : unpack = [] := Except.ok.inj (unpacked.symm.trans unpack_eq) |>.symm
  have codeStatement_eq : codeStatement = body :=
    Except.ok.inj (code_eq.symm.trans bodyEmission)
  let runtime := IsScalarRuntimeLayer.extend base
  obtain ⟨entryLocals, entryTemps, entryMemory, entry⟩ :=
    Laws.functionEntry_nonempty input.program runtime input.function
      [(objectArgument initialMemory o).2] (objectArgument initialMemory o).1 ready.namesNodup
      (by
        rw [targets_eq]
        intro parameter member
        simp only [List.mem_singleton] at member
        subst member
        exact .pointer _ _)
      (by rw [targets_eq]; rfl)
  have stored :
      ∃ block, entryLocals bindingIdentifier = some (block, objectType) ∧
        Memory.dereference objectType entryMemory block Offset.zero .full
          (objectArgument initialMemory o).2 := by
    cases entry with
    | intro allocatedMemory namesNodup allocation parameterBinding temporaries =>
        rw [targets_eq] at parameterBinding
        cases parameterBinding with
        | cons memory identifier type rest value values block assignedMemory finalMemory
            lookup assignment tail =>
            cases tail
            exact ⟨block, lookup, Memory.assign_readback_of_canonical (chunk := .int64) rfl
              (objectArgument_canonical initialMemory o) assignment⟩
  obtain ⟨block, localLookup, storedValue⟩ := stored
  obtain ⟨blockAllocation, state, represented⟩ :=
    GeneratedFunctionStateRelation.ofSingleObject projectionIds o
      (source := objectEntryState input.parameter o) rfl rfl entry
  let origin :
      LocalBindingOrigin input.directContext LP64ClightContext.context parameterState
        input.parameter.fvarId := {
    sourceName := name
    sourceSurfaceType := Surface.CType.leanObjectPointer
    binding := ⟨sourceName, bindingIdentifier, objectType, .variable⟩
    localEmission := emitted
    bindingLookup := bindingLookup
    typeTranslation := ofType_leanObjectPointer
    variableKind := rfl }
  have emission := Direct.Context.local_type emitted localType
  have sourceTyped :
      SourceStateTyped input.directContext (objectEntryState input.parameter o) := by
    intro fvarId value read
    obtain ⟨rfl, rfl⟩ := objectEntryState_read read
    exact ⟨type, localType, generatedValueType_objectSource emission o⟩
  have shapes :
      ∀ fvarId value, (objectEntryState input.parameter o).read fvarId = some value →
        ObjectTagDiscriminant (objectEntryState input.parameter o) value := by
    intro fvarId value read
    obtain ⟨_, rfl⟩ := objectEntryState_read read
    exact objectEntryState_discriminant _ o
  have lexical := ready.lexical
  rw [parameters_eq] at lexical
  let placement :
      EmittedFunctionStartPlacement input.directContext input.code LP64ClightContext.context
        input.lowered continuation := {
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
  have rootInvariant :
      AllocationRootRuntimeInvariant input.program runtime projectionIds
        input.directContext input.function parameterState entryLocals entryTemps blockAllocation
        entryMemory JoinEnv.empty (objectEntryState input.parameter o) input.code :=
    AllocationRootRuntimeInvariant.ofFunctionEntry [input.parameter] state
      (bodyGlobals input.code) (Readiness.ContextCoversGlobals.ofConstructorTags _ _)
      (tagReady.codeReady lexical) (.cons origin .nil)
      (objectReads emitted bindingLookup o initialMemory represented block localLookup
        storedValue)
      { loweringIdentifiers := identifiersAgree
        localNamesInjective := localNamesInjective_forDeclaration ready.localNamesNodup
        localBlocksInjective := Laws.functionEntryLocalBlocksInjective input.program runtime entry
        functionAllocation :=
          ⟨allocator input.program runtime, [(objectArgument initialMemory o).2],
            (objectArgument initialMemory o).1, entryTemps, entryMemory, entry⟩ }
  have rootEnvironment :
      RootEnvironment input.program runtime projectionIds input.directContext
        input.lowered continuation entryLocals entryTemps blockAllocation JoinEnv.empty
        (objectEntryState input.parameter o) input.code placement
        (fun memory => memory = entryMemory) := {
    entryInvariant := fun _ atEntry => by
      subst atEntry
      exact rootInvariant }
  have functionSection := input.valid.translationUnit.envelope.functionSection
  have member := input.declaration_mem
  obtain ⟨root⟩ :=
    rootEnvironment.toLocatedEntry (outerMemory := entryMemory) rfl
      (baseContext := input.resolved.context input.runtime) (declaration := input.declaration)
      rfl functionInfo active ready.value input.definition_eq
      (functionSection.functionParametersCNamesReady member)
      (functionSection.boxedEntryParametersReady member)
      (functionSection.codeGeneratedLabelsUnique member ready.value)
      LP64ClightContext.sourceIdentifiersInjective
      (functionSection.codeCNamesReady member ready.value)
      (functionSection.codeJoinResolutionReady member ready.value)
      (functionSection.codeJumpTypesReady member ready.value)
      tagReady.selfCallsReady
      tagReady.partialApplicationsReady
      (functionSection.codeObjectRepresentationsReady member ready.value)
      (functionSection.codeScalarBoxingReady member ready.value)
      (functionSection.codeReturnTypesReady member ready.value)
      (PartialApplicationLocalReadiness.Environment.empty
        tagReady.localPartialApplicationsReady)
  let functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel input.program runtime)
        (clightContext := LP64ClightContext.context) input.directContext input.function := {
    code := input.code
    lowered := input.lowered
    continuation := continuation
    placement := placement
    function_eq := rfl
    baseContext := input.resolved.context input.runtime
    declaration := input.declaration
    info := info
    sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
    requireFunction := functionInfo
    active := active
    value_eq := ready.value
    emission := input.definition_eq }
  have objectTagAbsent :=
    functionNames.objectTagLocalAbsent
      ⟨allocator input.program runtime, _, _, entryTemps, entryMemory, entry⟩
      (IsScalarRuntimeLayer.tagIds Program.GeneratedMainInlineHeader.identifiers)
      IsScalarRuntimeLayer.objectTag_identifier
  obtain ⟨certificate⟩ :=
    objectBodyCertificate (certified := input.programCertificate) (functionDeclaration := input.declaration)
      root (input.inlineHeader_build_eq ready.inlineClosure) rfl rfl functionNames tagReady contract
      objectTagAbsent shapes sourceTyped sourceExecution
  obtain ⟨traces, steps⟩ := certificate.internalExecution rfl entry
  exact ⟨entryLocals, _, traces, _, steps, certificate.resultRelated⟩

/--
**The Clight function of a ready declaration with an object parameter returns
the value its body computes.**

For an input whose `objectCheck fragment` holds, when the body returns the
scalar `result` under `literalPrimitives` from
`objectEntryState input.parameter o`, as computed by `run`, the call of
`input.function` on `(objectArgument initialMemory o).2` returns the Clight
value of `result` (`ObjectReturns`), for every base runtime interface, memory
and continuation.
-/
theorem objectReturns {fragment : ObjectFragment} (ready : input.ObjectReady fragment)
    {o : Option UInt32}
    {result : CertiLean.Runtime.Scalar} {finalState : CertiLean.Runtime.State}
    (ran :
      run (objectEntryState input.parameter o) input.code = some (.scalar result, finalState)) :
    ObjectReturns input.program input.function o result :=
  (input.objectRefines ready).returns
    (ObjectFragment.contract_literalPrimitives fragment) (run_sound ran)

/--
`objectReturns` for a body that returns the `UInt32` scalar `value.toNat.toUInt32`, as an
unbox of the tagged value with the payload `value.toNat` does: the call returns the Clight
value of `Scalar.uint32 value`.
-/
theorem objectReturns_uint32 {fragment : ObjectFragment} (ready : input.ObjectReady fragment)
    {o : Option UInt32} {value : UInt32} {finalState : CertiLean.Runtime.State}
    (ran :
      run (objectEntryState input.parameter o) input.code =
        some (.scalar (.uint32 value.toNat.toUInt32), finalState)) :
    ObjectReturns input.program input.function o (.uint32 value) := by
  have returned := input.objectReturns ready ran
  have readBack : value.toNat.toUInt32 = value := UInt32.ofNat_toNat
  rwa [readBack] at returned

end Closing.Input

end CertiLean.EndToEnd
