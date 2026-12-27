/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.Direct.Basic

/-!
# The transparent C emitter: let bodies, tail calls and the body emitters

The second part of `Direct` (`CertiLean.EmitC.Direct`): full, partial and closure
applications, literal values, `emitLet`, self tail calls with their parameter-overwrite checks
(`isTailCall`, `overwritesLaterParameter`, `emitTailCall`), reference-count, scalar-update and
tag statements, the mutual body emitters (`declareVariables`, `emitCases`, `emitBasicBlock`,
`emitJoinPoints`, `emitCode`) and the parameters of a definition (`parameterToSurface`,
`declarationParameters`).
-/

@[expose] public section

namespace CertiLean.EmitC.Direct

open Lean
open Lean.Compiler.LCNF

/-- The statements emitted for `let decl := functionName arguments`, a full application: a call of the extern C
function, the inline expansion of an extern pattern, or an ordinary call or reference of the declaration, assigned to
the binder. The void and erased parameter types are recognized by the UTF-8 bytes of their names
(`Utf8.Expr.bytesIsVoid`, `Utf8.Expr.bytesIsErased`). -/
def emitFullApplication (context : Context) (decl : LetDecl .impure)
    (functionName : Name) (arguments : Array (Arg .impure)) :
    Except Error (List SStatement) := do
  let info ← requireFunction context functionName
  let surfaceArguments ← emitArgs context arguments
  let parameters := info.signature.params.toList
  if parameters.length != surfaceArguments.length then
    throw (.argumentArity functionName parameters.length surfaceArguments.length)
  let value ←
    match info.callMode with
    | .standardExtern cName =>
        let filtered ← filterArguments
          (fun parameter =>
            Utf8.Expr.bytesIsVoid parameter.type || Utf8.Expr.bytesIsErased parameter.type)
          parameters surfaceArguments
        let resultType ← info.resultType
        pure <| externCall cName resultType filtered
    | .inlineExtern pattern =>
        let some certificate :=
            context.inlineExpansion functionName pattern surfaceArguments
          | throw (.missingInlineExpansion functionName pattern)
        pure certificate.expression
    | .ordinary =>
        let reference ← leanFunctionReference info decl.type
        if surfaceArguments.isEmpty then
          pure reference
        else
          let filtered ← filterArguments
            (fun parameter => Utf8.Expr.bytesIsVoid parameter.type)
            parameters surfaceArguments
          let resultType ← ofImpureType decl.type
          pure <| .call reference filtered resultType
  return [← assignment decl value]

/-- The statements emitted for a partial application of `functionName` to `arguments`: a `lean_alloc_closure`
assigned to the binder, then one `lean_closure_set` per argument. -/
def emitPartialApplication (context : Context)
    (decl : LetDecl .impure) (functionName : Name)
    (arguments : Array (Arg .impure)) :
    Except Error (List SStatement) := do
  let info ← requireFunction context functionName
  let surfaceArguments ← emitArgs context arguments
  let function ← functionGlobal info
  let functionPointer :=
    Surface.Expr.cast .voidPointer (.parenthesized function)
  let allocation :=
    runtimeCallWithPrototype "lean_alloc_closure" .leanObjectPointer
      allocClosureParameterTypes
      [functionPointer,
        ← natLiteral context info.signature.params.size,
        ← natLiteral context arguments.size]
  let target :=
    Surface.Expr.local (binderName decl.binderName) (← ofImpureType decl.type)
  let setters ← surfaceArguments.zipIdx.mapM fun (argument, index) => do
    return Surface.Statement.expression
      (runtimeCallWithPrototype "lean_closure_set" .void
        objectSetParameterTypes
        [target, ← natLiteral context index, argument])
  return (← assignment decl allocation) :: setters

/-- The statements emitted for an application of the closure `functionId` to `arguments`: `lean_apply_n` for at most
`closureMaxArgs` arguments, else `lean_apply_m` on a local array `_aargs`; fails if there is no argument. -/
def emitClosureApplication (context : Context)
    (decl : LetDecl .impure) (functionId : FVarId)
    (arguments : Array (Arg .impure)) :
    Except Error (List SStatement) := do
  if arguments.isEmpty then
    throw .emptyClosureApplication
  let function ← context.local functionId
  let surfaceArguments ← emitArgs context arguments
  let resultType ← ofImpureType decl.type
  if arguments.size > context.closureMaxArgs then
    let argumentArrayType := Surface.CType.array .leanObjectPointer none
    let argumentArray :=
      Surface.Expr.local "_aargs" argumentArrayType
    let declaration :=
      Surface.Statement.declare .automatic argumentArrayType "_aargs"
        (some (.list
          (surfaceArguments.map
            Surface.Initializer.expression)))
    let application :=
      runtimeCallWithPrototype "lean_apply_m" resultType
        closureApplicationManyParameterTypes
        [function, ← natLiteral context arguments.size, argumentArray]
    return [.block [declaration, ← assignment decl application]]
  else
    let application :=
      runtimeCall ("lean_apply_" ++ toString arguments.size) resultType
        (function :: surfaceArguments)
    return [← assignment decl application]

/-- The Surface-C expression of an LCNF literal: an integer literal (cast to `size_t` for `usize`),
an unsigned, uint64, or decimal-string conversion for a natural number, and `lean_mk_string_unchecked` for a string. -/
def emitLiteralValue (context : Context) :
    LitValue → Except Error SExpr
  | .uint8 value =>
      integerLiteral context value.toNat .none
  | .uint16 value =>
      integerLiteral context value.toNat .none
  | .uint32 value =>
      integerLiteral context value.toNat .none
  | .uint64 value =>
      integerLiteral context value.toNat .unsignedLongLong
  | .usize value => do
      return .parenthesized
        (.cast .size
          (← integerLiteral context value.toNat .unsignedLongLong))
  | .nat value => do
      if value < UInt32.size then
        return runtimeCallWithPrototype
          "lean_unsigned_to_nat" .leanObjectPointer
          unsignedToNatParameterTypes
          [← integerLiteral context value .unsigned]
      else if value < UInt64.size then
        return runtimeCallWithPrototype
          "lean_uint64_to_nat" .leanObjectPointer [.uint64]
          [← integerLiteral context value .unsignedLongLong]
      else
        return runtimeCallWithPrototype
          "lean_cstr_to_nat" .leanObjectPointer
          (cstrToNatParameterTypes context)
          [.string (toString value) context.target.charSignedness]
  | .str value => do
      return runtimeCallWithPrototype
        "lean_mk_string_unchecked" .leanObjectPointer
        (mkStringUncheckedParameterTypes context)
        [.string value context.target.charSignedness,
          ← natLiteral context value.utf8ByteSize,
          ← natLiteral context value.length]

/-- A natural-number literal below `2 ^ 32` is emitted as `lean_unsigned_to_nat` of its `unsigned` integer
literal. -/
theorem emitLiteralValue_nat_unsigned (context : Context) {value : Nat} (small : value < UInt32.size) :
    emitLiteralValue context (.nat value) = (do
      return runtimeCallWithPrototype "lean_unsigned_to_nat" .leanObjectPointer unsignedToNatParameterTypes
        [← integerLiteral context value .unsigned]) := by
  rw [emitLiteralValue, ite_eq_left small]

/-- A natural-number literal in `[2 ^ 32, 2 ^ 64)` is emitted as `lean_uint64_to_nat` of its `unsigned long long`
integer literal. -/
theorem emitLiteralValue_nat_uint64 (context : Context) {value : Nat}
    (notSmall : ¬ value < UInt32.size) (fitsWord : value < UInt64.size) :
    emitLiteralValue context (.nat value) = (do
      return runtimeCallWithPrototype "lean_uint64_to_nat" .leanObjectPointer [.uint64]
        [← integerLiteral context value .unsignedLongLong]) := by
  rw [emitLiteralValue, ite_eq_right notSmall, ite_eq_left fitsWord]

/-- A natural-number literal of at least `2 ^ 64` is emitted, without failure, as `lean_cstr_to_nat` of the string
literal of its decimal digits. -/
theorem emitLiteralValue_nat_decimal (context : Context) {value : Nat} (large : ¬ value < UInt64.size) :
    emitLiteralValue context (.nat value) = .ok (runtimeCallWithPrototype "lean_cstr_to_nat"
      .leanObjectPointer (cstrToNatParameterTypes context) [.string (toString value) context.target.charSignedness]) := by
  have notSmall : ¬ value < UInt32.size := fun small => large (Nat.lt_trans small (by decide))
  rw [emitLiteralValue, ite_eq_right notSmall, ite_eq_right large]
  rfl

/-- The assignment of the literal `literal` (`emitLiteralValue`) to the binder of `decl`. -/
def emitLiteral (context : Context) (decl : LetDecl .impure)
    (literal : LitValue) : Except Error (List SStatement) := do
  let resultType ← ofImpureType decl.type
  let value ← emitLiteralValue context literal
  return [.assign (.local (binderName decl.binderName) resultType) value]

/-- Exhaustive direct construction for every impure let value. -/
def emitLet (context : Context) (decl : LetDecl .impure) :
    Except Error (List SStatement) := do
  let targetType ← ofImpureType decl.type
  let target := Surface.Expr.local (binderName decl.binderName) targetType
  match decl.value with
  | .ctor info arguments =>
      let surfaceArguments ← emitArgs context arguments
      if info.size = 0 && info.usize = 0 && info.ssize = 0 then
        return [← assignment decl
          (boxCall (← natLiteral context info.cidx))]
      else
        return (
          (← assignment decl (← ctorAllocation context info)) ::
            (← ctorSetStatements context target surfaceArguments))
  | .reset objectFields fvarId =>
      let object ← context.local fvarId
      let releases ← List.range objectFields |>.mapM fun index => do
        return Surface.Statement.expression
          (runtimeCallWithPrototype
            "lean_ctor_release" .void ctorReleaseParameterTypes
            [object, ← natLiteral context index])
      let exclusive :=
        Surface.Statement.block
          (releases ++ [← assignment decl object])
      let shared :=
        Surface.Statement.block
          [.expression
              (runtimeCallWithPrototype
                "lean_dec_ref" .void objectParameterTypes [object]),
            ← assignment decl (← zeroObject context)]
      return [.ifThenElse
          .compact
          (runtimeCallWithPrototype
            "lean_is_exclusive" .bool objectParameterTypes [object])
          exclusive shared]
  | .reuse fvarId info updateHeader arguments =>
      let object ← context.local fvarId
      let surfaceArguments ← emitArgs context arguments
      let fresh :=
        Surface.Statement.block
          [← assignment decl (← ctorAllocation context info)]
      let updateStatements ←
        if updateHeader then do
          pure [.expression
            (runtimeCallWithPrototype "lean_ctor_set_tag" .void
              setTagParameterTypes
              [target, ← natLiteral context info.cidx])]
        else
          pure []
      let reusedBody :=
        [← assignment decl object] ++ updateStatements
      let reused := Surface.Statement.block reusedBody
      return (
        .ifThenElse
          .compact
          (runtimeCallWithPrototype "lean_is_scalar" .uint8
            objectParameterTypes [object])
          fresh reused ::
          (← ctorSetStatements context target surfaceArguments))
  | .oproj index fvarId =>
      let object ← context.local fvarId
      return [← assignment decl
        (runtimeCallWithPrototype
          "lean_ctor_get" .leanObjectPointer objectIndexParameterTypes
          [object, ← natLiteral context index])]
  | .uproj index fvarId =>
      let object ← context.local fvarId
      return [← assignment decl
        (runtimeCallWithPrototype
          "lean_ctor_get_usize" .size objectIndexParameterTypes
          [object, ← natLiteral context index])]
  | .sproj wordIndex offset fvarId =>
      let object ← context.local fvarId
      let some operation := scalarProjectionName? decl.type
        | throw (.unsupportedScalarProjection decl.type)
      return [← assignment decl
        (runtimeCallWithPrototype operation targetType
          objectIndexParameterTypes
          [object, ← offsetExpression context wordIndex offset])]
  | .fap functionName arguments =>
      emitFullApplication context decl functionName arguments
  | .pap functionName arguments =>
      emitPartialApplication context decl functionName arguments
  | .fvar fvarId arguments =>
      emitClosureApplication context decl fvarId arguments
  | .box type fvarId =>
      let value ← context.local fvarId
      return [← assignment decl
        (runtimeCallWithPrototype
          (boxOperationName type) .leanObjectPointer
          (boxOperationParameterTypes type) [value])]
  | .unbox fvarId =>
      let value ← context.local fvarId
      return [← assignment decl
        (runtimeCallWithPrototype
          (unboxOperationName decl.type)
          (unboxOperationResultType decl.type)
          objectParameterTypes [value])]
  | .isShared fvarId =>
      let value ← context.local fvarId
      return [← assignment decl
        (.unary .logicalNot
          (runtimeCallWithPrototype
            "lean_is_exclusive" .bool objectParameterTypes [value])
          (.int .signed))]
  | .lit literal =>
      emitLiteral context decl literal
  | .erased =>
      return [← assignment decl (← zeroObject context)]

section ByteComparisons

attribute [local instance high] Utf8.Name.bytesBEq Utf8.FVarId.bytesBEq

/-- Whether `code` is a self tail call: `let x := f args; return x` where `f` is the current function. The variables
and the function names are compared by the UTF-8 bytes of their names (`Utf8.FVarId.bytesBEq`, `Utf8.Name.bytesBEq`). -/
def isTailCall (context : Context) : Code .impure → Bool
  | .let decl (.return resultId) =>
      match decl.value with
      | .fap functionName _ =>
          resultId == decl.fvarId &&
            context.currentFunction == functionName
      | _ => false
  | _ => false

/-- Whether an argument is the variable of the parameter `parameter` itself; an erased argument never is. The
variables are compared by the UTF-8 bytes of their names (`Utf8.FVarId.bytesBEq`). -/
def parameterEqualsArgument (parameter : Param .impure) :
    Arg .impure → Bool
  | .fvar fvarId => parameter.fvarId == fvarId
  | .erased => false

end ByteComparisons

/-- Whether some parameter occurs as an argument at a later position than its own, so that assigning the arguments in
order would overwrite it before it is read. -/
def overwritesLaterParameter
    (parameters : List (Param .impure))
    (arguments : List (Arg .impure)) : Bool :=
  parameters.zipIdx.any fun (parameter, index) =>
    (arguments.drop (index + 1)).any
      (parameterEqualsArgument parameter)

/-- The Surface-C local of a parameter: its binder name, typed by the translation of its impure type. -/
def parameterExpression (parameter : Param .impure) :
    Except Error SExpr := do
  return .local (binderName parameter.binderName)
    (← ofImpureType parameter.type)

/--
Successful parameter emission stores the impure-type translation and the generated binder name
in the emitted local expression.
-/
private theorem parameterExpression_type_and_name
    {parameter : Param .impure}
    {name : String}
    {surfaceType : SType}
    (emission :
      parameterExpression parameter =
        .ok (.local name surfaceType)) :
    ofImpureType parameter.type = .ok surfaceType ∧
      name = binderName parameter.binderName := by
  lowering_cases emission [parameterExpression] with emittedType
  injection emission with name_eq surfaceType_eq
  subst surfaceType_eq
  exact ⟨hemittedType, name_eq.symm⟩

/--
Successful parameter emission exposes the exact impure-type translation stored
in the emitted local expression.
-/
theorem parameterExpression_type
    {parameter : Param .impure}
    {name : String}
    {surfaceType : SType}
    (emission :
      parameterExpression parameter =
        .ok (.local name surfaceType)) :
    ofImpureType parameter.type = .ok surfaceType := by
  exact (parameterExpression_type_and_name emission).1

/--
Successful parameter emission exposes the exact generated binder name stored
in the emitted local expression.
-/
theorem parameterExpression_name
    {parameter : Param .impure}
    {name : String}
    {surfaceType : SType}
    (emission :
      parameterExpression parameter =
        .ok (.local name surfaceType)) :
    name = binderName parameter.binderName := by
  exact (parameterExpression_type_and_name emission).2

/--
A successfully emitted join-parameter lvalue cannot use any buffered
self-tail temporary name.
-/
theorem parameterExpression_name_ne_tailTemporary
    {parameter : Param .impure}
    {name : String}
    {surfaceType : Surface.CType}
    (emitted :
      parameterExpression parameter =
        .ok (.local name surfaceType))
    (index : Nat) :
    name ≠ "_tmp_" ++ toString index := by
  rw [parameterExpression_name emitted]
  exact binderName_ne_tailTemporary parameter.binderName index

/-- The statements of a self tail call: the assignments of the non-void arguments to the parameters they differ from,
buffered through `_tmp_i` locals in a block when `overwritesLaterParameter` holds, then `goto _start`. The void
parameter types are recognized by the UTF-8 bytes of their names (`Utf8.Expr.bytesIsVoid`). -/
def emitTailCall (context : Context) (decl : LetDecl .impure) :
    Except Error (List SStatement) := do
  let .fap _ arguments := decl.value
    | throw (.missingFunction context.currentFunction)
  let parameters := context.currentParameters.toList
  let arguments := arguments.toList
  if parameters.length != arguments.length then
    throw (.jumpArity parameters.length arguments.length)
  let pairs :=
    (parameters.zip arguments).filter fun (parameter, _) =>
      !Utf8.Expr.bytesIsVoid parameter.type
  let parameters := pairs.map Prod.fst
  let arguments := pairs.map Prod.snd
  let surfaceArguments ← arguments.mapM (emitArg context)
  let triples := (parameters.zip arguments).zip surfaceArguments
  let assignments ← triples.filterMapM fun
      | ((parameter, argument), surfaceArgument) => do
          if parameterEqualsArgument parameter argument then
            return none
          else
            return some
              (Surface.Statement.assign
                (← parameterExpression parameter)
                surfaceArgument)
  let body ←
    if overwritesLaterParameter parameters arguments then
      let declarations ← triples.zipIdx.filterMapM fun
          | (((parameter, argument), surfaceArgument), index) => do
              if parameterEqualsArgument parameter argument then
                return none
              else
                let type ← ofImpureType parameter.type
                return some
                  (Surface.Statement.declare .automatic type
                    ("_tmp_" ++ toString index)
                    (some (.expression surfaceArgument)))
      let copies ← triples.zipIdx.filterMapM fun
          | (((parameter, argument), _), index) => do
              if parameterEqualsArgument parameter argument then
                return none
              else
                let type ← ofImpureType parameter.type
                return some
                  (Surface.Statement.assign
                    (← parameterExpression parameter)
                    (.local ("_tmp_" ++ toString index) type))
      pure [Surface.Statement.block (declarations ++ copies)]
    else
      pure assignments
  return body ++ [.goto "_start"]

/-- The increment of the reference count of an object local by `count`: `lean_inc` or `lean_inc_ref` when `count =
1`, else `lean_inc_n` or `lean_inc_ref_n`, the unchecked `_ref` forms when `check` is false. -/
def emitIncrement (context : Context) (fvarId : FVarId)
    (count : Nat) (check : Bool) : Except Error SStatement := do
  let value ← context.objectLocal fvarId
  if count = 1 then
    let operation := if check then "lean_inc" else "lean_inc_ref"
    return .expression
      (runtimeCallWithPrototype operation .void
        [.leanObjectPointer] [value])
  else
    let operation := if check then "lean_inc_n" else "lean_inc_ref_n"
    return .expression
      (runtimeCallWithPrototype operation .void
        [.leanObjectPointer, .size]
        [value, ← natLiteral context count])

/-- The decrement of the reference count of a local: `lean_dec_ref_known` with the object count when `objects` is
given, else `lean_dec` or (when `check` is false) `lean_dec_ref`; fails unless `count = 1`. -/
def emitDecrement (context : Context) (fvarId : FVarId)
    (count : Nat) (check : Bool) (objects : Option Nat) :
    Except Error SStatement := do
  if count != 1 then
    throw (.decrementCount count)
  let value ← context.local fvarId
  match objects with
  | some objectCount =>
      return .expression
        (runtimeCallWithPrototype "lean_dec_ref_known" .void
          objectIndexParameterTypes
          [value, ← natLiteral context objectCount])
  | none =>
      let operation := if check then "lean_dec" else "lean_dec_ref"
      return .expression
        (runtimeCallWithPrototype operation .void
          objectParameterTypes [value])

/-- The `lean_ctor_set_*` call that writes the scalar `valueId` of impure type `type` at the field offset given by
`wordIndex` and `offset` of the object `objectId`. -/
def emitScalarUpdate (context : Context) (objectId : FVarId)
    (wordIndex offset : Nat) (valueId : FVarId) (type : Lean.Expr) :
    Except Error SStatement := do
  let object ← context.local objectId
  let value ← context.local valueId
  let some operation := scalarUpdateName? type
    | throw (.unsupportedScalarUpdate type)
  return .expression
    (runtimeCallWithPrototype operation .void
      (scalarUpdateParameterTypes type)
      [object, ← offsetExpression context wordIndex offset, value])

/-- The tag of the local `fvarId`: `lean_obj_tag(x)` if its impure type satisfies `isObjectType`, else the local
itself; fails if the local is unknown. -/
def emitTag (context : Context) (fvarId : FVarId) :
    Except Error SExpr := do
  let value ← context.local fvarId
  let some type := context.localType fvarId
    | throw (.missingLocal fvarId)
  if isObjectType type then
    return runtimeCall "lean_obj_tag" (.int .unsigned) [value]
  else
    return value

/-- Whether the `switch` of a `cases` turns its last alternative into the `default` case: true exactly when there is
no default alternative and at least two alternatives. -/
def switchReplacesFinal
    (alternatives : List (Alt .impure)) : Bool :=
  if alternatives.any
      (· matches .default ..) then
    false
  else if alternatives.length < 2 then
    false
  else
    true

mutual

  /-- The uninitialized automatic declarations at the top of the code block `code`: one per let binder and one per
  parameter of each join point, along the instruction sequence of `code`, skipping `del`, `dec`, `inc`, `setTag`,
  `sset`, `uset` and `oset` and stopping at a self tail call (`isTailCall`, whose binder is not declared), `cases`,
  `return`, `jmp` or `unreach`. It does not enter join-point bodies. -/
  def declareVariables (context : Context)
      (code : Code .impure) : Except Error (List SStatement) := do
    match code with
    | .let decl next =>
        if isTailCall context code then
          return []
        else
          let type ← ofImpureType decl.type
          let rest ← declareVariables context next
          return (
            .declare .automatic type (binderName decl.binderName) none ::
              rest)
    | .jp decl next =>
        let declarations ← decl.params.toList.mapM fun parameter => do
          return Surface.Statement.declare .automatic
            (← ofImpureType parameter.type)
            (binderName parameter.binderName) none
        let rest ← declareVariables context next
        return declarations ++ rest
    | .del (k := next) ..
    | .dec (k := next) ..
    | .inc (k := next) ..
    | .setTag (k := next) ..
    | .sset (k := next) ..
    | .uset (k := next) ..
    | .oset (k := next) .. =>
        declareVariables context next
    | .cases ..
    | .return ..
    | .jmp ..
    | .unreach .. =>
        return []

  termination_by 6 * sizeOf code
  decreasing_by all_goals decreasing_tactic

  /-- The arms of the `switch` over `alternatives`: one per alternative, labelled by its constructor index, or
  `none` (the `default` arm) for a default alternative and, when `replaceFinal` holds, for a final constructor
  alternative; each arm's body is the `emitCode` block of the alternative. -/
  def emitSwitchArms (context : Context) :
      Bool → List (Alt .impure) →
        Except Error (List (Option Nat × List SStatement))
    | _, [] =>
        return []
    | replaceFinal, [.ctorAlt info code] => do
        let body ← emitCode context code
        if replaceFinal then
          return [(none, [body])]
        else
          return [(some info.cidx, [body])]
    | _, [.default code] => do
        let body ← emitCode context code
        return [(none, [body])]
    | replaceFinal,
        .ctorAlt info code :: next :: alternatives => do
        let body ← emitCode context code
        let rest ←
          emitSwitchArms context replaceFinal
            (next :: alternatives)
        return (some info.cidx, [body]) :: rest
    | _replaceFinal, .default code :: next :: alternatives => do
        let body ← emitCode context code
        let rest ←
          emitSwitchArms context _replaceFinal
            (next :: alternatives)
        return (none, [body]) :: rest

  termination_by _ alternatives =>
    6 * sizeOf alternatives + 1
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /-- The statement of a case split on `tag`: for two alternatives whose first is a constructor of index `i` and whose
  second is a constructor or the default, `if (tag == i)` with the two code blocks as branches; otherwise a `switch`
  on `tag` with the arms of `emitSwitchArms` at `switchReplacesFinal alternatives`. -/
  def emitCaseAlternatives (context : Context) (tag : SExpr) :
      List (Alt .impure) → Except Error SStatement
    | .ctorAlt info thenCode :: .ctorAlt _ elseCode :: [] => do
        let thenBranch ← emitCode context thenCode
        let elseBranch ← emitCode context elseCode
        return .ifThenElse
          .code
          (.binary .equal tag
            (← natLiteral context info.cidx) (.int .signed))
          thenBranch elseBranch
    | .ctorAlt info thenCode :: .default elseCode :: [] => do
        let thenBranch ← emitCode context thenCode
        let elseBranch ← emitCode context elseCode
        return .ifThenElse
          .code
          (.binary .equal tag
            (← natLiteral context info.cidx) (.int .signed))
          thenBranch elseBranch
    | alternatives => do
        let arms ←
          emitSwitchArms context
            (switchReplacesFinal alternatives) alternatives
        return .switch tag arms

  termination_by alternatives => 6 * sizeOf alternatives + 2
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /-- The statement of `cases`: `emitCaseAlternatives` of its alternatives on the `emitTag` of its discriminant. -/
  def emitCases (context : Context) :
      Cases .impure → Except Error SStatement
    | .mk _ _ discriminant ⟨alternatives⟩ => do
        let tag ← emitTag context discriminant
        emitCaseAlternatives context tag alternatives

  termination_by cases => 6 * sizeOf cases + 3
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /-- The statements of the basic block of `code`, in order: the statements of each instruction (join-point
  declarations, persistent `inc` and `dec` emit nothing), ending with the self tail call (`emitTailCall`), the
  `cases` statement, `return x;`, the parameter assignments and `goto` of a `jmp`, or
  `lean_internal_panic_unreachable()`. A `jmp` fails if its join point is unknown or its argument count differs from
  the join point's parameter count. -/
  def emitBasicBlock (context : Context)
      (code : Code .impure) : Except Error (List SStatement) := do
    match code with
    | .jp (k := next) .. =>
        emitBasicBlock context next
    | .let decl next =>
        if isTailCall context code then
          emitTailCall context decl
        else
          return (← emitLet context decl) ++
            (← emitBasicBlock context next)
    | .inc fvarId count check persistent next =>
        if persistent then
          emitBasicBlock context next
        else
          return (← emitIncrement context fvarId count check) ::
            (← emitBasicBlock context next)
    | .dec fvarId count check persistent objects next =>
        if persistent then
          emitBasicBlock context next
        else
          return (
            (← emitDecrement context fvarId count check objects) ::
              (← emitBasicBlock context next))
    | .del fvarId next =>
        let value ← context.local fvarId
        return (
          .expression
              (runtimeCallWithPrototype "lean_del_object" .void
                objectParameterTypes [value]) ::
            (← emitBasicBlock context next))
    | .setTag fvarId tag next =>
        let value ← context.local fvarId
        return (
          .expression
              (runtimeCallWithPrototype "lean_ctor_set_tag" .void
                setTagParameterTypes
                [value, ← natLiteral context tag]) ::
            (← emitBasicBlock context next))
    | .oset fvarId index argument next =>
        let object ← context.local fvarId
        let value ← emitArg context argument
        return (
          .expression
              (runtimeCallWithPrototype "lean_ctor_set" .void
                objectSetParameterTypes
                [object, ← natLiteral context index, value]) ::
            (← emitBasicBlock context next))
    | .uset fvarId index valueId next =>
        let object ← context.local fvarId
        let value ← context.local valueId
        return (
          .expression
              (runtimeCallWithPrototype "lean_ctor_set_usize" .void
                usizeSetParameterTypes
                [object, ← natLiteral context index, value]) ::
            (← emitBasicBlock context next))
    | .sset fvarId index offset valueId type next =>
        return (
          (← emitScalarUpdate context fvarId index offset valueId type) ::
            (← emitBasicBlock context next))
    | .cases cases =>
        return [← emitCases context cases]
    | .return fvarId =>
        return [.return (some (← context.local fvarId))]
    | .jmp fvarId arguments =>
        let some join := context.joinInfo fvarId
          | throw (.missingJoin fvarId)
        if arguments.size != join.params.size then
          throw (.jumpArity join.params.size arguments.size)
        let values ← emitArgs context arguments
        let assignments ←
          (join.params.toList.zip values).mapM fun (parameter, value) => do
            return Surface.Statement.assign
              (← parameterExpression parameter) value
        return assignments ++ [.goto (binderName join.binderName)]
    | .unreach .. =>
        return [.expression
          (runtimeCall "lean_internal_panic_unreachable" .void [])]

  termination_by 6 * sizeOf code + 4
  decreasing_by all_goals decreasing_tactic

  /-- The labelled statements of the join points declared along the instruction sequence of `code`: for each `jp`,
  a label of its binder name on its `emitCode` block, in order. It does not enter the bodies of `cases`. -/
  def emitJoinPoints (context : Context)
      (code : Code .impure) : Except Error (List SStatement) := do
    match code with
    | .jp (.mk _ name _ _ bodyCode) next =>
        let body ← emitCode context bodyCode
        return (
          .label (binderName name) [body] ::
            (← emitJoinPoints context next))
    | .let (k := next) ..
    | .del (k := next) ..
    | .dec (k := next) ..
    | .inc (k := next) ..
    | .setTag (k := next) ..
    | .sset (k := next) ..
    | .uset (k := next) ..
    | .oset (k := next) .. =>
        emitJoinPoints context next
    | .cases ..
    | .return ..
    | .jmp ..
    | .unreach .. =>
        return []

  termination_by 6 * sizeOf code + 3
  decreasing_by all_goals decreasing_tactic

  /--
  Direct typed surface-C construction for every impure code node.
  -/
  def emitCode (context : Context)
      (code : Code .impure) : Except Error SStatement := do
    let declarations ← declareVariables context code
    let basicBlock ← emitBasicBlock context code
    let joinPoints ← emitJoinPoints context code
    return .codeBlock (declarations ++ basicBlock ++ joinPoints)

  termination_by 6 * sizeOf code + 5
  decreasing_by all_goals decreasing_tactic

end

/-- The Surface-C parameter of an impure parameter: the translation of its type, named by its binder name. -/
def parameterToSurface (parameter : Param .impure) :
    Except Error Surface.Parameter := do
  return {
    type := ← ofImpureType parameter.type
    name := some (binderName parameter.binderName)
  }

/-- The unnamed parameters of the prototype of the declaration `info`, without void parameters (and without erased
ones when `declarationOmitsErased`): a single `lean_object **` when more than `closureMaxArgs` remain and `boxedName`
holds. The void and erased types are recognized by the UTF-8 bytes of their names (`Utf8.Expr.bytesIsVoid`,
`Utf8.Expr.bytesIsErased`). -/
def declarationParameters (context : Context)
    (info : FunctionInfo) :
    Except Error (List Surface.Parameter) := do
  let parameters :=
    info.signature.params.toList.filter fun parameter =>
      !Utf8.Expr.bytesIsVoid parameter.type &&
        (!info.declarationOmitsErased ||
          !Utf8.Expr.bytesIsErased parameter.type)
  if parameters.length > context.closureMaxArgs &&
      info.boxedName then
    return [{
      type := .pointer .leanObjectPointer
      name := none
    }]
  parameters.mapM fun parameter => do
    return {
      type := ← ofImpureType parameter.type
      name := none
    }

end CertiLean.EmitC.Direct

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] CertiLean.EmitC.Direct.declareVariables CertiLean.EmitC.Direct.emitBasicBlock
  CertiLean.EmitC.Direct.emitCaseAlternatives CertiLean.EmitC.Direct.emitCases
  CertiLean.EmitC.Direct.emitClosureApplication CertiLean.EmitC.Direct.emitCode
  CertiLean.EmitC.Direct.emitDecrement CertiLean.EmitC.Direct.emitFullApplication
  CertiLean.EmitC.Direct.emitIncrement CertiLean.EmitC.Direct.emitJoinPoints CertiLean.EmitC.Direct.emitLet
  CertiLean.EmitC.Direct.emitLiteral CertiLean.EmitC.Direct.emitPartialApplication
  CertiLean.EmitC.Direct.emitScalarUpdate CertiLean.EmitC.Direct.emitSwitchArms CertiLean.EmitC.Direct.emitTag
