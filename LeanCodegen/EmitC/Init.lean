/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EmitC.Resolve
import LeanCodegen.EmitC.Upstream
import LeanCodegen.ToClight.Function

/-!
# Module initializer emission

The C text of a module initializer and its checked Clight lowering. `Initialization`
gives the text Lean 4.35 emits: per-declaration initialization with error returns and
persistence marking, calls to imported module initializers and the runtime initializer,
and the per-phase and legacy initializer bodies assembled by
`moduleInitializationsText`.

`InitializationClight` represents the same small, regular fragment without raw
statements: a `Statement` type that renders to the exact source and converts to Surface
C, per-phase `Section`s, and a `Program` produced by `build`. Lemmas expose the function
name and decomposition of each phase section and the membership of its definitions in
the translation unit. Repeated imported-function declarations stay visible in
`Program.render` but are kept in `Program.importedDeclarations`, so the executable unit
holds only the static guards and function definitions. `Certificate` and `certify` tie
the build, the rendered text, the specification text and the Clight lowering together,
and `Certificate.sound` yields `HasCheckedInitialization`.
-/

namespace LeanCodegen.EmitC.Initialization

open Lean

open Lean.Compiler.LCNF

open Lean.Compiler.LCNF.ImpureType

/-- Errors of the initializer and `main` text emitters: a name-resolution error, an imported module without a module
index, and the `main` failures (no code body, wrong arity, missing `main` constant, malformed return type). -/
inductive Error where
  | resolution (error : Resolve.Error)
  | missingModuleIndex (moduleName : Name)
  | expectedMainCode
  | invalidMainArity (arity : Nat)
  | missingMainConstant
  | malformedMainReturnType
  deriving Repr

/-- Results of the initializer and `main` text emitters, `Except Error`. -/
abbrev RenderResult (α : Type) := Except Error α

/-- Lift a name-resolution result into `RenderResult`, wrapping an error in `Error.resolution`. -/
def liftResolve {α : Type}
    (result : Resolve.ResolveResult α) : RenderResult α :=
  match result with
  | .ok value =>
      .ok value
  | .error error =>
      .error (.resolution error)

/-- The text followed by a newline. -/
def line (text : String) : String :=
  text ++ "\n"

/-- The lines `res = call;` and `if (lean_io_result_is_error(res)) return res;`. -/
def withErrRetText (call : String) : String :=
  Envelope.renderLines [
    "res = " ++ call ++ ";",
    "if (lean_io_result_is_error(res)) return res;"
  ]

/-- The runtime unboxing function for a type: `lean_unbox_usize`, `lean_unbox_uint32`, `lean_unbox_uint64`,
`lean_unbox_float` and `lean_unbox_float32` for those scalar types, and `lean_unbox` for every other type: the
emitter's `Direct.unboxOperationName`, which finds the supported type by the UTF-8 bytes of the name
(`Correspondence.SupportedType.ofExpr?`), so an evaluation compares no strings; `unboxOpName_eq` is the match on the
`ImpureType` patterns. -/
def unboxOpName (type : Expr) : String :=
  Direct.unboxOperationName type

/-- `unboxOpName` is the match of its type on the `ImpureType` patterns (`Direct.unboxOperationName_eq`). -/
theorem unboxOpName_eq (type : Expr) :
    unboxOpName type =
      match type with
      | ImpureType.usize => "lean_unbox_usize"
      | ImpureType.uint32 => "lean_unbox_uint32"
      | ImpureType.uint64 => "lean_unbox_uint64"
      | ImpureType.float => "lean_unbox_float"
      | ImpureType.float32 => "lean_unbox_float32"
      | _ => "lean_unbox" :=
  Direct.unboxOperationName_eq type

/-- Whether an impure type is a scalar type: `Float`, `Float32`, `UInt8`, `UInt16`, `UInt32`, `UInt64` or `USize`.
The supported type is found by the UTF-8 bytes of the name (`Correspondence.SupportedType.ofExpr?`), so an evaluation
compares no strings; `isScalarType_eq` says that it is `Lean.Expr.isScalar`. -/
def isScalarType (type : Expr) : Bool :=
  match Correspondence.SupportedType.ofExpr? type with
  | some .float
  | some .float32
  | some .uint8
  | some .uint16
  | some .uint32
  | some .uint64
  | some .usize => true
  | _ => false

/-- `isScalarType` is `Lean.Expr.isScalar` at every expression: the supported type of
`Correspondence.SupportedType.ofExpr?` is the one whose expression it is (`ofExpr?_eq_some_iff`), and an expression
with none is none of the `ImpureType` patterns of `Lean.Expr.isScalar`. -/
theorem isScalarType_eq (type : Expr) : isScalarType type = type.isScalar := by
  unfold Lean.Expr.isScalar
  supported_eq isScalarType

/-- Whether an impure type is an object type in the sense of `Lean.Expr.isObj`: `obj`, `tagged`, `tobj` or `lcVoid`
(not `lcErased`, which `Direct.isObjectType` also accepts). The supported type is found by the UTF-8 bytes of the
name (`Correspondence.SupportedType.ofExpr?`), so an evaluation compares no strings; `isObjType_eq` says that it is
`Lean.Expr.isObj`. -/
def isObjType (type : Expr) : Bool :=
  match Correspondence.SupportedType.ofExpr? type with
  | some .object
  | some .tagged
  | some .tobject
  | some .void => true
  | _ => false

/-- `isObjType` is `Lean.Expr.isObj` at every expression: the supported type of
`Correspondence.SupportedType.ofExpr?` is the one whose expression it is (`ofExpr?_eq_some_iff`), and an expression
with none is none of the `ImpureType` patterns of `Lean.Expr.isObj`. -/
theorem isObjType_eq (type : Expr) : isObjType type = type.isObj := by
  unfold Lean.Expr.isObj
  supported_eq isObjType

/-- The line `lean_mark_persistent(x);` for the C name `x` of a declaration whose type is an object type
(`isObjType`), and the empty text otherwise. -/
def markPersistentText
    (environment : Resolve.EmitEnvironment)
    (declaration : Decl .impure) : RenderResult String := do
  if isObjType declaration.type then
    let declarationName ←
      liftResolve <| Resolve.cName environment declaration.name
    return line <|
      "lean_mark_persistent(" ++ declarationName ++ ");"
  else
    return ""

/-- The initialization text of one declaration. For an `IO Unit` initializer (a builtin one only when `isBuiltin`): a
checked call of it and `lean_dec_ref(res);`. For a parameterless declaration with an initializer (`builtinInitFnName?`
first when `isBuiltin`, then `initFnName?`): a checked call of the initializer, the assignment of its result (unboxed
for a scalar type, `isScalarType`), `markPersistentText` for a non-scalar type and `lean_dec_ref(res);`. For another
parameterless declaration that is neither a closed term nor a simple ground declaration: `x = init();` with the
`Resolve.cInitName` function and `markPersistentText`. Otherwise the empty text. -/
def declarationInitializationText
    (environment : Resolve.EmitEnvironment)
    (declaration : Decl .impure)
    (isBuiltin : Bool) : RenderResult String := do
  let declarationName ←
    liftResolve <| Resolve.cName environment declaration.name
  if
      (isBuiltin &&
          environment.isIOUnitBuiltinInitFn declaration.name) ||
        environment.isIOUnitInitFn declaration.name then
    return (
      withErrRetText (declarationName ++ "()") ++
        line "lean_dec_ref(res);")
  else if declaration.params.isEmpty then
    let initializer? :=
      (if isBuiltin then
          environment.builtinInitFnName? declaration.name
        else
          none) <|>
        environment.initFnName? declaration.name
    match initializer? with
    | some initializer =>
        let initializerName ←
          liftResolve <| Resolve.cName environment initializer
        let assignment :=
          if isScalarType declaration.type then
            line <|
              declarationName ++ " = " ++
                unboxOpName declaration.type ++
                "(lean_io_result_get_value(res));"
          else
            line <|
              declarationName ++
                " = lean_io_result_get_value(res);"
        let persistence ←
          if isScalarType declaration.type then
            pure ""
          else
            markPersistentText environment declaration
        return (
          withErrRetText (initializerName ++ "()") ++
            assignment ++ persistence ++
            line "lean_dec_ref(res);")
    | none =>
        if
            environment.isClosedTermName declaration.name ||
              environment.isSimpleGroundDecl declaration.name then
          return ""
        else
          let initializerName ←
            liftResolve <|
              Resolve.cInitName environment declaration.name
          let persistence ←
            markPersistentText environment declaration
          return (
            line
                (declarationName ++ " = " ++
                  initializerName ++ "();") ++
              persistence)
  else
    return ""

/-- The initialization function to call for an import in phase `phases`: `none` if `phases` is not `.all` and the
import's `isMeta` flag differs from `phases == .comptime`, else the imported module's initializer for `.all` (when
`phases` is `.all`), `.runtime` (for a meta import) or `phases`, failing with `missingModuleIndex` when that module has
no index. -/
def importedInitializationFunction?
    (environment : Resolve.EmitEnvironment)
    (phases : IRPhases)
    (imported : Import) :
    RenderResult (Option String) := do
  if
      phases != .all &&
        imported.isMeta != (phases == .comptime) then
    return none
  let some package? :=
      environment.importPackage? imported.module
    | throw (.missingModuleIndex imported.module)
  let importedPhases :=
    if phases == .all then
      .all
    else if imported.isMeta then
      .runtime
    else
      phases
  return some <|
    Mangle.moduleInitializationFunctionName
      imported.module package? (phases := importedPhases)

/-- The initialization functions of the environment's imports to call in phase `phases`, in import order, as selected by
`importedInitializationFunction?`. -/
def importedInitializationFunctions
    (environment : Resolve.EmitEnvironment)
    (phases : IRPhases) :
    RenderResult (List String) := do
  let functions ←
    environment.imports.toList.mapM <|
      importedInitializationFunction? environment phases
  return functions.filterMap id

/-- The name of the initialization function of module `moduleName` for phase `phases`, mangled with the environment's
own package. -/
def moduleInitializationFunctionName
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment)
    (phases : IRPhases) : String :=
  Mangle.moduleInitializationFunctionName
    moduleName environment.package? (phases := phases)

/-- One forward declaration line `lean_object* f(uint8_t builtin);` for each function name `f`. -/
def importedForwardDeclarationsText
    (functions : List String) : String :=
  String.join <|
    functions.map fun functionName =>
      line <|
        "lean_object* " ++ functionName ++ "(uint8_t builtin);"

/-- For each function name `f`, the checked call `res = f(builtin);` (`withErrRetText`) followed by
`lean_dec_ref(res);`. -/
def importedCallsText
    (functions : List String) : String :=
  String.join <|
    functions.map fun functionName =>
      withErrRetText (functionName ++ "(builtin)") ++
        line "lean_dec_ref(res);"

/-- The concatenated `declarationInitializationText` of the declarations of phase `phases` (all of them for `.all`, else
those whose `isMarkedMeta` flag equals `phases == .comptime`), with `isBuiltin` set outside `.comptime`. -/
def localInitializationsText
    (environment : Resolve.EmitEnvironment)
    (declarations : List (Decl .impure))
    (phases : IRPhases) : RenderResult String := do
  let texts ← declarations.mapM fun declaration =>
    if
        phases == .all ||
          ((phases == .comptime) ==
            environment.isMarkedMeta declaration.name) then
      declarationInitializationText
        environment declaration (isBuiltin := phases != .comptime)
    else
      pure ""
  return String.join texts

/--
The runtime initializer called by every module initialization function outside
the compile-time phase: `lean_initialize` for modules that use the `Lean`
package (other than `Lean` itself), and `lean_initialize_runtime_module`
otherwise. The module name is tested for the prefix `Lean` by the UTF-8 bytes of the components
(`Utf8.Name.bytesIsPrefixOf`, which is `Lean.Name.isPrefixOf` by `Utf8.Name.bytesIsPrefixOf_eq`).
-/
def runtimeInitializationFunction
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment) : String :=
  if
      environment.usesModuleFrom `Lean &&
        !Utf8.Name.bytesIsPrefixOf `Lean moduleName then
    "lean_initialize"
  else
    "lean_initialize_runtime_module"

/--
The runtime initializer a module's initialization function calls first: none
for the compile-time phase and `runtimeInitializationFunction` otherwise.
-/
def runtimeInitialization?
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment)
    (phases : IRPhases) : Option String :=
  if phases == .comptime then
    none
  else
    some (runtimeInitializationFunction moduleName environment)

/-- The line `void f();` for a runtime initializer `some f`, and the empty text for `none`. -/
def runtimeInitializationDeclarationText : Option String → String
  | some function => line ("void " ++ function ++ "();")
  | none => ""

/-- The line `f();` for a runtime initializer `some f`, and the empty text for `none`. -/
def runtimeInitializationCallText : Option String → String
  | some function => line (function ++ "();")
  | none => ""

/-- The initialization function of a module for phase `phases`: forward declarations of the imported initializers and of
the runtime initializer, the static guard flag, and the exported function that checks and sets the guard, calls the
runtime initializer, calls the imported initializers, runs `localInitializationsText` and returns
`lean_io_result_mk_ok(lean_box(0))`. -/
def phaseInitializationText
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment)
    (declarations : Array (Decl .impure))
    (phases : IRPhases) : RenderResult String := do
  let importedFunctions ←
    importedInitializationFunctions environment phases
  let runtime :=
    runtimeInitialization? moduleName environment phases
  let initialized :=
    "_G_" ++ mkModuleInitializationPrefix phases ++ "initialized"
  let currentFunction :=
    moduleInitializationFunctionName moduleName environment phases
  let localText ←
    localInitializationsText
      environment declarations.toList phases
  return (
    importedForwardDeclarationsText importedFunctions ++
      runtimeInitializationDeclarationText runtime ++
      Envelope.renderLines [
        "static bool " ++ initialized ++ " = false;",
        "LEAN_EXPORT lean_object* " ++ currentFunction ++
          "(uint8_t builtin) {",
        "lean_object * res;",
        "if (" ++ initialized ++
          ") return lean_io_result_mk_ok(lean_box(0));",
        initialized ++ " = true;"
      ] ++
      runtimeInitializationCallText runtime ++
      importedCallsText importedFunctions ++
      localText ++
      Envelope.renderLines [
        "return lean_io_result_mk_ok(lean_box(0));",
        "}"
      ])

/-- The legacy initializer of a module: forward declarations of the imported `.all` initializers and the exported `.all`
function guarded by `_G_initialized`, which calls those initializers and the module's `.runtime` and `.comptime`
initializers and ends with `return f(builtin);` for its own name `f`. -/
def legacyInitializationText
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment) : RenderResult String := do
  let importedFunctions ←
    importedInitializationFunctions environment .all
  let allFunction :=
    moduleInitializationFunctionName
      moduleName environment .all
  let runtimeFunction :=
    moduleInitializationFunctionName
      moduleName environment .runtime
  let comptimeFunction :=
    moduleInitializationFunctionName
      moduleName environment .comptime
  return (
    importedForwardDeclarationsText importedFunctions ++
      Envelope.renderLines [
        "static bool _G_initialized = false;",
        "LEAN_EXPORT lean_object* " ++ allFunction ++
          "(uint8_t builtin) {",
        "lean_object * res;",
        "if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));",
        "_G_initialized = true;"
      ] ++
      importedCallsText importedFunctions ++
      withErrRetText (runtimeFunction ++ "(builtin)") ++
      line "lean_dec_ref(res);" ++
      withErrRetText (comptimeFunction ++ "(builtin)") ++
      line "lean_dec_ref(res);" ++
      line ("return " ++ allFunction ++ "(builtin);") ++
      line "}")

/-- The complete initializer text of a module: when `environment.isModule`, the `.runtime` and `.comptime` phase
initializers followed by the legacy initializer, else the single `.all` phase initializer. -/
def moduleInitializationsText
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment)
    (declarations : Array (Decl .impure)) :
    RenderResult String := do
  if environment.isModule then
    let runtime ←
      phaseInitializationText
        moduleName environment declarations .runtime
    let comptime ←
      phaseInitializationText
        moduleName environment declarations .comptime
    let legacy ←
      legacyInitializationText moduleName environment
    return runtime ++ comptime ++ legacy
  else
    phaseInitializationText
      moduleName environment declarations .all

end LeanCodegen.EmitC.Initialization

namespace LeanCodegen.EmitC.InitializationClight

open Lean
open Lean.Compiler.LCNF
open Lean.Compiler.LCNF.ImpureType
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

export LeanCodegen.EmitC.Direct (SExpr SStatement SType)

/-- Errors of the checked initializer builder: an `Initialization.Error`, or a declaration type without a Surface-C
type. -/
inductive Error where
  | initialization (error : Initialization.Error)
  | unsupportedType (type : Lean.Expr)
  deriving Repr

/-- Results of the checked initializer builder, `Except Error`. -/
abbrev BuildResult (α : Type) := Except Error α

/-- Lift an `Initialization.RenderResult` into `BuildResult`, wrapping an error in `Error.initialization`. -/
def liftInitialization {α : Type}
    (result : Initialization.RenderResult α) : BuildResult α :=
  match result with
  | .ok value =>
      .ok value
  | .error error =>
      .error (.initialization error)

/-- The Surface-C type of an impure type through `Direct.ofImpureType?`, failing with `unsupportedType` when it has
none. -/
def ofImpureType (type : Lean.Expr) : BuildResult SType :=
  match Direct.ofImpureType? type with
  | some result =>
      .ok result
  | none =>
      .error (.unsupportedType type)

/-- The Surface-C type `int`. -/
def signedInt : SType :=
  .int .signed

/-- The Surface-C type `lean_object *`. -/
def objectPointer : SType :=
  .leanObjectPointer

/-- The local variable `name` of type `type`. -/
def localExpr (name : String) (type : SType) : SExpr :=
  .local name type

/-- The global variable `name` of type `type`. -/
def global (name : String) (type : SType) : SExpr :=
  .global name type

/-- The `int` literal `value` without suffix. -/
def integer (value : Nat) : SExpr :=
  .integer value .none signedInt

/-- The local variable `res` of type `lean_object *`. -/
def resultValue : SExpr :=
  localExpr "res" objectPointer

/-- The `uint8_t` parameter `builtin`. -/
def builtinValue : SExpr :=
  localExpr "builtin" .uint8

/-- The call `lean_box(0)`, with `lean_box` of type `lean_object *(size_t)`. -/
def zeroObject : SExpr :=
  .call
    (.global "lean_box" (.function objectPointer [.size]))
    [integer 0] objectPointer

/-- The call `lean_io_result_mk_ok(lean_box(0))`. -/
def okZero : SExpr :=
  Direct.runtimeCall "lean_io_result_mk_ok" objectPointer [zeroObject]

/-- The `bool` call `lean_io_result_is_error(res)`. -/
def ioResultIsError : SExpr :=
  Direct.runtimeCall "lean_io_result_is_error" .bool [resultValue]

/-- The call `lean_io_result_get_value(res)` of type `lean_object *`. -/
def ioResultValue : SExpr :=
  Direct.runtimeCall "lean_io_result_get_value" objectPointer [resultValue]

/--
The exact statement forms used inside generated initialization functions.
There is no raw-text constructor.
-/
inductive Statement where
  | assign (left right : SExpr)
  | setTrue (left : SExpr)
  | expression (value : SExpr)
  | returnIf (condition value : SExpr)
  | return (value : SExpr)
  deriving Repr

/-- The C source of a statement, ending with a newline; `setTrue x` renders as `x = true;`. -/
def Statement.render : Statement → String
  | .assign left right =>
      left.render ++ " = " ++ right.render ++ ";\n"
  | .setTrue left =>
      left.render ++ " = true;\n"
  | .expression value =>
      value.render ++ ";\n"
  | .returnIf condition value =>
      "if (" ++ condition.render ++ ") return " ++
        value.render ++ ";\n"
  | .return value =>
      "return " ++ value.render ++ ";\n"

/-- The Surface-C form of a statement: `setTrue x` becomes `x = 1`, `returnIf c v` a compact `if (c) return v;` with a
`skip` else branch, and the other forms their direct counterparts. -/
def Statement.toSurface : Statement → SStatement
  | .assign left right =>
      .assign left right
  | .setTrue left =>
      .assign left (integer 1)
  | .expression value =>
      .expression value
  | .returnIf condition value =>
      .ifThenElse .compact condition
        (.return (some value)) .skip
  | .return value =>
      .return (some value)

/-- The concatenated `Statement.render` of a list of statements. -/
def renderStatements (statements : List Statement) : String :=
  String.join (statements.map Statement.render)

/-- The Surface-C forms (`Statement.toSurface`) of a list of statements. -/
def statementsToSurface
    (statements : List Statement) : List SStatement :=
  statements.map Statement.toSurface

/-- The statements `res = value;` and `if (lean_io_result_is_error(res)) return res;`. -/
def withErrRet (value : SExpr) : List Statement :=
  [
    .assign resultValue value,
    .returnIf ioResultIsError resultValue
  ]

/-- The statement `lean_dec_ref(res);`. -/
def decrementResult : Statement :=
  .expression <| Direct.runtimeCall "lean_dec_ref" .void [resultValue]

/-- The statement `lean_mark_persistent(name);` on the global `name` of type `lean_object *`. -/
def markPersistent (name : String) : Statement :=
  .expression <|
    Direct.runtimeCall "lean_mark_persistent" .void
      [global name objectPointer]

/-- The assignment of `lean_io_result_get_value(res)` to the global `name` of type `type`, passed through the unboxing
function `unbox` when one is given. -/
def assignIoValue
    (name : String)
    (type : SType)
    (unbox : Option String) : Statement :=
  let value :=
    match unbox with
    | some operation =>
        Direct.runtimeCall operation type [ioResultValue]
    | none =>
        ioResultValue
  .assign (global name type) value

/-- The assignment `name = initializer();` to the global `name` of type `type`. -/
def directInitialize
    (name : String)
    (type : SType)
    (initializer : String) : Statement :=
  .assign (global name type) (Direct.runtimeCall initializer type [])

/-- The checked call `res = name(builtin);` (`withErrRet`) followed by `lean_dec_ref(res);`. -/
def importedCall (name : String) : List Statement :=
  withErrRet (Direct.runtimeCall name objectPointer [builtinValue]) ++
    [decrementResult]

/-- The statements initializing one declaration, by the case split of `Initialization.declarationInitializationText`;
fails with `unsupportedType` when the declaration type has no Surface-C type. -/
def declarationStatements
    (environment : Resolve.EmitEnvironment)
    (declaration : Decl .impure)
    (isBuiltin : Bool) : BuildResult (List Statement) := do
  let declarationName ←
    liftInitialization <|
      Initialization.liftResolve <|
        Resolve.cName environment declaration.name
  if
      (isBuiltin &&
          environment.isIOUnitBuiltinInitFn declaration.name) ||
        environment.isIOUnitInitFn declaration.name then
    pure <|
      withErrRet (Direct.runtimeCall declarationName objectPointer []) ++
        [decrementResult]
  else if declaration.params.isEmpty then
    let initializer? :=
      (if isBuiltin then
          environment.builtinInitFnName? declaration.name
        else
          none) <|>
        environment.initFnName? declaration.name
    match initializer? with
    | some initializer =>
        let initializerName ←
          liftInitialization <|
            Initialization.liftResolve <|
              Resolve.cName environment initializer
        let type ← ofImpureType declaration.type
        let assignment :=
          assignIoValue declarationName type <|
            if Initialization.isScalarType declaration.type then
              some (Initialization.unboxOpName declaration.type)
            else
              none
        let persistence :=
          if Initialization.isObjType declaration.type then
            [markPersistent declarationName]
          else
            []
        pure <|
          withErrRet (Direct.runtimeCall initializerName objectPointer []) ++
            [assignment] ++ persistence ++ [decrementResult]
    | none =>
        if
            environment.isClosedTermName declaration.name ||
              environment.isSimpleGroundDecl declaration.name then
          return []
        else
          let initializerName ←
            liftInitialization <|
              Initialization.liftResolve <|
                Resolve.cInitName environment declaration.name
          let type ← ofImpureType declaration.type
          let persistence :=
            if Initialization.isObjType declaration.type then
              [markPersistent declarationName]
            else
              []
          pure <|
            [directInitialize
              declarationName type initializerName] ++
              persistence
  else
    return []

/-- The concatenated `declarationStatements` of the declarations of phase `phases`, selected and with `isBuiltin` set as
in `Initialization.localInitializationsText`. -/
def localStatements
    (environment : Resolve.EmitEnvironment)
    (declarations : List (Decl .impure))
    (phases : IRPhases) : BuildResult (List Statement) := do
  let statements ← declarations.mapM fun declaration =>
    if
        phases == .all ||
          ((phases == .comptime) ==
            environment.isMarkedMeta declaration.name) then
      declarationStatements
        environment declaration (isBuiltin := phases != .comptime)
    else
      pure []
  return statements.flatten

/-- One generated initialization function with what precedes it: the imported initializers it declares, its runtime
initializer, the name of its static guard flag, its name and its body statements. -/
structure Section where
  importedDeclarations : List String
  /-- The runtime initializer called first, see
  `Initialization.runtimeInitialization?`. -/
  runtimeInitialization : Option String
  initialized : String
  functionName : String
  statements : List Statement

/-- The forward declaration line `lean_object* name(uint8_t builtin);`. -/
def importedDeclarationText (name : String) : String :=
  "lean_object* " ++ name ++ "(uint8_t builtin);\n"

/-- The C text of a section: the imported forward declarations, the runtime initializer declaration, the `static bool`
guard flag, and the exported function declaring `res` and running the section's statements. -/
def Section.render (part : Section) : String :=
  String.join
      (part.importedDeclarations.map importedDeclarationText) ++
    Initialization.runtimeInitializationDeclarationText
      part.runtimeInitialization ++
    "static bool " ++ part.initialized ++ " = false;\n" ++
    "LEAN_EXPORT lean_object* " ++ part.functionName ++
      "(uint8_t builtin) {\n" ++
    "lean_object * res;\n" ++
    renderStatements part.statements ++
    "}\n"

/-- The Surface-C definition of a section's exported function `lean_object* f(uint8_t builtin)`: a declaration of `res`
followed by the section's statements. -/
def Section.functionDefinition
    (part : Section) : Surface.FunctionDefinition where
  linkage := .exported
  result := objectPointer
  name := part.functionName
  parameters := [{
    type := .uint8
    name := some "builtin"
  }]
  body :=
    .declare .automatic objectPointer "res" none ::
      statementsToSurface part.statements

/-- The Surface-C declaration `void name();` of a runtime initializer, with plain linkage and no parameters, so not a
prototype (`FunctionDeclaration.prototyped`). -/
def runtimeInitializationDeclaration
    (name : String) : Surface.FunctionDeclaration where
  linkage := .plain
  result := .void
  name := name
  parameters := []

/--
The call `name();` of a function declared without a prototype: its callee has the type
`result ()` (`Surface.CType.unprototypedFunction`).
-/
def unprototypedCall (name : String) (result : SType) : SExpr :=
  .call (.global name (.unprototypedFunction result)) [] result

/-- The statement `name();` (`unprototypedCall`) for a runtime initializer `some name`, and no statement for `none`. -/
def runtimeInitializationCall : Option String → List Statement
  | some name => [.expression (unprototypedCall name .void)]
  | none => []

/-- The Surface-C items of a section: the runtime initializer declaration if any, the internal `bool` guard flag
initialized to `0`, and `Section.functionDefinition`; the imported declarations are left out. -/
def Section.definitionItems
    (part : Section) : List Surface.ExternalItem :=
  (part.runtimeInitialization.toList.map fun name =>
    .functionDeclaration (runtimeInitializationDeclaration name)) ++
  [
    .globalDefinition {
      linkage := .internal
      const := false
      type := .bool
      name := part.initialized
      initializer :=
        some (.expression (integer 0))
    },
    .functionDefinition part.functionDefinition
  ]

/-- The section of a module's initialization function for phase `phases`: the guard check and set, the runtime
initializer call, checked calls of the imported initializers, `localStatements` and `return
lean_io_result_mk_ok(lean_box(0));`. -/
def phaseSection
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment)
    (declarations : Array (Decl .impure))
    (phases : IRPhases) : BuildResult Section := do
  let importedFunctions ←
    liftInitialization <|
      Initialization.importedInitializationFunctions
        environment phases
  let initialized :=
    "_G_" ++ mkModuleInitializationPrefix phases ++ "initialized"
  let functionName :=
    Initialization.moduleInitializationFunctionName
      moduleName environment phases
  let runtime :=
    Initialization.runtimeInitialization? moduleName environment phases
  let locals ←
    localStatements environment declarations.toList phases
  return {
    importedDeclarations := importedFunctions
    runtimeInitialization := runtime
    initialized
    functionName
    statements :=
      [
        .returnIf
          (global initialized .bool)
          okZero,
        .setTrue (global initialized .bool)
      ] ++
      runtimeInitializationCall runtime ++
      importedFunctions.flatMap importedCall ++
      locals ++
      [.return okZero]
  }

/-- The section of a module's legacy `.all` initializer guarded by `_G_initialized`: checked calls of the imported
`.all` initializers and of the module's `.runtime` and `.comptime` initializers, then `return f(builtin);` for its own
name `f`; it has no runtime initializer. -/
def legacySection
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment) : BuildResult Section := do
  let importedFunctions ←
    liftInitialization <|
      Initialization.importedInitializationFunctions
        environment .all
  let allFunction :=
    Initialization.moduleInitializationFunctionName
      moduleName environment .all
  let runtimeFunction :=
    Initialization.moduleInitializationFunctionName
      moduleName environment .runtime
  let comptimeFunction :=
    Initialization.moduleInitializationFunctionName
      moduleName environment .comptime
  return {
    importedDeclarations := importedFunctions
    runtimeInitialization := none
    initialized := "_G_initialized"
    functionName := allFunction
    statements :=
      [
        .returnIf
          (global "_G_initialized" .bool)
          okZero,
        .setTrue (global "_G_initialized" .bool)
      ] ++
      importedFunctions.flatMap importedCall ++
      importedCall runtimeFunction ++
      importedCall comptimeFunction ++
      [.return
        (Direct.runtimeCall allFunction objectPointer [builtinValue])]
  }

/-- A module's initialization program: its sections in output order. -/
structure Program where
  sections : List Section

/-- The concatenated `Section.render` of the program's sections. -/
def Program.render (program : Program) : String :=
  String.join (program.sections.map Section.render)

/-- The imported initializer names declared by the program's sections, in order. -/
def Program.importedDeclarations
    (program : Program) : List String :=
  program.sections.flatMap Section.importedDeclarations

/-- The Surface-C translation unit made of the `Section.definitionItems` of the program's sections. -/
def Program.surfaceUnit
    (program : Program) : Surface.TranslationUnit where
  items := program.sections.flatMap Section.definitionItems

/-- The initialization program of a module: the `.runtime`, `.comptime` and legacy sections when `environment.isModule`,
else the single `.all` section. -/
def build
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment)
    (declarations : Array (Decl .impure)) :
    BuildResult Program := do
  if environment.isModule then
    let runtime ←
      phaseSection
        moduleName environment declarations .runtime
    let comptime ←
      phaseSection
        moduleName environment declarations .comptime
    let legacy ←
      legacySection moduleName environment
    return {
      sections := [runtime, comptime, legacy]
    }
  else
    let all ←
      phaseSection moduleName environment declarations .all
    return {
      sections := [all]
    }

/-- If `phaseSection` succeeds, the section's function name is `Initialization.moduleInitializationFunctionName
moduleName environment phases`. -/
theorem phaseSection_functionName
    {moduleName : Name}
    {environment : Resolve.EmitEnvironment}
    {declarations : Array (Decl .impure)}
    {phases : IRPhases}
    {builtSection : Section}
    (built :
      phaseSection moduleName environment declarations phases =
        .ok builtSection) :
    builtSection.functionName =
      Initialization.moduleInitializationFunctionName
        moduleName environment phases := by
  unfold phaseSection at built
  cases imported_eq :
      Initialization.importedInitializationFunctions
        environment phases with
  | error error =>
      simp [liftInitialization, imported_eq, Bind.bind, Except.bind] at built
  | ok importedFunctions =>
      cases locals_eq :
          localStatements environment declarations.toList phases with
      | error error =>
          simp [liftInitialization, imported_eq, locals_eq, Bind.bind,
            Except.bind] at built
      | ok locals =>
          simp [liftInitialization, imported_eq, locals_eq, Bind.bind,
            Except.bind] at built
          cases built
          rfl

/--
Successful phase-section construction exposes the exact runtime initializer,
imported calls, locally generated actions, guard, function name, and complete
source body.
-/
theorem phaseSection_decompose
    {moduleName : Name}
    {environment : Resolve.EmitEnvironment}
    {declarations : Array (Decl .impure)}
    {phases : IRPhases}
    {builtSection : Section}
    (built :
      phaseSection moduleName environment declarations phases =
        .ok builtSection) :
    ∃ importedFunctions locals,
      Initialization.importedInitializationFunctions
          environment phases =
        .ok importedFunctions ∧
      localStatements environment declarations.toList phases =
        .ok locals ∧
      builtSection.importedDeclarations = importedFunctions ∧
      builtSection.runtimeInitialization =
        Initialization.runtimeInitialization?
          moduleName environment phases ∧
      builtSection.initialized =
        "_G_" ++ mkModuleInitializationPrefix phases ++ "initialized" ∧
      builtSection.functionName =
        Initialization.moduleInitializationFunctionName
          moduleName environment phases ∧
      builtSection.statements =
        [
          .returnIf
            (global builtSection.initialized .bool)
            okZero,
          .setTrue (global builtSection.initialized .bool)
        ] ++
        runtimeInitializationCall
          (Initialization.runtimeInitialization?
            moduleName environment phases) ++
        importedFunctions.flatMap importedCall ++
        locals ++
        [.return okZero] := by
  unfold phaseSection at built
  cases imported_eq :
      Initialization.importedInitializationFunctions
        environment phases with
  | error error =>
      simp [liftInitialization, imported_eq, Bind.bind,
        Except.bind] at built
  | ok importedFunctions =>
      cases locals_eq :
          localStatements environment declarations.toList phases with
      | error error =>
          simp [liftInitialization, imported_eq, locals_eq,
            Bind.bind, Except.bind] at built
      | ok locals =>
          simp [liftInitialization, imported_eq, locals_eq,
            Bind.bind, Except.bind] at built
          cases built
          refine
            ⟨importedFunctions, locals, rfl, rfl,
              rfl, rfl, rfl, rfl, ?_⟩
          simp [List.append_assoc]

/--
Every successful initialization-program build starts with the exact
phase-section computation selected by the module header.
-/
theorem build_head_phaseSection
    {moduleName : Name}
    {environment : Resolve.EmitEnvironment}
    {declarations : Array (Decl .impure)}
    {program : Program}
    (built :
      build moduleName environment declarations = .ok program) :
    ∃ head tail,
      program.sections = head :: tail ∧
      phaseSection moduleName environment declarations
          (if environment.isModule then
            .runtime
          else
            .all) =
        .ok head := by
  by_cases isModule : environment.isModule
  · simp only [build, isModule, ↓reduceIte] at built
    cases runtime_eq :
        phaseSection moduleName environment declarations .runtime with
    | error error =>
        simp [runtime_eq, Bind.bind, Except.bind] at built
    | ok runtime =>
        cases comptime_eq :
            phaseSection moduleName environment declarations .comptime with
        | error error =>
            simp [runtime_eq, comptime_eq, Bind.bind, Except.bind] at built
        | ok comptime =>
            cases legacy_eq :
                legacySection moduleName environment with
            | error error =>
                simp [runtime_eq, comptime_eq, legacy_eq,
                  Bind.bind, Except.bind] at built
            | ok legacy =>
                simp [runtime_eq, comptime_eq, legacy_eq,
                  Bind.bind, Except.bind] at built
                cases built
                exact
                  ⟨runtime, [comptime, legacy], rfl,
                    by simpa [isModule] using runtime_eq⟩
  · simp only [build, isModule] at built
    cases all_eq :
        phaseSection moduleName environment declarations .all with
    | error error =>
        rw [all_eq] at built
        cases built
    | ok all =>
        rw [all_eq] at built
        cases built
        exact
          ⟨all, [], rfl,
            by simpa [isModule] using all_eq⟩

/--
Every successful initialization-program build starts with the exact module
initializer selected by generated process entry.
-/
theorem build_head_functionName
    {moduleName : Name}
    {environment : Resolve.EmitEnvironment}
    {declarations : Array (Decl .impure)}
    {program : Program}
    (built :
      build moduleName environment declarations = .ok program) :
    ∃ head tail,
      program.sections = head :: tail ∧
      head.functionName =
        Initialization.moduleInitializationFunctionName
          moduleName environment
            (if environment.isModule then
              .runtime
            else
              .all) := by
  obtain ⟨head, tail, sections_eq, phase_eq⟩ :=
    build_head_phaseSection built
  exact ⟨head, tail, sections_eq, phaseSection_functionName phase_eq⟩

/-- The function definition of every section of `program` is an item of `program.surfaceUnit`. -/
theorem Program.functionDefinition_mem_of_section
    {program : Program}
    {selectedSection : Section}
    (member : selectedSection ∈ program.sections) :
    .functionDefinition selectedSection.functionDefinition ∈
      program.surfaceUnit.items := by
  simp only [Program.surfaceUnit, List.mem_flatMap]
  exact
    ⟨selectedSection, member,
      by simp [Section.definitionItems]⟩

/--
Every generated initialization section that calls a runtime initializer
contributes that initializer's exact external declaration to the Surface-C
translation unit.
-/
theorem Program.runtimeInitializationDeclaration_mem_of_section
    {program : Program}
    {selectedSection : Section}
    {name : String}
    (member : selectedSection ∈ program.sections)
    (runtimeInitialization_eq :
      selectedSection.runtimeInitialization = some name) :
    .functionDeclaration (runtimeInitializationDeclaration name) ∈
      program.surfaceUnit.items := by
  simp only [Program.surfaceUnit, List.mem_flatMap]
  exact
    ⟨selectedSection, member,
      by simp [Section.definitionItems, runtimeInitialization_eq]⟩

/--
Every generated initialization section contributes its exact static
initialization-flag definition to the Surface-C translation unit.
-/
theorem Program.globalDefinition_mem_of_section
    {program : Program}
    {selectedSection : Section}
    (member : selectedSection ∈ program.sections) :
    .globalDefinition {
      linkage := .internal
      const := false
      type := .bool
      name := selectedSection.initialized
      initializer := some (.expression (integer 0))
    } ∈ program.surfaceUnit.items := by
  simp only [Program.surfaceUnit, List.mem_flatMap]
  exact
    ⟨selectedSection, member,
      by simp [Section.definitionItems]⟩

/-- Evidence that `build` returns `program`, that `program.render = text`, that
`Initialization.moduleInitializationsText` returns `text`, and that `program.surfaceUnit` lowers to `lowered` under
`context`. -/
structure Certificate
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment)
    (declarations : Array (Decl .impure))
    (context : ToClight.Context)
    (text : String) where
  program : Program
  build_eq :
    build moduleName environment declarations = .ok program
  render_eq :
    program.render = text
  specification_eq :
    Initialization.moduleInitializationsText
      moduleName environment declarations = .ok text
  lowered : ToClight.LoweredTranslationUnit
  lower_eq :
    ToClight.lowerTranslationUnit
      context program.surfaceUnit = .ok lowered

/-- Some program returned by `build` renders to `text`, `Initialization.moduleInitializationsText` returns `text`, and
the program's translation unit lowers to Clight under `context`. -/
def HasCheckedInitialization
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment)
    (declarations : Array (Decl .impure))
    (context : ToClight.Context)
    (text : String) : Prop :=
  ∃ program lowered,
    build moduleName environment declarations = .ok program ∧
    program.render = text ∧
    Initialization.moduleInitializationsText
      moduleName environment declarations = .ok text ∧
    ToClight.lowerTranslationUnit
      context program.surfaceUnit = .ok lowered

/-- A `Certificate` for `text` gives `HasCheckedInitialization` for the same arguments. -/
theorem Certificate.sound
    {moduleName : Name}
    {environment : Resolve.EmitEnvironment}
    {declarations : Array (Decl .impure)}
    {context : ToClight.Context}
    {text : String}
    (certificate :
      Certificate
        moduleName environment declarations context text) :
    HasCheckedInitialization
      moduleName environment declarations context text := by
  exact ⟨certificate.program, certificate.lowered,
    certificate.build_eq, certificate.render_eq,
    certificate.specification_eq, certificate.lower_eq⟩

/-- The text with its `Certificate`, when `build` and `Initialization.moduleInitializationsText` succeed, the program
renders to that text and its translation unit lowers under `context`; `none` otherwise. -/
def certify
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment)
    (declarations : Array (Decl .impure))
    (context : ToClight.Context) :
    Option
      (Σ text,
        Certificate
          moduleName environment declarations context text) :=
  match buildEq : build moduleName environment declarations with
  | .error _ =>
      none
  | .ok program =>
      match specificationEq :
          Initialization.moduleInitializationsText
            moduleName environment declarations with
      | .error _ =>
          none
      | .ok text =>
          if renderEq : program.render = text then
            match lowerEq :
                ToClight.lowerTranslationUnit
                  context program.surfaceUnit with
            | .error _ =>
                none
            | .ok lowered =>
                some ⟨text, {
                  program
                  build_eq := buildEq
                  render_eq := renderEq
                  specification_eq := specificationEq
                  lowered
                  lower_eq := lowerEq
                }⟩
          else
            none

end LeanCodegen.EmitC.InitializationClight

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] LeanCodegen.EmitC.InitializationClight.Program.render
  LeanCodegen.EmitC.InitializationClight.Section.render LeanCodegen.EmitC.InitializationClight.Statement.render
  LeanCodegen.EmitC.InitializationClight.builtinValue LeanCodegen.EmitC.InitializationClight.decrementResult
  LeanCodegen.EmitC.InitializationClight.global LeanCodegen.EmitC.InitializationClight.importedCall
  LeanCodegen.EmitC.InitializationClight.importedDeclarationText LeanCodegen.EmitC.InitializationClight.ioResultIsError
  LeanCodegen.EmitC.InitializationClight.ioResultValue LeanCodegen.EmitC.InitializationClight.okZero
  LeanCodegen.EmitC.InitializationClight.renderStatements LeanCodegen.EmitC.InitializationClight.withErrRet
  LeanCodegen.EmitC.InitializationClight.zeroObject
