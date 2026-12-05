/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EmitC.Init

/-!
# Process entry point emission

The C text of Lean's optional executable entry and its checked Clight lowering. The
entry consists of `run_main`, which adapts operating-system arguments to Lean values,
and the operating-system `main`, which calls the module initializer (since Lean 4.35 it
also initializes the runtime), runs `run_main` and finalizes the task manager. In
`Initialization`, `mainText`, `optionalMainText` and `initializationAndMainText` give
the source Lean 4.35 emits, and `mainHasExitCode` decides whether `main` returns a
`UInt32`.

`EntryPointClight` builds the same entry without raw statements: a `Program` records the
arity of `main`, the initializer to call and the exit-code choice, renders the exact
source, and defines `run_main`, the `lean_setup_args` declaration and `main` as Surface
C. The Windows include, API calls and macro values stay in `Program.render` and are
described by `windowsBoundary`, an explicit target-header obligation;
`Program.nonWindowsSurfaceUnit` is the unit after choosing the non-Windows branch.
`Certificate` and `certify` connect build, rendering, specification text and lowering in
`HasCheckedEntryPoint`.
-/

namespace LeanCodegen.EmitC.Initialization

open Lean

open Lean.Compiler.LCNF

open Lean.Compiler.LCNF.ImpureType

/-- Whether the executable's `main` returns a `UInt32` exit code: the body of its type under all `∀` binders must be an
application, whose argument is tested for being the constant `UInt32`, the names compared by the UTF-8 bytes of their
components (`Utf8.Expr.bytesIsConstOf`, which is `Lean.Expr.isConstOf` by `Utf8.Expr.bytesIsConstOf_eq`). Fails with
`missingMainConstant` when the environment gives no type for `main`, and with `malformedMainReturnType` when that body
is not an application. -/
def mainHasExitCode
    (environment : Resolve.EmitEnvironment) : RenderResult Bool := do
  let some type := environment.constantType? `main
    | throw .missingMainConstant
  match type.getForallBody with
  | .app _ returnType =>
      return Utf8.Expr.bytesIsConstOf returnType ``UInt32
  | _ =>
      throw .malformedMainReturnType

/-- The C text Lean 4.35 emits for the executable entry of `declaration`: the `lean_setup_args` declaration, the Windows
include, `run_main` and the operating-system `main`, which calls the module initializer at the runtime phases for a
module and at all phases otherwise. Fails when `declaration` is not code, when it has neither one nor two parameters, or
when `mainHasExitCode` fails. -/
def mainText
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment)
    (declaration : Decl .impure) : RenderResult String := do
  match declaration.value with
  | .code _ =>
      pure ()
  | _ =>
      throw .expectedMainCode
  let arity := declaration.params.size
  if arity != 1 && arity != 2 then
    throw (.invalidMainArity arity)
  let initializationFunction :=
    moduleInitializationFunctionName
      moduleName environment <|
        if environment.isModule then
          .runtime
        else
          .all
  let hasExitCode ← mainHasExitCode environment
  let runMainBody :=
    if arity == 2 then
      Envelope.renderLines [
        "    lean_object* in = lean_box(0);",
        "    int i = argc;",
        "    while (i > 1) {",
        "      lean_object* n;",
        "      i--;",
        "      n = lean_alloc_ctor(1,2,0); lean_ctor_set(n, 0, lean_mk_string(argv[i])); lean_ctor_set(n, 1, in);",
        "      in = n;",
        "    }",
        "    return _lean_main(in);"
      ]
    else
      line "    return _lean_main();"
  return (
    Envelope.renderLines [
      "char ** lean_setup_args(int argc, char ** argv);",
      "#if defined(WIN32) || defined(_WIN32)",
      "#include <windows.h>",
      "#endif",
      "lean_object* run_main(int argc, char ** argv) {"
    ] ++
    runMainBody ++
    Envelope.renderLines [
      "}",
      "int main(int argc, char ** argv) {",
      "#if defined(WIN32) || defined(_WIN32)",
      "  SetErrorMode(SEM_FAILCRITICALERRORS);",
      "  SetConsoleOutputCP(CP_UTF8);",
      "#endif",
      "  lean_object* res;",
      "  argv = lean_setup_args(argc, argv);",
      "  res = " ++ initializationFunction ++
        "(1 /* builtin */);",
      "  lean_io_mark_end_initialization();",
      "  if (lean_io_result_is_ok(res)) {",
      "    lean_dec_ref(res);",
      "    lean_init_task_manager();",
      "    res = lean_run_main(&run_main, argc, argv);",
      "  }",
      "  lean_finalize_task_manager();",
      "  if (lean_io_result_is_ok(res)) {",
      "    int ret = " ++
        (if hasExitCode then
          "lean_unbox_uint32(lean_io_result_get_value(res));"
        else
          "0;"),
      "    lean_dec_ref(res);",
      "    return ret;",
      "  } else {",
      "    lean_io_result_show_error(res);",
      "    lean_dec_ref(res);",
      "    return 1;",
      "  }",
      "}"
    ])

section ByteComparisons

attribute [local instance high] Utf8.Name.bytesBEq

/-- The `mainText` of the first declaration named `main` in `declarations`, or the empty string when there is none;
the names are compared with `main` by the UTF-8 bytes of their components (`Utf8.Name.bytesBEq`). -/
def optionalMainText
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment)
    (declarations : Array (Decl .impure)) :
    RenderResult String :=
  match declarations.find? fun declaration =>
      declaration.name == `main with
  | some declaration =>
      mainText moduleName environment declaration
  | none =>
      .ok ""

end ByteComparisons

/-- The text `moduleInitializationsText` followed by `optionalMainText`, both for `declarations`. -/
def initializationAndMainText
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment)
    (declarations : Array (Decl .impure)) :
    RenderResult String := do
  let initializations ←
    moduleInitializationsText
      moduleName environment declarations
  let executableMain ←
    optionalMainText
      moduleName environment declarations
  return initializations ++ executableMain

end LeanCodegen.EmitC.Initialization

namespace LeanCodegen.EmitC.EntryPointClight

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

export LeanCodegen.EmitC.Direct (SExpr SStatement SType)
export LeanCodegen.EmitC.InitializationClight
  (signedInt objectPointer localExpr global integer resultValue ioResultValue)

/-- The errors of building the checked entry point: an error of the initialization renderer. -/
inductive Error where
  | initialization (error : Initialization.Error)
  deriving Repr

/-- The result of an entry-point build step, failing with an `Error`. -/
abbrev BuildResult (α : Type) := Except Error α

/-- Lift an initialization rendering result to a build result, wrapping an error in `Error.initialization`. -/
def liftInitialization {α : Type}
    (result : Initialization.RenderResult α) : BuildResult α :=
  match result with
  | .ok value =>
      .ok value
  | .error error =>
      .error (.initialization error)

/-- The parameter count of the impure `main` declaration, one or two; with two, `run_main` passes the command-line
arguments to `_lean_main` as a Lean list. -/
inductive MainArity where
  | one
  | two
  deriving Repr, DecidableEq

/-- The `MainArity` of a parameter count: `one` for 1, `two` for 2, and the error `invalidMainArity` otherwise. -/
def MainArity.ofParameterCount (arity : Nat) :
    Initialization.RenderResult MainArity :=
  if arity == 1 then
    .ok .one
  else if arity == 2 then
    .ok .two
  else
    .error (.invalidMainArity arity)

/-- The Windows-only part of the entry text, kept outside Surface C as a target-header obligation: the preprocessor
condition, the header it includes, and the procedures and constants the text uses from that header. -/
structure WindowsHeaderBoundary where
  condition : String
  header : String
  procedures : List String
  constants : List String

/-- The Windows boundary of Lean's entry text: `windows.h` under `defined(WIN32) || defined(_WIN32)`, with the
procedures `SetErrorMode` and `SetConsoleOutputCP` and the constants `SEM_FAILCRITICALERRORS` and `CP_UTF8`. -/
def windowsBoundary : WindowsHeaderBoundary where
  condition := "defined(WIN32) || defined(_WIN32)"
  header := "windows.h"
  procedures := ["SetErrorMode", "SetConsoleOutputCP"]
  constants := ["SEM_FAILCRITICALERRORS", "CP_UTF8"]

/-- The data that determines the entry point: the arity of `main`, the name of the module initializer that `main` calls,
and whether the exit code on success is the unboxed `UInt32` result rather than 0. -/
structure Program where
  arity : MainArity
  initializationFunction : String
  hasExitCode : Bool

/-- The rendered body of `run_main`: `return _lean_main();` for arity one, and for arity two a loop that builds the Lean
list of the strings `argv[1]`, ..., `argv[argc - 1]` and returns `_lean_main` applied to it. -/
def Program.runMainBody (program : Program) : String :=
  match program.arity with
  | .one =>
      "    return _lean_main();\n"
  | .two =>
      Envelope.renderLines [
        "    lean_object* in = lean_box(0);",
        "    int i = argc;",
        "    while (i > 1) {",
        "      lean_object* n;",
        "      i--;",
        "      n = lean_alloc_ctor(1,2,0); lean_ctor_set(n, 0, lean_mk_string(argv[i])); lean_ctor_set(n, 1, in);",
        "      in = n;",
        "    }",
        "    return _lean_main(in);"
      ]

/-- The C source of the entry point of `program`: the `lean_setup_args` declaration, the Windows include, `run_main`
with `runMainBody`, and the operating-system `main`, with the Windows parts taken from `windowsBoundary`. -/
def Program.render (program : Program) : String :=
  Envelope.renderLines [
    "char ** lean_setup_args(int argc, char ** argv);",
    "#if " ++ windowsBoundary.condition,
    "#include <" ++ windowsBoundary.header ++ ">",
    "#endif",
    "lean_object* run_main(int argc, char ** argv) {"
  ] ++
  program.runMainBody ++
  Envelope.renderLines [
    "}",
    "int main(int argc, char ** argv) {",
    "#if " ++ windowsBoundary.condition,
    "  SetErrorMode(SEM_FAILCRITICALERRORS);",
    "  SetConsoleOutputCP(CP_UTF8);",
    "#endif",
    "  lean_object* res;",
    "  argv = lean_setup_args(argc, argv);",
    "  res = " ++ program.initializationFunction ++
      "(1 /* builtin */);",
    "  lean_io_mark_end_initialization();",
    "  if (lean_io_result_is_ok(res)) {",
    "    lean_dec_ref(res);",
    "    lean_init_task_manager();",
    "    res = lean_run_main(&run_main, argc, argv);",
    "  }",
    "  lean_finalize_task_manager();",
    "  if (lean_io_result_is_ok(res)) {",
    "    int ret = " ++
      (if program.hasExitCode then
        "lean_unbox_uint32(lean_io_result_get_value(res));"
      else
        "0;"),
    "    lean_dec_ref(res);",
    "    return ret;",
    "  } else {",
    "    lean_io_result_show_error(res);",
    "    lean_dec_ref(res);",
    "    return 1;",
    "  }",
    "}"
  ]

/-- The Surface-C type `char *`, for the given signedness of `char`. -/
def charPointer (signedness : Surface.Signedness) : SType :=
  .pointer (.char signedness)

/-- The Surface-C type `char **` of `argv`, for the given signedness of `char`. -/
def argumentVector (signedness : Surface.Signedness) : SType :=
  .pointer (charPointer signedness)

/--
The module initializer has a declared `uint8_t` parameter even though the
generated call supplies the unsuffixed integer literal `1`. Clight keeps the
literal expression at signed-int type and converts it against this formal
parameter type while evaluating the call arguments.
-/
def moduleInitializationFunction (name : String) : SExpr :=
  .global name (.function objectPointer [.uint8])

/-- The call `name(1)` of the module initializer `name`, of type `lean_object *`. -/
def moduleInitializationCall (name : String) : SExpr :=
  .call (moduleInitializationFunction name) [integer 1] objectPointer

/-- The local variable `argc`, of type `int`. -/
def argcValue : SExpr :=
  localExpr "argc" signedInt

/-- The local variable `argv`, of type `char **` for the given signedness of `char`. -/
def argvValue (signedness : Surface.Signedness) : SExpr :=
  localExpr "argv" (argumentVector signedness)

/-- The function type `lean_object *(int, char **)` of `run_main`, for the given signedness of `char`. -/
def runMainType (signedness : Surface.Signedness) : SType :=
  .function objectPointer [signedInt, argumentVector signedness]

/-- The Surface-C definition of `run_main(int argc, char ** argv)` for `program`: it returns `_lean_main()` for arity
one, and for arity two builds the Lean list of `argv[1]`, ..., `argv[argc - 1]` and returns `_lean_main` applied to
it. -/
def runMainDefinition
    (program : Program)
    (signedness : Surface.Signedness) :
    Surface.FunctionDefinition where
  linkage := .plain
  result := objectPointer
  name := "run_main"
  parameters := [
    { type := signedInt, name := some "argc" },
    { type := argumentVector signedness, name := some "argv" }
  ]
  body :=
    match program.arity with
    | .one =>
        [
          .return <| some <|
            Direct.runtimeCall "_lean_main" objectPointer []
        ]
    | .two =>
        let input := localExpr "in" objectPointer
        let index := localExpr "i" signedInt
        let node := localExpr "n" objectPointer
        let currentArgument :=
          .subscript
            (argvValue signedness) index
            (charPointer signedness)
        [
          .declare .automatic objectPointer "in" <|
            some (.expression <|
              Direct.runtimeCall "lean_box" objectPointer [integer 0]),
          .declare .automatic signedInt "i" <|
            some (.expression argcValue),
          .whileLoop
            (.binary .greater index (integer 1) signedInt)
            (.block [
              .declare .automatic objectPointer "n" none,
              .assign index <|
                .binary .subtract index (integer 1) signedInt,
              .assign node <|
                Direct.runtimeCall "lean_alloc_ctor" objectPointer
                  [integer 1, integer 2, integer 0],
              .expression <|
                Direct.runtimeCall "lean_ctor_set" .void [
                  node,
                  integer 0,
                  Direct.runtimeCall "lean_mk_string" objectPointer
                    [currentArgument]
                ],
              .expression <|
                Direct.runtimeCall "lean_ctor_set" .void [
                  node,
                  integer 1,
                  input
                ],
              .assign input node
            ]),
          .return <| some <|
            Direct.runtimeCall "_lean_main" objectPointer [input]
        ]

/-- The Surface-C declaration `char ** lean_setup_args(int argc, char ** argv)`. -/
def setupArgumentsDeclaration
    (signedness : Surface.Signedness) :
    Surface.FunctionDeclaration where
  linkage := .plain
  result := argumentVector signedness
  name := "lean_setup_args"
  parameters := [
    { type := signedInt, name := some "argc" },
    { type := argumentVector signedness, name := some "argv" }
  ]

/-- The Surface-C definition of the operating-system `main` without its Windows calls: it replaces `argv` by the result
of `lean_setup_args`, calls the module initializer, runs `run_main` through `lean_run_main` if initialization succeeded,
finalizes the task manager, and returns the exit code selected by `program.hasExitCode` on success or 1 after showing
the error. -/
def mainDefinition
    (program : Program)
    (signedness : Surface.Signedness) :
    Surface.FunctionDefinition where
  linkage := .plain
  result := signedInt
  name := "main"
  parameters := [
    { type := signedInt, name := some "argc" },
    { type := argumentVector signedness, name := some "argv" }
  ]
  body :=
    let argv := argvValue signedness
    let runMain :=
      global "run_main" (runMainType signedness)
    let runMainPointer :=
      .addressOf runMain (.pointer (runMainType signedness))
    let ok :=
      Direct.runtimeCall "lean_io_result_is_ok" .bool [resultValue]
    let successfulReturn :=
      if program.hasExitCode then
        Direct.runtimeCall "lean_unbox_uint32" .uint32 [
          Direct.runtimeCall "lean_io_result_get_value" objectPointer
            [resultValue]
        ]
      else
        integer 0
    [
      .declare .automatic objectPointer "res" none,
      .assign argv <|
        Direct.runtimeCall "lean_setup_args" (argumentVector signedness)
          [argcValue, argv],
      .assign resultValue <|
        moduleInitializationCall program.initializationFunction,
      .expression <|
        Direct.runtimeCall "lean_io_mark_end_initialization" .void [],
      .ifThenElse .compact ok
        (.block [
          .expression <|
            Direct.runtimeCall "lean_dec_ref" .void [resultValue],
          .expression <|
            Direct.runtimeCall "lean_init_task_manager" .void [],
          .assign resultValue <|
            Direct.runtimeCall "lean_run_main" objectPointer [
              runMainPointer,
              argcValue,
              argv
            ]
        ])
        .skip,
      .expression <|
        Direct.runtimeCall "lean_finalize_task_manager" .void [],
      .ifThenElse .compact ok
        (.block [
          .declare .automatic signedInt "ret" <|
            some (.expression successfulReturn),
          .expression <|
            Direct.runtimeCall "lean_dec_ref" .void [resultValue],
          .return <| some <| localExpr "ret" signedInt
        ])
        (.block [
          .expression <|
            Direct.runtimeCall "lean_io_result_show_error" .void [resultValue],
          .expression <|
            Direct.runtimeCall "lean_dec_ref" .void [resultValue],
          .return <| some <| integer 1
        ])
    ]

/--
The declaration-and-definition portion of the non-Windows preprocessed entry
point. Runtime declarations supplied by `lean.h` remain a header boundary.
-/
def Program.nonWindowsSurfaceUnit
    (program : Program)
    (signedness : Surface.Signedness) :
    Surface.TranslationUnit where
  items := [
    .functionDeclaration
      (setupArgumentsDeclaration signedness),
    .functionDefinition
      (runMainDefinition program signedness),
    .functionDefinition
      (mainDefinition program signedness)
  ]

/-- The `Program` of the executable's `main` declaration, whose initializer is the module initializer at the runtime
phases for a module and at all phases otherwise. Fails when `declaration` is not code, when it has neither one nor two
parameters, or when `mainHasExitCode` fails. -/
def build
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment)
    (declaration : Decl .impure) :
    BuildResult Program := do
  match declaration.value with
  | .code _ =>
      pure ()
  | _ =>
      throw (.initialization .expectedMainCode)
  let arity ←
    liftInitialization <|
      MainArity.ofParameterCount declaration.params.size
  let initializationFunction :=
    Initialization.moduleInitializationFunctionName
      moduleName environment <|
        if environment.isModule then
          .runtime
        else
          .all
  let hasExitCode ←
    liftInitialization <|
      Initialization.mainHasExitCode environment
  return {
    arity
    initializationFunction
    hasExitCode
  }

/-- If `build` succeeds, the program's initializer is `moduleInitializationFunctionName` of the module at the runtime
phases when the environment is a module, and at all phases otherwise. -/
theorem build_initializationFunction
    {moduleName : Name}
    {environment : Resolve.EmitEnvironment}
    {declaration : Decl .impure}
    {program : Program}
    (built :
      build moduleName environment declaration = .ok program) :
    program.initializationFunction =
      Initialization.moduleInitializationFunctionName
        moduleName environment
          (if environment.isModule then
            .runtime
          else
            .all) := by
  unfold build at built
  cases value_eq : declaration.value with
  | code code =>
      rw [value_eq] at built
      cases arity_eq :
          MainArity.ofParameterCount declaration.params.size with
      | error error =>
          simp [liftInitialization, arity_eq, Bind.bind,
            Except.bind] at built
      | ok arity =>
          cases exit_eq :
              Initialization.mainHasExitCode environment with
          | error error =>
              simp [liftInitialization, arity_eq, exit_eq, Bind.bind,
                Except.bind] at built
          | ok hasExitCode =>
              simp [liftInitialization, arity_eq, exit_eq, Bind.bind,
                Except.bind] at built
              cases built
              rfl
  | extern externAttrData =>
      rw [value_eq] at built
      simp [Bind.bind, Except.bind] at built

/-- Evidence that `text` is the checked entry text of `declaration`: a program built from `declaration` that renders to
`text`, agreement of `text` with `Initialization.mainText`, and a Clight lowering under `context` of the program's
non-Windows Surface-C unit. -/
structure Certificate
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment)
    (declaration : Decl .impure)
    (context : ToClight.Context)
    (text : String) where
  program : Program
  build_eq :
    build moduleName environment declaration = .ok program
  render_eq :
    program.render = text
  specification_eq :
    Initialization.mainText
      moduleName environment declaration = .ok text
  lowered : ToClight.LoweredTranslationUnit
  lower_eq :
    ToClight.lowerTranslationUnit context
      (program.nonWindowsSurfaceUnit
        context.target.charSignedness) = .ok lowered

/-- Some `Program` built from `declaration` renders to `text`, `Initialization.mainText` gives `text`, and the program's
non-Windows Surface-C unit lowers to Clight under `context`. -/
def HasCheckedEntryPoint
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment)
    (declaration : Decl .impure)
    (context : ToClight.Context)
    (text : String) : Prop :=
  ∃ program lowered,
    build moduleName environment declaration = .ok program ∧
    program.render = text ∧
    Initialization.mainText
      moduleName environment declaration = .ok text ∧
    ToClight.lowerTranslationUnit context
      (program.nonWindowsSurfaceUnit
        context.target.charSignedness) = .ok lowered

/-- A `Certificate` for `text` proves `HasCheckedEntryPoint` for the same module, environment, declaration, context and
text. -/
theorem Certificate.sound
    {moduleName : Name}
    {environment : Resolve.EmitEnvironment}
    {declaration : Decl .impure}
    {context : ToClight.Context}
    {text : String}
    (certificate :
      Certificate
        moduleName environment declaration context text) :
    HasCheckedEntryPoint
      moduleName environment declaration context text := by
  exact ⟨certificate.program, certificate.lowered,
    certificate.build_eq, certificate.render_eq,
    certificate.specification_eq, certificate.lower_eq⟩

/-- Build, render and lower the entry point of `declaration`, returning its text with a `Certificate`; `none` when the
build, `Initialization.mainText` or the lowering fails, or when the rendering differs from that text. -/
def certify
    (moduleName : Name)
    (environment : Resolve.EmitEnvironment)
    (declaration : Decl .impure)
    (context : ToClight.Context) :
    Option
      (Σ text,
        Certificate
          moduleName environment declaration context text) :=
  match buildEq : build moduleName environment declaration with
  | .error _ =>
      none
  | .ok program =>
      match specificationEq :
          Initialization.mainText
            moduleName environment declaration with
      | .error _ =>
          none
      | .ok text =>
          if renderEq : program.render = text then
            match lowerEq :
                ToClight.lowerTranslationUnit context
                  (program.nonWindowsSurfaceUnit
                    context.target.charSignedness) with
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

end LeanCodegen.EmitC.EntryPointClight
