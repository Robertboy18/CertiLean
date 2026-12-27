/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.Upstream.Pinned
public import Lean.Compiler.ClosedTermCache
public import Lean.Compiler.InitAttr
public import Lean.Compiler.LCNF.EmitUtil
public import Lean.Compiler.LCNF.PhaseExt
public import Lean.Compiler.LCNF.SimpleGroundExpr
public import Lean.Compiler.ModPkgExt
public import Lean.Compiler.NameMangling

/-!
# The pinned C emitter

Use the public projections of `pinned` to run the stages of Lean's emitter. Keeping the concrete
package in its own module lets Lean infer the same compiled types for `Context` and `State`
here and at each call site. The proofs in `CertiLean.EmitC.Upstream` unfold the package.
-/

@[expose] public section

namespace CertiLean.EmitC.UpstreamBridge

open Lean Lean.Compiler.LCNF Lean.Compiler.LCNF.ImpureType

/-- The input declarations, module name and current function. -/
abbrev Context := pinned.Context

/-- The mutable buffer and the three name caches. -/
abbrev State := pinned.State

/-- Lean's emitter monad with the pinned context and state types. -/
abbrev PublicEmitM := ReaderT Context (StateRefT State CompilerM)

/-- Build the emitter context, including the current function and parameters. -/
abbrev Context.mk := pinned.context

/-- Build the emitter state from the output buffer and name caches. -/
abbrev State.mk := pinned.state

/-- Read the accumulated C output. -/
abbrev State.buf := pinned.buf

/-- Lean's output class. Its concrete implementation belongs to the pinned package. -/
@[no_expose] def EmitToString : Type → Type := pinned.Text

attribute [class] EmitToString

@[no_expose] instance (priority := low) [i : ToString α] : EmitToString α := pinned.text i

@[no_expose] instance : EmitToString Name := pinned.nameText

@[no_expose] instance : EmitToString FVarId := pinned.fvarText

@[no_expose] instance : EmitToString (Arg .impure) := pinned.argText

/-- C name of Lean's entry point. -/
abbrev leanMainFn := pinned.leanMainFn

/-- Read the name of the current module. -/
abbrev getModName := pinned.getModName

/-- Read the name of the initializer for `phases`. -/
abbrev getModInitFn := pinned.getModInitFn

/-- Read the local declarations in emission order. -/
abbrev getLocalDecls := pinned.getLocalDecls

/-- Write a value to the emitter's buffer. -/
@[no_expose] def emit {α : Type} [EmitToString α] (a : α) : PublicEmitM Unit :=
  pinned.emit ‹EmitToString α› a

/-- Write a value followed by a newline. -/
@[no_expose] def emitLn {α : Type} [EmitToString α] (a : α) : PublicEmitM Unit :=
  pinned.emitLn ‹EmitToString α› a

/-- Write one line per value. -/
@[no_expose] def emitLns {α : Type} [EmitToString α] (as : List α) : PublicEmitM Unit :=
  pinned.emitLns ‹EmitToString α› as

/-- Write a C application with one argument. -/
@[no_expose] def emitCApp1 {α : Type} [EmitToString α] (fn : String) (arg : α) :
    PublicEmitM Unit :=
  pinned.emitCApp1 ‹EmitToString α› fn arg

/-- Compute the C name of a declaration. -/
abbrev toCName := pinned.toCName

/-- Write the C name of a declaration. -/
abbrev emitCName := pinned.emitCName

/-- Write the C initializer name of a declaration. -/
abbrev emitCInitName := pinned.emitCInitName

/-- The unboxing operation for an impure type. -/
abbrev unboxOpName := pinned.unboxOpName

/-- Emit a call and propagate errors to the caller. -/
abbrev withErrRet := pinned.withErrRet

/-- Emit the persistent-object marker when the declaration denotes an object. -/
abbrev emitMarkPersistent := pinned.emitMarkPersistent

/-- Emit initialization code for one declaration. -/
abbrev emitDeclInit := pinned.emitDeclInit

/-- Emit the file header. -/
abbrev emitFileHeader := pinned.emitFileHeader

/-- Emit the function declarations. -/
abbrev emitFnDecls := pinned.emitFnDecls

/-- Emit the function definitions. -/
abbrev emitFns := pinned.emitFns

/-- Emit the module initializer for a phase. -/
abbrev emitInitFn := pinned.emitInitFn

/-- Emit the compatibility initializer. -/
abbrev emitLegacyInitFn := pinned.emitLegacyInitFn

/-- Emit the C entry point when the module defines `main`. -/
abbrev emitMainFnIfNeeded := pinned.emitMainFnIfNeeded

/-- Emit the file footer. -/
abbrev emitFileFooter := pinned.emitFileFooter

/-- Run all of Lean's C emission stages in sequence. -/
abbrev main := pinned.main

/-- The pinned emitter `Context` for the given local declarations, other-module signatures and module name, with its
remaining two fields set to `default` and `#[]`. -/
def Context.create
    (localDeclarations : Array (Decl .impure))
    (otherModuleDeclarations : Array (Signature .impure))
    (moduleName : Name) : Context :=
  Context.mk
    localDeclarations otherModuleDeclarations moduleName default #[]

/-- The initial pinned emitter `State`: an empty output buffer and the other three fields empty. -/
def State.empty : State :=
  State.mk "" {} {} {}

/--
The exact pinned `emitFileHeader` body, restated with exposed names.
-/
def reconstructedFileHeader : PublicEmitM Unit := do
  let environment ← getEnv
  let moduleName ← getModName
  emitLn "// Lean compiler output"
  emitLn s!"// Module: {moduleName}"
  emit "// Imports:"
  environment.imports.forM fun imported =>
    emit (" " ++ toString imported)
  emitLn ""
  emitLn "#include <lean/lean.h>"
  emitLns [
    "#if defined(__clang__)",
    "#pragma clang diagnostic ignored \"-Wunused-parameter\"",
    "#pragma clang diagnostic ignored \"-Wunused-label\"",
    "#elif defined(__GNUC__) && !defined(__CLANG__)",
    "#pragma GCC diagnostic ignored \"-Wunused-parameter\"",
    "#pragma GCC diagnostic ignored \"-Wunused-label\"",
    "#pragma GCC diagnostic ignored \"-Wunused-but-set-variable\"",
    "#endif",
    "#ifdef __cplusplus",
    "extern \"C\" {",
    "#endif"
  ]

/--
The exact pinned `emitFileFooter` body, restated with exposed names.
-/
def reconstructedFileFooter : PublicEmitM Unit :=
  emitLns [
    "#ifdef __cplusplus",
    "}",
    "#endif"
  ]

/--
The exact pinned error-propagating call wrapper.
-/
def reconstructedWithErrRet
    (emitIOResult : PublicEmitM Unit) : PublicEmitM Unit := do
  emit "res = "
  emitIOResult
  emitLn ";"
  emitLn "if (lean_io_result_is_error(res)) return res;"

/--
The exact pinned persistent-object marking helper.
-/
def reconstructedEmitMarkPersistent
    (declaration : Decl .impure) : PublicEmitM Unit := do
  if declaration.type.isObj then
    emitCApp1
      "lean_mark_persistent"
      (← toCName declaration.name)
    emitLn ";"

/--
The exact pinned per-declaration initialization decision tree.
-/
def reconstructedEmitDeclInit
    (declaration : Decl .impure)
    (isBuiltin : Bool) : PublicEmitM Unit := do
  let environment ← getEnv
  if
      (isBuiltin &&
          isIOUnitBuiltinInitFn environment declaration.name) ||
        isIOUnitInitFn environment declaration.name then
    withErrRet do
      emitCName declaration.name
      emit "()"
    emitLn "lean_dec_ref(res);"
  else if declaration.params.isEmpty then
    if let some initializer :=
        (guard isBuiltin *>
          getBuiltinInitFnNameFor?
            environment declaration.name) <|>
        getInitFnNameFor? environment declaration.name then
      withErrRet do
        emitCName initializer
        emit "()"
      emitCName declaration.name
      if declaration.type.isScalar then
        emitLn <|
          " = " ++ unboxOpName declaration.type ++
            "(lean_io_result_get_value(res));"
      else
        emitLn " = lean_io_result_get_value(res);"
        emitMarkPersistent declaration
      emitLn "lean_dec_ref(res);"
    else if
        !(isClosedTermName environment declaration.name ||
          isSimpleGroundDecl environment declaration.name) then
      emitCName declaration.name
      emit " = "
      emitCInitName declaration.name
      emitLn "();"
      emitMarkPersistent declaration

/--
The exact pinned phase-specific module-initialization emitter.
-/
def reconstructedEmitInitFn
    (phases : IRPhases) : PublicEmitM Unit := do
  let environment ← getEnv
  let importedInitializationFunctions ←
    environment.imports.filterMapM fun imported => do
      if
          phases != .all &&
            imported.isMeta != (phases == .comptime) then
        return none
      let some moduleIndex :=
          environment.getModuleIdx? imported.module
        | throwError "(internal) import without module index"
      let package? :=
        environment.getModulePackageByIdx? moduleIndex
      let functionName :=
        mkModuleInitializationFunctionName
          (phases :=
            if phases == .all then
              .all
            else if imported.isMeta then
              .runtime
            else
              phases)
          imported.module package?
      emitLn s!"lean_object* {functionName}(uint8_t builtin);"
      return some functionName
  let moduleName ← getModName
  let runtimeInitialization? :=
    if phases == .comptime then
      none
    else if
        usesModuleFrom environment `Lean &&
          !(`Lean).isPrefixOf moduleName then
      some "lean_initialize"
    else
      some "lean_initialize_runtime_module"
  if let some function := runtimeInitialization? then
    emitLn s!"void {function}();"
  let initialized :=
    s!"_G_{mkModuleInitializationPrefix phases}initialized"
  emitLns [
    s!"static bool {initialized} = false;",
    s!"LEAN_EXPORT lean_object* {← getModInitFn (phases := phases)}(uint8_t builtin) \{",
    "lean_object * res;",
    s!"if ({initialized}) return lean_io_result_mk_ok(lean_box(0));",
    s!"{initialized} = true;"
  ]
  if let some function := runtimeInitialization? then
    emitLn s!"{function}();"
  importedInitializationFunctions.forM fun functionName => do
    withErrRet do
      emit s!"{functionName}(builtin)"
    emitLn "lean_dec_ref(res);"
  for declaration in (← getLocalDecls) do
    if
        phases == .all ||
          (phases == .comptime) ==
            isMarkedMeta environment declaration.name then
      emitDeclInit declaration (isBuiltin := phases != .comptime)
  emitLn "return lean_io_result_mk_ok(lean_box(0));"
  emitLn "}"

/--
The exact pinned compatibility initializer used beside split module phases.
-/
def reconstructedEmitLegacyInitFn : PublicEmitM Unit := do
  let environment ← getEnv
  let importedInitializationFunctions ←
    environment.imports.filterMapM fun imported => do
      let some moduleIndex :=
          environment.getModuleIdx? imported.module
        | throwError "(internal) import without module index"
      let package? :=
        environment.getModulePackageByIdx? moduleIndex
      let functionName :=
        mkModuleInitializationFunctionName
          imported.module package?
      emitLn s!"lean_object* {functionName}(uint8_t builtin);"
      return some functionName
  let initialized := s!"_G_initialized"
  emitLns [
    s!"static bool {initialized} = false;",
    s!"LEAN_EXPORT lean_object* {← getModInitFn (phases := .all)}(uint8_t builtin) \{",
    "lean_object * res;",
    s!"if ({initialized}) return lean_io_result_mk_ok(lean_box(0));",
    s!"{initialized} = true;"
  ]
  importedInitializationFunctions.forM fun functionName => do
    withErrRet do
      emit s!"{functionName}(builtin)"
    emitLn "lean_dec_ref(res);"
  withErrRet do
    emit s!"{← getModInitFn (phases := .runtime)}(builtin)"
  emitLn "lean_dec_ref(res);"
  withErrRet do
    emit s!"{← getModInitFn (phases := .comptime)}(builtin)"
  emitLn "lean_dec_ref(res);"
  emitLn s!"return {← getModInitFn (phases := .all)}(builtin);"
  emitLn "}"

/--
The exact pinned optional executable-entry-point emitter.
-/
def reconstructedEmitMainFnIfNeeded : PublicEmitM Unit := do
  if let some mainFunction ← hasMainFn then
    emitMainFn mainFunction
where
  hasMainFn : PublicEmitM (Option (Decl .impure)) := do
    return (← getLocalDecls).find? (·.name == `main)

  emitMainFn (declaration : Decl .impure) : PublicEmitM Unit := do
    let .code .. := declaration.value
      | throwError "Expected Lean function declaration as `main`"
    let parameters := declaration.params
    if parameters.size != 1 && parameters.size != 2 then
      throwError
        "invalid main function, incorrect arity when generating code"
    let environment ← getEnv
    emitLns [
      "char ** lean_setup_args(int argc, char ** argv);",
      "#if defined(WIN32) || defined(_WIN32)",
      "#include <windows.h>",
      "#endif",
      "lean_object* run_main(int argc, char ** argv) {"
    ]
    if parameters.size == 2 then
      emitLns [
        "    lean_object* in = lean_box(0);",
        "    int i = argc;",
        "    while (i > 1) {",
        "      lean_object* n;",
        "      i--;",
        "      n = lean_alloc_ctor(1,2,0); lean_ctor_set(n, 0, lean_mk_string(argv[i])); lean_ctor_set(n, 1, in);",
        "      in = n;",
        "    }"
      ]
      emitLn <| "    return " ++ leanMainFn ++ "(in);"
    else
      emitLn <| "    return " ++ leanMainFn ++ "();"
    emitLns [
      "}",
      "int main(int argc, char ** argv) {",
      "#if defined(WIN32) || defined(_WIN32)",
      "  SetErrorMode(SEM_FAILCRITICALERRORS);",
      "  SetConsoleOutputCP(CP_UTF8);",
      "#endif",
      "  lean_object* res;",
      "  argv = lean_setup_args(argc, argv);",
      s!"  res = {← getModInitFn
        (phases :=
          if environment.header.isModule then
            .runtime
          else
            .all)}(1 /* builtin */);",
      "  lean_io_mark_end_initialization();",
      "  if (lean_io_result_is_ok(res)) {",
      "    lean_dec_ref(res);",
      "    lean_init_task_manager();",
      "    res = lean_run_main(&run_main, argc, argv);",
      "  }"
    ]
    let returnType :=
      environment.find? `main |>.get! |>.type |>.getForallBody
    let returnType := returnType.appArg!
    let hasExitCode :=
      returnType.isConstOf ``UInt32
    emitLns [
      "  lean_finalize_task_manager();",
      "  if (lean_io_result_is_ok(res)) {",
      "    int ret = " ++
        if hasExitCode then
          "lean_unbox_uint32(lean_io_result_get_value(res));"
        else
          "0;",
      "    lean_dec_ref(res);",
      "    return ret;",
      "  } else {",
      "    lean_io_result_show_error(res);",
      "    lean_dec_ref(res);",
      "    return 1;",
      "  }"
    ]
    emitLn "}"

/--
The exact private `main` body, restated with public names. Reflexivity proves
that the bridge refers to the pinned implementation rather than a behavioral
approximation.
-/
def reconstructedMain : PublicEmitM Unit := do
  emitFileHeader
  emitFnDecls
  emitFns
  if (← getEnv).header.isModule then
    emitInitFn (phases := .runtime)
    emitInitFn (phases := .comptime)
    emitLegacyInitFn
  else
    emitInitFn (phases := .all)
  emitMainFnIfNeeded
  emitFileFooter

end CertiLean.EmitC.UpstreamBridge

/-!
## Public EmitC composition

This module restates Lean 4.37.0's public `emitCForDecls` entry point through
the pinned aliases in `UpstreamBridge`. The equality theorem is
definitionally exact: it checks the declaration collection, source-order sort,
impure compiler phase, emitter context, initial state, and final buffer
projection used by the upstream implementation.
-/

namespace CertiLean.EmitC.OutputComposition

open Lean
open Lean.Compiler.LCNF
open UpstreamBridge

/-- Lean's `emitCForDecls` restated through the pinned aliases: collect the used declarations, sort the local ones by
their impure declaration index, run `reconstructedMain` from `Context.create` and `State.empty` in the impure phase,
and return the output buffer. -/
def emitCForDeclsViaBridge
    (moduleName : Name)
    (declarationNames : Array Name) :
    CoreM String := do
  let (localDeclarations, otherModuleDeclarations) ←
    collectUsedDecls declarationNames
  let environment ← getEnv
  let indexMap :=
    getImpureDeclIndices environment declarationNames
  let localDeclarations :=
    localDeclarations.qsort fun left right =>
      indexMap[left.name]! < indexMap[right.name]!
  let (_, finalState) ←
    reconstructedMain
      |>.run
          (Context.create
            localDeclarations otherModuleDeclarations moduleName)
      |>.run State.empty
      |>.run (phase := .impure)
  return State.buf finalState

end CertiLean.EmitC.OutputComposition
