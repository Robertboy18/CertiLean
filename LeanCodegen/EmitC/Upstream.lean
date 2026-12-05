/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import Lean.Compiler.LCNF.EmitC
import Lean.Elab.Command
import LeanCodegen.EmitC.NameBytes

/-!
# Pinned access to Lean's emitter

Lean 4.35 exports `emitCForDecls` but keeps its emitter state and stage actions
private. This module names those private stages through pinned aliases, restates
the public entry point through them, and gives the deterministic header and footer
text that surrounds the emitted declarations.
-/

/-!
## Deterministic text surrounding Lean's emitted C declarations

The pinned emitter's file header depends only on the requested module name and
the import array in the environment used by the emitter. The file footer is
fixed. This module gives transparent text specifications for those two stages.

Initialization functions and the optional executable `main` occur between the
verified function section and this footer and are modeled separately.
-/

namespace LeanCodegen.EmitC.Envelope

open Lean

/-- The concatenation of the lines, each followed by a newline. -/
def renderLines : List String → String
  | [] =>
      ""
  | line :: lines =>
      line ++ "\n" ++ renderLines lines

section ByteComparisons

attribute [local instance high] Utf8.Name.bytesToString Utf8.Import.bytesToString

/-- The import list of the file header: each import rendered with `toString` (by `Utf8.Import.bytesToString`, Lean's
text of the import with the comparisons of its escape flag by UTF-8 bytes) and preceded by one space. -/
def renderImports (imports : Array Import) : String :=
  String.join <|
    imports.toList.map fun imported =>
      " " ++ toString imported

/-- The pinned emitter's file header text for module `moduleName` and imports `imports`: the module and import
comments (the module name printed by `Utf8.Name.bytesToString`, Lean's text of the name with the comparisons of its
escape flag by UTF-8 bytes), the `lean/lean.h` include, the warning pragmas and the opening `extern "C"` block. -/
def fileHeaderText
    (moduleName : Name)
    (imports : Array Import) : String :=
  renderLines [
    "// Lean compiler output",
    s!"// Module: {moduleName}"
  ] ++
  "// Imports:" ++ renderImports imports ++ "\n" ++
  renderLines [
    "#include <lean/lean.h>",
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

end ByteComparisons

/-- The fixed file footer text of the pinned emitter, which closes the `extern "C"` block under `__cplusplus`. -/
def fileFooterText : String :=
  renderLines [
    "#ifdef __cplusplus",
    "}",
    "#endif"
  ]

end LeanCodegen.EmitC.Envelope

/-!
## Pinned access to Lean's internal C-emission stages

Lean 4.35.0 exports `emitCForDecls`, but its emitter context, state, and stage
actions are private to `Lean.Compiler.LCNF.EmitC`. The declarations still occur
in the kernel environment because the public entry point refers to them.

The command below creates ordinary, kernel-checked aliases to the exact private
constants of the pinned Lean revision. Missing or renamed
upstream declarations make this module fail to elaborate. No axiom or unsafe
definition is introduced.
-/

namespace LeanCodegen.EmitC.UpstreamBridge

open Lean
open Lean.Elab.Command

syntax "expose_pinned_emitc_stages" : command

elab_rules : command
  | `(expose_pinned_emitc_stages) => do
      let aliases : Array (Name × Name) := #[
        (`Lean.Compiler.LCNF.Context,
          `LeanCodegen.EmitC.UpstreamBridge.Context),
        (`Lean.Compiler.LCNF.Context.mk,
          `LeanCodegen.EmitC.UpstreamBridge.Context.mk),
        (`Lean.Compiler.LCNF.State,
          `LeanCodegen.EmitC.UpstreamBridge.State),
        (`Lean.Compiler.LCNF.State.mk,
          `LeanCodegen.EmitC.UpstreamBridge.State.mk),
        (`Lean.Compiler.LCNF.State.buf,
          `LeanCodegen.EmitC.UpstreamBridge.State.buf),
        (`Lean.Compiler.LCNF.leanMainFn,
          `LeanCodegen.EmitC.UpstreamBridge.leanMainFn),
        (`Lean.Compiler.LCNF.getModName,
          `LeanCodegen.EmitC.UpstreamBridge.getModName),
        (`Lean.Compiler.LCNF.getModInitFn,
          `LeanCodegen.EmitC.UpstreamBridge.getModInitFn),
        (`Lean.Compiler.LCNF.getLocalDecls,
          `LeanCodegen.EmitC.UpstreamBridge.getLocalDecls),
        (`Lean.Compiler.LCNF.emit,
          `LeanCodegen.EmitC.UpstreamBridge.emit),
        (`Lean.Compiler.LCNF.emitLn,
          `LeanCodegen.EmitC.UpstreamBridge.emitLn),
        (`Lean.Compiler.LCNF.emitLns,
          `LeanCodegen.EmitC.UpstreamBridge.emitLns),
        (`Lean.Compiler.LCNF.emitCApp1,
          `LeanCodegen.EmitC.UpstreamBridge.emitCApp1),
        (`Lean.Compiler.LCNF.toCName,
          `LeanCodegen.EmitC.UpstreamBridge.toCName),
        (`Lean.Compiler.LCNF.emitCName,
          `LeanCodegen.EmitC.UpstreamBridge.emitCName),
        (`Lean.Compiler.LCNF.emitCInitName,
          `LeanCodegen.EmitC.UpstreamBridge.emitCInitName),
        (`Lean.Compiler.LCNF.ImpureType.Lean.Expr.unboxOpName,
          `LeanCodegen.EmitC.UpstreamBridge.unboxOpName),
        (`Lean.Compiler.LCNF.withErrRet,
          `LeanCodegen.EmitC.UpstreamBridge.withErrRet),
        (`Lean.Compiler.LCNF.emitMarkPersistent,
          `LeanCodegen.EmitC.UpstreamBridge.emitMarkPersistent),
        (`Lean.Compiler.LCNF.emitDeclInit,
          `LeanCodegen.EmitC.UpstreamBridge.emitDeclInit),
        (`Lean.Compiler.LCNF.emitFileHeader,
          `LeanCodegen.EmitC.UpstreamBridge.emitFileHeader),
        (`Lean.Compiler.LCNF.emitFnDecls,
          `LeanCodegen.EmitC.UpstreamBridge.emitFnDecls),
        (`Lean.Compiler.LCNF.emitFns,
          `LeanCodegen.EmitC.UpstreamBridge.emitFns),
        (`Lean.Compiler.LCNF.emitInitFn,
          `LeanCodegen.EmitC.UpstreamBridge.emitInitFn),
        (`Lean.Compiler.LCNF.emitLegacyInitFn,
          `LeanCodegen.EmitC.UpstreamBridge.emitLegacyInitFn),
        (`Lean.Compiler.LCNF.emitMainFnIfNeeded,
          `LeanCodegen.EmitC.UpstreamBridge.emitMainFnIfNeeded),
        (`Lean.Compiler.LCNF.emitFileFooter,
          `LeanCodegen.EmitC.UpstreamBridge.emitFileFooter),
        (`Lean.Compiler.LCNF.main,
          `LeanCodegen.EmitC.UpstreamBridge.main)
      ]
      for (userName, aliasName) in aliases do
        let source :=
          mkPrivateNameCore `Lean.Compiler.LCNF.EmitC userName
        let some information := (← getEnv).find? source
          | throwError
              "pinned EmitC declaration is unavailable: {userName}"
        let levels := information.levelParams.map Level.param
        liftCoreM <| addAndCompile <| .defnDecl {
          name := aliasName
          levelParams := information.levelParams
          type := information.type
          value := .const source levels
          hints := .abbrev
          safety := .safe
        }

expose_pinned_emitc_stages

syntax "expose_pinned_environment_fields" : command

elab_rules : command
  | `(expose_pinned_environment_fields) => do
      let aliases : Array (Name × Name) := #[
        (`Lean.EnvironmentHeader.mk,
          `LeanCodegen.EmitC.UpstreamBridge.EnvironmentHeader.mk),
        (`Lean.EnvironmentHeader.moduleName2Idx,
          `LeanCodegen.EmitC.UpstreamBridge.EnvironmentHeader.moduleName2Idx),
        (`Lean.Environment.lakeAdd,
          `LeanCodegen.EmitC.UpstreamBridge.Environment.addCheckedConstant),
        (`Lean.Kernel.Environment.mk,
          `LeanCodegen.EmitC.UpstreamBridge.KernelEnvironment.mk),
        (`Lean.Kernel.Environment.extensions,
          `LeanCodegen.EmitC.UpstreamBridge.KernelEnvironment.extensions),
        (`Lean.Kernel.Environment.irBaseExts,
          `LeanCodegen.EmitC.UpstreamBridge.KernelEnvironment.irBaseExts)
      ]
      for (userName, aliasName) in aliases do
        let source :=
          mkPrivateNameCore `Lean.Environment userName
        let some information := (← getEnv).find? source
          | throwError
              "pinned Environment declaration is unavailable: {userName}"
        let levels := information.levelParams.map Level.param
        liftCoreM <| addAndCompile <| .defnDecl {
          name := aliasName
          levelParams := information.levelParams
          type := information.type
          value := .const source levels
          hints := .abbrev
          safety := .safe
        }

expose_pinned_environment_fields

open Lean.Compiler.LCNF
open Lean.Compiler.LCNF.ImpureType

/--
A source-level spelling of Lean's private emitter monad
`Lean.Compiler.LCNF.EmitM`, over the pinned `Context` and `State` aliases.
-/
abbrev PublicEmitM :=
  ReaderT Context (StateRefT State CompilerM)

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
Rebuild an environment header while changing only its module-system layout
flag, including the pinned cached module-name index.
-/
def EnvironmentHeader.withModuleMode
    (header : Lean.EnvironmentHeader)
    (isModule : Bool) :
    Lean.EnvironmentHeader :=
  EnvironmentHeader.mk
    header.trustLevel
    header.mainModule
    isModule
    header.imports
    header.regions
    header.modules
    (EnvironmentHeader.moduleName2Idx header)
    header.importAllModules
    header.moduleData

/--
Rebuild a pinned kernel environment with a replacement header while preserving
all kernel constants and extension state. This is used only by execution audits
that need to exercise both C-emitter module-layout branches.
-/
def KernelEnvironment.withHeader
    (environment : Lean.Kernel.Environment)
    (header : Lean.EnvironmentHeader) :
    Lean.Kernel.Environment :=
  KernelEnvironment.mk
    environment.constants
    environment.quotInit
    environment.diagnostics
    environment.const2ModIdx
    (KernelEnvironment.extensions environment)
    (KernelEnvironment.irBaseExts environment)
    header

/--
Clone an elaborator environment with only its kernel header replaced. The
public `ofKernelEnv` wrapper supplies a read-only environment suitable for the
emitter execution audit.
-/
def Environment.withHeaderForAudit
    (environment : Lean.Environment)
    (header : Lean.EnvironmentHeader) :
    Lean.Environment :=
  Lean.Environment.ofKernelEnv <|
    KernelEnvironment.withHeader
      (Lean.Environment.toKernelEnv environment)
      header

/--
Add a `ConstantInfo` already checked on the current elaboration branch to an
audit clone. `toKernelEnv` does not retain declarations that are still tracked
by the elaborator's asynchronous declaration map.
-/
def Environment.withCheckedConstantForAudit
    (environment : Lean.Environment)
    (information : Lean.ConstantInfo) :
    Lean.Environment :=
  Environment.addCheckedConstant environment information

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

/-- `reconstructedFileHeader` is definitionally equal to the pinned `emitFileHeader`. -/
theorem reconstructedFileHeader_eq_upstream :
    reconstructedFileHeader = emitFileHeader := by
  rfl

/--
The exact pinned `emitFileFooter` body, restated with exposed names.
-/
def reconstructedFileFooter : PublicEmitM Unit :=
  emitLns [
    "#ifdef __cplusplus",
    "}",
    "#endif"
  ]

/-- `reconstructedFileFooter` is definitionally equal to the pinned `emitFileFooter`. -/
theorem reconstructedFileFooter_eq_upstream :
    reconstructedFileFooter = emitFileFooter := by
  rfl

/--
The exact pinned error-propagating call wrapper.
-/
def reconstructedWithErrRet
    (emitIOResult : PublicEmitM Unit) : PublicEmitM Unit := do
  emit "res = "
  emitIOResult
  emitLn ";"
  emitLn "if (lean_io_result_is_error(res)) return res;"

/-- `reconstructedWithErrRet` is definitionally equal to the pinned `withErrRet`. -/
theorem reconstructedWithErrRet_eq_upstream :
    reconstructedWithErrRet = withErrRet := by
  rfl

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

/-- `reconstructedEmitMarkPersistent` is definitionally equal to the pinned `emitMarkPersistent`. -/
theorem reconstructedEmitMarkPersistent_eq_upstream :
    reconstructedEmitMarkPersistent = emitMarkPersistent := by
  rfl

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

/-- `reconstructedEmitDeclInit` is definitionally equal to the pinned `emitDeclInit`. -/
theorem reconstructedEmitDeclInit_eq_upstream :
    reconstructedEmitDeclInit = emitDeclInit := by
  rfl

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

/-- `reconstructedEmitInitFn` is definitionally equal to the pinned `emitInitFn`. -/
theorem reconstructedEmitInitFn_eq_upstream :
    reconstructedEmitInitFn = emitInitFn := by
  rfl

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

/-- `reconstructedEmitLegacyInitFn` is definitionally equal to the pinned `emitLegacyInitFn`. -/
theorem reconstructedEmitLegacyInitFn_eq_upstream :
    reconstructedEmitLegacyInitFn = emitLegacyInitFn := by
  rfl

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

/-- `reconstructedEmitMainFnIfNeeded` is definitionally equal to the pinned `emitMainFnIfNeeded`. -/
theorem reconstructedEmitMainFnIfNeeded_eq_upstream :
    reconstructedEmitMainFnIfNeeded = emitMainFnIfNeeded := by
  rfl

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

/-- `reconstructedMain` is definitionally equal to the pinned private emitter `main`. -/
theorem reconstructedMain_eq_upstream :
    reconstructedMain = main := by
  rfl

end LeanCodegen.EmitC.UpstreamBridge

/-!
## Public EmitC composition

This module restates Lean 4.35.0's public `emitCForDecls` entry point through
the pinned aliases in `UpstreamBridge`. The equality theorem is
definitionally exact: it checks the declaration collection, source-order sort,
impure compiler phase, emitter context, initial state, and final buffer
projection used by the upstream implementation.
-/

namespace LeanCodegen.EmitC.OutputComposition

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

/--
The public emitter is exactly the bridged private-stage composition, not a
separately implemented approximation.
-/
theorem emitCForDeclsViaBridge_eq :
    emitCForDeclsViaBridge = emitCForDecls := by
  funext moduleName declarationNames
  simp only [emitCForDeclsViaBridge, emitCForDecls,
    reconstructedMain_eq_upstream]
  rfl

end LeanCodegen.EmitC.OutputComposition
