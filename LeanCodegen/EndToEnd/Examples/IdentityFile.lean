/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Examples
import LeanCodegen.EndToEnd.NameText

/-!
# The C file of `Examples.identity`

`certify_codegen identity` in `EndToEnd.Examples` records what Lean's compiler
and emitter compute for `emitCForDecls` on `identity`, evaluates the pipeline on
that recording in the kernel, and proves `identity.codegen.refines` and
`identity.codegen.returns` about the Clight program `identity.codegen.program`.

This module writes the C text of that recording out as `identity.codegen.lines`,
one literal per line, and `identity.codegen.file` joins the lines, each followed
by a newline. `identity.codegen.output_eq` proves that the transparent emitter's
C file `identity.codegen.evaluation.output identity.codegen.record` is `file`:
the kernel computes the text and compares it with the literal.

A script can read the literal lines from this module, write `file` to a C
file and compile it with CompCert and with `leanc`; the C text it compiles is
the text the kernel computed. `identity.codegen.file_certificate` gives that text the
complete-program certificate whose program is `identity.codegen.program`, the
program of `identity.codegen.returns`. For the program CompCert builds from the
file, the theorem still relies on CompCert's front end turning the file and
`lean.h` into that program, and on CompCert's correctness proof, which is in
Rocq.

Lean's real emitter does not enter this argument. `certify_codegen` runs
`check_bridge` on the recording, which runs `emitCForDecls` while the build
elaborates `EndToEnd.Examples` and fails unless it returns the recorded data.
That check shows that `file` is the C file Lean itself produces for the call,
so the theorem is about the code a Lean user gets. No proof depends on it.

Two parts of the transparent emitter do not reduce well in the kernel. The file
header prints names with `toString`, which `NameText.toString_eq` rewrites into a
join of the name components. The Surface-C renderers use well-founded
recursion, and `simp` unfolds them on `identity.codegen.unit`, the function
section as a constructor term. The kernel evaluates the rest, including the
initialization text. The file is a list of lines because the kernel expands a
string literal into a byte list whose traversal is quadratic in its length.
-/

namespace LeanCodegen.EndToEnd.Examples.identity.codegen

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/-- A code block that starts with a `return` has no declaration prefix. -/
theorem codeBlock_return_render (value : Option Surface.Expr)
    (rest : List Surface.Statement) :
    (Surface.Statement.codeBlock (.return value :: rest)).render =
      "{\n" ++ Surface.Statement.renderAll (.return value :: rest) ++ "}\n" := by
  simpa [Surface.Statement.codeDeclarations,
    Surface.Statement.renderCodeDeclarationList] using
    Surface.Statement.codeBlock_codeDeclarations_render []
      (.return value :: rest) trivial

/-- The recording is for the module `LeanCodegen.EndToEnd.Examples`. -/
theorem moduleName_eq : record.moduleName = `LeanCodegen.EndToEnd.Examples :=
  rfl

/-- The recording is for the one declaration `identity`. -/
theorem declarationNames_eq : record.declarationNames = #[``identity] :=
  rfl

/-- The imports of `LeanCodegen.EndToEnd.Examples`, as the recording stores them. -/
theorem imports_eq :
    record.environment.imports =
      #[{ module := `Init, importAll := false, isExported := true, isMeta := false },
        { module := `Init, importAll := false, isExported := true, isMeta := true },
        { module := `LeanCodegen.Tactic.Codegen.Certify, importAll := false,
          isExported := true, isMeta := false }] :=
  rfl

/-- The function section of the evaluation of `record`, as a constructor term. -/
kernel_eval unit : Surface.TranslationUnit :=
  (evaluate Config.lp64 record).map Evaluation.unit

/-- The function section of `evaluation` is `unit`. -/
theorem evaluation_unit : evaluation.unit = unit := by
  have computed := unit_eq
  rw [evaluation_eq] at computed
  exact Except.ok.inj computed

/-- The lines of the C file of `record`. -/
def lines : List String := [
  "// Lean compiler output",
  "// Module: LeanCodegen.EndToEnd.Examples",
  "// Imports: public import Init public meta import Init public import \
    LeanCodegen.Tactic.Codegen.Certify",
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
  "#endif",
  "LEAN_EXPORT uint32_t lp_leanCodegen_LeanCodegen_EndToEnd_Examples_identity(uint32_t);",
  "LEAN_EXPORT uint32_t \
    lp_leanCodegen_LeanCodegen_EndToEnd_Examples_identity(uint32_t v_x_1_){",
  "_start:",
  "{",
  "return v_x_1_;",
  "}",
  "}",
  "lean_object* initialize_Init(uint8_t builtin);",
  "lean_object* initialize_Init(uint8_t builtin);",
  "lean_object* initialize_leanCodegen_LeanCodegen_Tactic_Codegen_Certify(uint8_t builtin);",
  "void lean_initialize();",
  "static bool _G_initialized = false;",
  "LEAN_EXPORT lean_object* \
    initialize_leanCodegen_LeanCodegen_EndToEnd_Examples(uint8_t builtin) {",
  "lean_object * res;",
  "if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));",
  "_G_initialized = true;",
  "lean_initialize();",
  "res = initialize_Init(builtin);",
  "if (lean_io_result_is_error(res)) return res;",
  "lean_dec_ref(res);",
  "res = initialize_Init(builtin);",
  "if (lean_io_result_is_error(res)) return res;",
  "lean_dec_ref(res);",
  "res = initialize_leanCodegen_LeanCodegen_Tactic_Codegen_Certify(builtin);",
  "if (lean_io_result_is_error(res)) return res;",
  "lean_dec_ref(res);",
  "return lean_io_result_mk_ok(lean_box(0));",
  "}",
  "#ifdef __cplusplus",
  "}",
  "#endif"]

/-- The C file of `record`: `lines`, each ended by a newline. -/
def file : String :=
  Envelope.renderLines lines

/--
The transparent emitter produces `file` for `record`. The proof turns the
header's `toString` calls, which compare names by bytes, into Lean's with
`Utf8.Name.toString_bytesToString` and `Utf8.Import.toString_bytesToString`,
rewrites them with `NameText.toString_eq` and unfolds the Surface-C renderers
on `unit`; the kernel evaluates everything else and compares the result with
the literal.
-/
theorem output_eq : evaluation.output record = file := by
  have moduleText :=
    NameText.toString_eq (name := `LeanCodegen.EndToEnd.Examples) (by decide +kernel)
  have initText :=
    NameText.toString_eq (name := `Init) (by decide +kernel)
  have certifyText :=
    NameText.toString_eq (name := `LeanCodegen.Tactic.Codegen.Certify)
      (by decide +kernel)
  rw [Evaluation.output, moduleName_eq, imports_eq, evaluation_unit]
  simp only [unit, Envelope.fileHeaderText, Envelope.renderImports,
    Utf8.Name.toString_bytesToString, Utf8.Import.toString_bytesToString,
    NameText.toString_import, List.map_cons, List.map_nil, moduleText, initText,
    certifyText, Surface.TranslationUnit.render, Surface.ExternalItem.renderAll,
    Surface.ExternalItem.render, Surface.FunctionDeclaration.render,
    Surface.FunctionDefinition.render, Surface.Linkage.render, Surface.CType.render,
    Surface.renderParameters, Surface.Parameter.render,
    Surface.CType.renderDeclaration, Surface.Statement.renderAll,
    Surface.Statement.render, Surface.Expr.render, ↓codeBlock_return_render]
  decide +kernel

/--
`file` has a complete-program certificate whose assembled program is
`program.input`, the program of `identity.codegen.refines` and
`identity.codegen.returns`. The certificate is `input.programCertificate`, the
certificate of the evaluation, carried along `output_eq`.
-/
theorem file_certificate :
    ∃ certificate :
        Program.Certificate `LeanCodegen.EndToEnd.Examples #[``identity] file
          input.resolved input.runtime LP64ClightContext.context
          Config.lp64Facts.header Config.lp64.main,
      certificate.program = program.input := by
  rw [← output_eq, ← moduleName_eq, ← declarationNames_eq]
  exact ⟨input.programCertificate, rfl⟩

end LeanCodegen.EndToEnd.Examples.identity.codegen
