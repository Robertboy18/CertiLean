/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.NameBytes

/-!
# Deterministic text surrounding Lean's emitted C declarations

The pinned emitter's file header depends only on the requested module name and
the import array in the environment used by the emitter. The file footer is
fixed. This module gives transparent text specifications for those two stages.

Initialization functions and the optional executable `main` occur between the
verified function section and this footer and are modeled separately.
-/

@[expose] public section

namespace CertiLean.EmitC.Envelope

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

/-- The generated header includes the pinned runtime before any declaration in the function section. -/
theorem fileHeaderText_runtimeInclude (moduleName : Name) (imports : Array Import) :
    ∃ before after, fileHeaderText moduleName imports = before ++ "#include <lean/lean.h>\n" ++ after := by
  have included (preamble : String) (lines : List String) :
      ∃ before after, preamble ++ renderLines ("#include <lean/lean.h>" :: lines) =
        before ++ "#include <lean/lean.h>\n" ++ after := by
    exact ⟨preamble, renderLines lines, by simp [renderLines, String.append_assoc]⟩
  unfold fileHeaderText
  simpa only [String.append_assoc] using included
    (renderLines ["// Lean compiler output", s!"// Module: {moduleName}"] ++
      "// Imports:" ++ renderImports imports ++ "\n") _

end ByteComparisons

/-- The fixed file footer text of the pinned emitter, which closes the `extern "C"` block under `__cplusplus`. -/
def fileFooterText : String :=
  renderLines [
    "#ifdef __cplusplus",
    "}",
    "#endif"
  ]

end CertiLean.EmitC.Envelope
