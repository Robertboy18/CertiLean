/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.FrontEnd.Read.Parse
import CertiLeanAsm.FrontEnd.Render
import CertiLeanAsm.FrontEnd.Elab
import CertiLean.ToClight.Init

/-!
# Reading the C text that Lean's emitter prints

* `parseChars` reads the characters of a translation unit in the image of
  `Surface.TranslationUnit.render` (`Read.lex`, then `Read.unitOfTokens`); it is the form the kernel
  evaluates quickly, since it does not decode the UTF-8 bytes of a `String` (the kernel unfolds the
  well-founded recursion of `ByteArray.utf8Decode?` for that).
* `parse` reads a `String` with `parseChars` and keeps the result only if it prints back as the
  text, so `render_of_parse` holds for every text: what `parse` reads prints as the text it was
  read from. `parse_render` gives, for every unit `u`, `parse u.render = .ok reading` from three
  facts on lists of characters that the kernel checks quickly: `u.renderChars = chars`,
  `parseChars chars = .ok reading` and `reading.renderChars = chars`
  (`TranslationUnit.toList_render`, `FrontEnd.Render`).
* `read t text q` is the CompCert C program of the text `text`: `parse` and then the elaboration
  `Elab.program t` within the Clight program `q`. It is the trusted reader and elaborator of the
  front end; `read_of_parse` computes it from a reading and its elaboration.
* `readFile` reads a whole emitted C file into a `File` (`Read.file`): the file header of
  `Envelope.fileHeaderText` (its module and import comment lines and the fixed preamble), the
  function section (a `Surface.TranslationUnit`), the initialization functions (an
  `InitializationClight.Program`) and the footer `Envelope.fileFooterText`; `header_eq` shows that
  the header is `Envelope.fileHeaderText`. `File.render` prints a `File` back, `readFile` keeps
  only a file that prints back as the text (`render_of_readFile`), and `File.unit` is the
  translation unit that the pipeline lowers for the file.

The initialization functions are not in the image of `TranslationUnit.render` (they print
`lean_object * res;`, `if (c) return v;` without `else`, `) {` and `= true`), so they are read as
the `InitializationClight.Statement`s that print them. A file with a `main` entry point is not
read.
-/

namespace CertiLean.FrontEnd

open CertiLean.EmitC
open CertiLean.EmitC.Surface
open Read

/-- The translation unit printed as the characters `chars`, or why `chars` are not the text of one.
-/
def parseChars (chars : List Char) : Except String TranslationUnit := do
  let tokens ← lex chars
  match unitOfTokens tokens with
  | .ok unit => .ok unit
  | .error failure => .error (failure.describe tokens)

/-- The value of `read` if `print` prints it as `text`, else the error of `read` or a mismatch. -/
def Read.checked {α} (print : α → String) (text : String) (read : Except String α) :
    Except String α := do
  let value ← read
  if print value = text then .ok value else .error "the reading does not print back as the text"

/-- A value that `Read.checked print text` returns prints as `text`. -/
theorem Read.print_of_checked {α} {print : α → String} {text : String} {read : Except String α}
    {value : α} (h : Read.checked print text read = .ok value) : print value = text := by
  unfold Read.checked at h
  cases read with
  | error => cases h
  | ok read =>
      by_cases same : print read = text
      · simp only [bind, Except.bind, same, ite_true, Except.ok.injEq] at h
        exact h ▸ same
      · simp only [bind, Except.bind, same, ite_false] at h
        cases h

/-- The translation unit printed as `text`, or why `text` is not the text of one: `parseChars` on
the characters of `text`, kept only if it prints back as `text` (`render_of_parse`). -/
def parse (text : String) : Except String TranslationUnit :=
  Read.checked TranslationUnit.render text (parseChars text.toList)

/-- A translation unit that `parse` reads from `text` prints as `text`. -/
theorem render_of_parse {text : String} {unit : TranslationUnit} (h : parse text = .ok unit) :
    unit.render = text :=
  Read.print_of_checked h

/-- `Read.checked print text read` is the value of `read` when `read` is that value and it prints
as `text`. -/
theorem Read.checked_of_print {α} {print : α → String} {text : String} {read : Except String α}
    {value : α} (h : read = .ok value) (same : print value = text) :
    Read.checked print text read = .ok value := by
  subst h
  simp [Read.checked, bind, Except.bind, same]

/-- **`parse` on the text of a unit, from facts on characters (every unit).** If `chars` are the
characters of the text of `unit` (`unit.renderChars`), `parseChars` reads them as `reading`, and
`reading` prints as the same characters, then `parse` reads `reading` from the text of `unit`
(`TranslationUnit.toList_render` and the injectivity of `String.toList`). -/
theorem parse_render {unit reading : TranslationUnit} {chars : List Char}
    (rendered : unit.renderChars = chars) (parsed : parseChars chars = .ok reading)
    (reprinted : reading.renderChars = chars) : parse unit.render = .ok reading :=
  Read.checked_of_print (by rw [TranslationUnit.toList_render, rendered, parsed])
    (String.toList_injective (by
      rw [TranslationUnit.toList_render, TranslationUnit.toList_render, rendered, reprinted]))

/-- **The trusted reader and elaborator.** The CompCert C program of the C text `text` within the
Clight program `q`: the translation unit that `parse` reads from `text`, elaborated by
`Elab.program t` (its functions from the unit, the helpers, `lean.h` bodies, entry wrapper,
externals and globals from `q`); `none` when `parse` or the elaboration fails. Nothing proves that
this is the meaning of `text` in C: like CompCert's parser and elaborator, it is trusted. -/
def read (t : Elab.Table) (text : String) (q : CompCert4Lean.Cfrontend.Clight.program) :
    Option CompCert4Lean.Cfrontend.Csyntax.program :=
  match parse text with
  | .ok unit => Elab.program t unit q
  | .error _ => none

/-- `read` gives the elaboration of what `parse` reads. -/
theorem read_of_parse {t : Elab.Table} {text : String} {q : CompCert4Lean.Cfrontend.Clight.program}
    {unit : TranslationUnit} {p : CompCert4Lean.Cfrontend.Csyntax.program}
    (parsed : parse text = .ok unit) (elaborated : Elab.program t unit q = some p) :
    read t text q = some p := by
  rw [read, parsed]
  exact elaborated

/-- The fixed lines of `Envelope.fileHeaderText` after the import comment: the `lean.h` include,
the warning pragmas and the opening `extern "C"` block. -/
def preamble : String :=
  Envelope.renderLines [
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

/-- The file header for the module text `module` and the import text `imports`: the comment lines
`// Lean compiler output`, `// Module: module` and `// Imports:imports`, then the `preamble`. -/
def header (module imports : String) : String :=
  Envelope.renderLines ["// Lean compiler output", "// Module: " ++ module] ++
    "// Imports:" ++ imports ++ "\n" ++ preamble

/-- `header` is the file header that the pinned emitter prints for a module and its imports. -/
theorem header_eq (moduleName : Lean.Name) (imports : Array Lean.Import) :
    header (toString moduleName) (Envelope.renderImports imports) =
      Envelope.fileHeaderText moduleName imports := by
  rw [← Utf8.Name.toString_bytesToString]
  rfl

/-- An emitted C file: the module and import texts of its header, its function section and its
initialization functions. -/
structure File where
  module : String
  imports : String
  functions : TranslationUnit
  initialization : InitializationClight.Program

/-- The text of an emitted C file: its `header`, the function section, the initialization functions
and the footer. -/
def File.render (file : File) : String :=
  header file.module file.imports ++ file.functions.render ++ file.initialization.render ++
    Envelope.fileFooterText

/-- The translation unit of an emitted C file: the function section followed by the
`InitializationClight.Program.surfaceUnit` of its initialization functions. -/
def File.unit (file : File) : TranslationUnit :=
  ⟨file.functions.items ++ file.initialization.surfaceUnit.items⟩

namespace Read

/-- The statement of an initialization function at the start of `tokens`
(`InitializationClight.Statement.render`); an assignment of `true` is `setTrue`. -/
def initStatement (fuel : Nat) : List Token →
    Except Failure (InitializationClight.Statement × List Token)
  | .keyword .if_ :: .space :: .punct .lparen :: tokens => do
      let (condition, rest) ← expr fuel 0 tokens
      let rest ← expect [.punct .rparen, .space, .keyword .return_, .space] rest
      let (value, rest) ← expr fuel 0 rest
      let rest ← expect [.punct .semicolon, .newline] rest
      .ok (.returnIf condition value, rest)
  | .keyword .return_ :: .space :: tokens => do
      let (value, rest) ← expr fuel 0 tokens
      let rest ← expect [.punct .semicolon, .newline] rest
      .ok (.return value, rest)
  | tokens => do
      let (left, rest) ← expr fuel 0 tokens
      match rest with
      | .punct .semicolon :: .newline :: rest => .ok (.expression left, rest)
      | .space :: .punct .assign :: .space :: .ident ['t', 'r', 'u', 'e'] :: .punct .semicolon ::
          .newline :: rest =>
          .ok (.setTrue left, rest)
      | .space :: .punct .assign :: .space :: rest => do
          let (right, rest) ← expr fuel 0 rest
          let rest ← expect [.punct .semicolon, .newline] rest
          .ok (.assign left right, rest)
      | rest => expected "`;` or ` = ` after an expression" rest

/-- The statements of an initialization function up to its `}`, in reverse order after `acc`. -/
def initStatements : Nat → List InitializationClight.Statement → List Token →
    Except Failure (List InitializationClight.Statement × List Token)
  | 0, _, rest => outOfFuel rest
  | _ + 1, acc, .punct .rbrace :: rest => .ok (acc.reverse, .punct .rbrace :: rest)
  | fuel + 1, acc, tokens => do
      let (next, rest) ← initStatement fuel tokens
      initStatements fuel (next :: acc) rest

/-- The line `lean_object* name(uint8_t builtin);` of an imported initializer, its name and the
tokens after it. -/
def importedDeclaration? : List Token → Option (String × List Token)
  | .keyword .leanObject :: .punct .star :: .space :: .ident name :: .punct .lparen ::
      .keyword .uint8 :: .space :: .ident ['b', 'u', 'i', 'l', 't', 'i', 'n'] :: .punct .rparen ::
      .punct .semicolon :: .newline :: rest =>
      some (String.ofList name, rest)
  | _ => none

/-- The imported initializer declarations at the start of `tokens`, in reverse order after `acc`. -/
def importedDeclarations : Nat → List String → List Token → List String × List Token
  | 0, acc, rest => (acc.reverse, rest)
  | fuel + 1, acc, tokens =>
      match importedDeclaration? tokens with
      | some (name, rest) => importedDeclarations fuel (name :: acc) rest
      | none => (acc.reverse, tokens)

/-- The initialization section at the start of `tokens` (`InitializationClight.Section.render`). -/
def initSection (fuel : Nat) (tokens : List Token) :
    Except Failure (InitializationClight.Section × List Token) := do
  let (imported, rest) := importedDeclarations fuel [] tokens
  let (runtime, rest) :=
    match rest with
    | .keyword .void :: .space :: .ident name :: .punct .lparen :: .punct .rparen ::
        .punct .semicolon :: .newline :: rest =>
        (some (String.ofList name), rest)
    | rest => (none, rest)
  match rest with
  | .keyword .static :: .space :: .keyword .bool :: .space :: .ident flag :: .space ::
      .punct .assign :: .space :: .ident ['f', 'a', 'l', 's', 'e'] :: .punct .semicolon ::
      .newline :: rest => do
      match rest with
      | .keyword .leanExport :: .space :: .keyword .leanObject :: .punct .star :: .space ::
          .ident function :: .punct .lparen :: .keyword .uint8 :: .space ::
          .ident ['b', 'u', 'i', 'l', 't', 'i', 'n'] :: .punct .rparen :: .space ::
          .punct .lbrace :: .newline :: rest => do
          let rest ← expect [.keyword .leanObject, .space, .punct .star, .space,
            .ident ['r', 'e', 's'], .punct .semicolon, .newline] rest
          let (statements, rest) ← initStatements fuel [] rest
          let rest ← expect [.punct .rbrace, .newline] rest
          .ok ({ importedDeclarations := imported, runtimeInitialization := runtime,
                 initialized := String.ofList flag, functionName := String.ofList function,
                 statements }, rest)
      | rest => expected "`LEAN_EXPORT lean_object* f(uint8_t builtin) {`" rest
  | rest => expected "`static bool flag = false;`" rest

/-- The initialization sections that fill `tokens` to the end, in reverse order after `acc`. -/
def initSections : Nat → List InitializationClight.Section → List Token →
    Except Failure (List InitializationClight.Section)
  | 0, _, rest => outOfFuel rest
  | _ + 1, acc, [] => .ok acc.reverse
  | fuel + 1, acc, tokens => do
      let (next, rest) ← initSection fuel tokens
      initSections fuel (next :: acc) rest

/-- Whether `tokens` start an initialization section: an imported initializer declaration, a
runtime initializer declaration `void f();` or the guard `static bool`. -/
def initStart : List Token → Bool
  | tokens@(.keyword .leanObject :: _) => (importedDeclaration? tokens).isSome
  | .keyword .void :: .space :: .ident _ :: .punct .lparen :: .punct .rparen :: .punct .semicolon ::
      _ => true
  | .keyword .static :: .space :: .keyword .bool :: _ => true
  | _ => false

/-- The function section and the initialization functions of the tokens `tokens` between the
header and the footer: items up to the first that `initStart`s, in reverse order after `acc`, and
the initialization sections from there to the end. -/
def fileItems : Nat → List ExternalItem → List Token →
    Except Failure (List ExternalItem × List InitializationClight.Section)
  | 0, _, rest => outOfFuel rest
  | fuel + 1, acc, tokens =>
      if initStart tokens then do
        let sections ← initSections fuel [] tokens
        .ok (acc.reverse, sections)
      else
        match tokens with
        | [] => .ok (acc.reverse, [])
        | tokens => do
            let (next, rest) ← item fuel tokens
            fileItems fuel (next :: acc) rest

/-- The text `chars` without its suffix `suffix`, if `chars` ends with it. -/
def dropSuffix (suffix chars : List Char) : Option (List Char) :=
  let kept := chars.length - suffix.length
  if chars.drop kept == suffix then some (chars.take kept) else none

end Read

/-- The emitted C file in `text`, or why `text` is not one: the header, the items of the function
section up to the first initialization section, the initialization sections, and the footer. The
line numbers of the messages count from the first line after the header. -/
def Read.file (text : String) : Except String File := do
  let chars := text.toList
  let some afterTitle := afterPrefix "// Lean compiler output\n// Module: ".toList chars
    | .error "expected the header line `// Lean compiler output`"
  let (module, rest) := takeWhile (· != '\n') afterTitle
  let some afterModule := afterPrefix "\n// Imports:".toList rest
    | .error "expected the header line `// Imports:`"
  let (imports, rest) := takeWhile (· != '\n') afterModule
  let some body := afterPrefix ('\n' :: preamble.toList) rest
    | .error "expected the preamble of the file header"
  let some body := dropSuffix Envelope.fileFooterText.toList body
    | .error "expected the footer at the end of the file"
  let tokens ← lex body
  match fileItems (fuelFor tokens) [] tokens with
  | .ok (items, sections) =>
      .ok { module := String.ofList module, imports := String.ofList imports,
            functions := ⟨items⟩, initialization := ⟨sections⟩ }
  | .error failure => .error (failure.describe tokens)

/-- The emitted C file printed as `text`, or why `text` is not one: `Read.file`, kept only if the
file prints back as `text` (`render_of_readFile`). -/
def readFile (text : String) : Except String File :=
  Read.checked File.render text (Read.file text)

/-- An emitted C file that `readFile` reads from `text` prints as `text`. -/
theorem render_of_readFile {text : String} {file : File} (h : readFile text = .ok file) :
    file.render = text :=
  Read.print_of_checked h

end CertiLean.FrontEnd
