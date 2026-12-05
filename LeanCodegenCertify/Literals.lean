/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Recording

/-!
# Literals outside ccomp's C

For the CompCert theorem only. Its intended target is `ccomp wrapper.c`, where the wrapper
includes the C file of the recording of `main` byte for byte (`audit/bridge/frontend/README.md`).
The theorem that `lake exe certify --compcert` reaches is about the Clight program
that `RocqExport.program?` computes from the recording (`LeanCodegenCertify/CompCert.lean`), not
about the program ccomp's front end makes of that C file, which differs from it for every module
that the comparison of `audit/bridge/frontend/c4.sh` checks; this module refuses the C files that
ccomp 3.18 does
not compile at all.

Lean 4.35 emits each simple ground declaration (`emitGroundDecl` of
`Lean/Compiler/LCNF/EmitC.lean`) as one-line static objects

    static const lean_<kind>_object <name> = {.m_header = {...}, ..., .<last member> = <init>};

for `<kind>` `ctor` (constructors and name literals, last member `.m_objs = {<fields>}}`),
`closure` (`.m_objs = {<fixed arguments>} }`, with a space before the last brace), `array`
(`.m_data = {<elements>}}`), `sarray` (byte arrays, `.m_data = {<bytes>}}`) and `string`
(`.m_data = "<text>"}`). The last member is a flexible array. CompCert 3.18's C front end
rejects such a line when the file uses the object ("initializer element is not a compile-time
constant"), and rejects every initializer with an empty brace list `{}` (C's grammar has no
empty initializer list: a syntax error, `cparser/Parser.vy` `c_initializer`) whether the file
uses it or not. The emitter writes `{}` for a constructor, closure, array or byte array with no
fields, fixed arguments, elements or bytes (the zero-capture closure's `.m_objs = {} }`). ccomp
drops the static objects no function uses before it checks their initializers, so an unused
object without `{}` is accepted.

The scan is structural, on C's tokens: `code` removes string and character literals (each
becomes one `0`) and comments, and `emptyBraces` finds a `{` followed by `}` with only white
space between them, so a `{}` inside a string's text is not one and every spacing of the
braces, and of the braces and the `;` after them, is. `rejected c` lists the lines of the C
text `c` that the description above says ccomp rejects: each literal object that is used or
whose initializer has an empty brace list. An object is used when a line that is not a
one-line static definition names it (outside literals and comments), or a used one-line static
definition does (`reachable`, a search that schedules each name once). `refuse? module
recording` takes the C file of `recording` (`cFile?`, the file that
`audit/bridge/frontend/EmitFiles.lean` writes for the recorded examples) and, when `rejected`
lists a line, prints the reason `literal outside ccomp's C` with the number of lines of each kind
and the first line, and returns the exit code 1. `LeanCodegenCertify.CompCert.run` calls it after
`bridgeRecorded` has checked that this file is what Lean's emitter computes for the recording;
Lean-side certification does not read this module.

`audit/bridge/frontend/c7.sh` checks the description against ccomp 3.18: on each file, the lines
ccomp rejects are exactly the lines `rejected` lists; its
fixture `c7/Spellings.c` has a line of each kind and spacing, among them an unused zero-capture
closure. `tests/LeanCodegenTest/CompCert/Literals.lean` tests `rejected` and `reachable` on the
emitter's spellings, on repeated references and on branching.
-/

open LeanCodegen.EndToEnd

namespace LeanCodegenCertify.Literals

/-- Where `code` is in a C text: in code, in a string or character literal opened by `quote`,
right after a backslash in such a literal, or in a block comment (`star`: right after a `*`). -/
inductive Scan where
  | text
  | literal (quote : Char)
  | escape (quote : Char)
  | comment (star : Bool)

/-- The characters of `cs` read from the state `scan`, with each string or character literal
replaced by the one character `0` and each comment by one space (a line comment ends the
text). -/
def strip : Scan → List Char → List Char
  | _, [] => []
  | .text, '"' :: rest => '0' :: strip (.literal '"') rest
  | .text, '\'' :: rest => '0' :: strip (.literal '\'') rest
  | .text, '/' :: '*' :: rest => ' ' :: strip (.comment false) rest
  | .text, '/' :: '/' :: _ => []
  | .text, c :: rest => c :: strip .text rest
  | .literal quote, c :: rest =>
      if c == '\\' then strip (.escape quote) rest
      else if c == quote then strip .text rest
      else strip (.literal quote) rest
  | .escape quote, _ :: rest => strip (.literal quote) rest
  | .comment star, c :: rest =>
      if star && c == '/' then strip .text rest else strip (.comment (c == '*')) rest

/-- The C code of `s`: `s` without its literals and comments (`strip`). -/
def code (s : String) : String :=
  String.ofList (strip .text s.toList)

/-- Whether `cs` has a `{` followed by a `}` with only white space between them. -/
def emptyBraces : List Char → Bool
  | [] => false
  | c :: rest =>
      (c == '{' && (rest.dropWhile Char.isWhitespace).head? == some '}') || emptyBraces rest

/-- The identifiers of `s` in order: the maximal runs of ASCII letters, digits and `_` that do
not start with a digit. -/
def identifiers (s : String) : Array String := Id.run do
  let mut out := #[]
  let mut run : List Char := []
  for c in s.toList ++ [' '] do
    if c.isAlphanum || c == '_' then
      run := c :: run
    else
      if let some first := run.getLast? then
        if !first.isDigit then out := out.push (String.ofList run.reverse)
      run := []
  return out

/-- `s` without the white space at its end. -/
def dropTrailingSpace (s : String) : String :=
  String.ofList (s.toList.reverse.dropWhile Char.isWhitespace).reverse

/--
`some (name, value)` when `line` is a one-line static definition `static ... name = value;`:
it starts with `static `, ends with `;` (white space after it allowed), has no `(` and no `=`
before its first ` = `, and the text before that ` = ` ends with the identifier `name`; `value`
is the text between that ` = ` and the last `;`, without white space at its end.
-/
def staticDefinition? (line : String) : Option (String × String) :=
  let line := dropTrailingSpace line
  if !line.startsWith "static " || !line.endsWith ";" then none else
  match line.splitOn " = " with
  | before :: rest@(_ :: _) =>
      if before.contains '(' || before.contains '=' then none else
      match (identifiers before).back? with
      | some name =>
          if before.endsWith name then
            some (name, dropTrailingSpace (String.ofList (" = ".intercalate rest).toList.dropLast))
          else none
      | none => none
  | _ => none

/-- A literal object line of a C file that ccomp rejects. -/
structure Rejected where
  /-- Its line number, from 1. -/
  line : Nat
  /-- Its type, `lean_<kind>_object`. -/
  kind : String
  /-- The name it defines. -/
  name : String
  /-- Whether its initializer has an empty brace list (`emptyBraces` of its `code`). -/
  empty : Bool

/-- `some (kind, name, value)` when `line` is a literal object `static const lean_<kind>_object
name = {...};` with the initializer `value`. -/
def literal? (line : String) : Option (String × String × String) := do
  let (name, value) ← staticDefinition? line
  guard (line.startsWith "static const lean_" && value.startsWith "{" && value.endsWith "}")
  let kind ← (identifiers line)[2]?
  guard (kind.endsWith "_object")
  return (kind, name, value)

/-- The names of the one-line static definitions of `lines` that a line of another kind names,
closed under the names in their values (literals and comments do not name anything). -/
def reachable (lines : Array String) : Std.HashSet String := Id.run do
  let mut values : Std.HashMap String String := {}
  for line in lines do
    if let some (name, value) := staticDefinition? line then values := values.insert name value
  let mut seen : Std.HashSet String := {}
  let mut todo : Array String := #[]
  for line in lines do
    if (staticDefinition? line).isNone then
      for name in identifiers (code line) do
        if values.contains name && !seen.contains name then
          seen := seen.insert name
          todo := todo.push name
  -- A name is scheduled only while it is not in `seen` and enters `seen` when it is, and
  -- `seen` holds only keys of `values`: `todo` receives at most `values.size` names in all, and
  -- each iteration takes one, so it is empty after `values.size` iterations.
  for _ in [0:values.size] do
    match todo.back? with
    | none => break
    | some name =>
        todo := todo.pop
        for next in identifiers (code (values.getD name "")) do
          if values.contains next && !seen.contains next then
            seen := seen.insert next
            todo := todo.push next
  return seen

/-- The literal object lines of the C text `c` that ccomp rejects by the description of the
module docstring: each one that is used or whose initializer has an empty brace list. -/
def rejected (c : String) : Array Rejected := Id.run do
  let lines := (c.splitOn "\n").toArray
  let used := reachable lines
  let mut out := #[]
  let mut number := 0
  for line in lines do
    number := number + 1
    if let some (kind, name, value) := literal? line then
      let empty := emptyBraces (code value).toList
      if empty || used.contains name then
        out := out.push { line := number, kind, name, empty }
  return out

/-- The C file of `recording`: the output of the transparent emitter (`Recording.output`), which
`check_bridge` compares with what Lean's emitter computes; `none` when the emitter fails. -/
def cFile? (recording : Recording) : Option String :=
  recording.output.toOption

/--
`some 1` after printing the reason `literal outside ccomp's C` when `rejected` lists a line of
`cFile? recording`, and `none` otherwise (also when `cFile?` fails; the later steps of `--compcert`
then fail with their own reason).
-/
def refuse? (module : Lean.Name) (recording : Recording) : IO (Option UInt32) := do
  let some c := cFile? recording | return none
  let lines := rejected c
  let some first := lines[0]? | return none
  let kinds := lines.foldl (init := (#[] : Array (String × Nat))) fun acc r =>
    let kind := if r.empty then s!"{r.kind} ending in \{}" else r.kind
    match acc.findIdx? (·.1 == kind) with
    | some k => acc.modify k fun (n, count) => (n, count + 1)
    | none => acc.push (kind, 1)
  IO.eprintln s!"certify --compcert: {module}: literal outside ccomp's C: {lines.size} literal \
    object{if lines.size == 1 then "" else "s"} of the C file that ccomp 3.18 rejects \
    ({", ".intercalate (kinds.toList.map fun (k, n) => s!"{n} {k}")}); the first is line \
    {first.line}, {first.name}"
  return some 1

end LeanCodegenCertify.Literals
