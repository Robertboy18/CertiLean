/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import Lean

public import Lean

/-- The C name of the temporary of the compiler: of the conditional of `abs`, of the `&&` of `div`
and `mod` at `int64_t` and `ptrdiff_t`, and (as `UIntHeaderClight.temporaryName`) of the
conditional of the unsigned `div` and `mod` and of the calls of the unsigned `toNat`. -/
@[expose] public def CertiLean.Tactic.Header.Generate.compilerTemporary : String := "lean_header_temporary"

@[expose] public meta section

/-!
# The unsigned header rows, generated from the widths and the operations

The `lean.h` functions of `UInt8`, `UInt16`, `UInt32`, `UInt64` and `USize` are one table: the
widths (`widths`) times the operations (`operations`), each operation with its `lean.h` symbol,
the scalar kinds of its arguments and result, and its Lean function. The commands of this module
declare, from the table:

* `unsigned_source_rows`: the source rows `Source.Rows.uint8Add` ... `Source.Rows.usizeToUInt64`
  (`Source.Row`: the extern name, the symbol, the scalar kinds and the kernel function `eval`);
* `unsigned_rows% [r, …]`: the list of these rows followed by `r, …`, the head of
  `Source.rowTable`;
* `unsigned_header_theorems UInt8` (and `UInt16`, `UInt32`, `UInt64`, `USize`): the header
  theorems `computes_add` ... of the width in the current namespace, each with its attribute
  `@[header_row UInt8.add "lean_uint8_add"]`, the instance at the width of the theorem of
  `Simulation.Rows.Unsigned` stated once over the width (`UIntType.computes_add` ...).

The rows of `size_t` are a family of rows for 64-bit targets only. A `size_t` word is a `UInt64`
(`Source.ScalarKind.Word`), its `USize` is `UInt64.toUSize`, and the kernel function of a row of
`USize` and of `UInt64.toUSize` is `none` unless `System.Platform.numBits = 64`
(`Operation.platform`): the kernel does not decide `System.Platform.numBits`. The theorems of
`USize.add`, `sub`, `mul`, `complement`, `neg`, `log2` and `UInt64.toUSize` take the premise
`System.Platform.numBits = 64`, which `header_row` accepts as the premise of a row of 64-bit
targets (`Tactic.Header.checkNotVacuous`). At `USize` the `mul` has the body `return a1*a2;`
(`UIntHeaderClight.sizeMul`, `UIntType.computes_sizeMul`) and the shifts the shift amount
`b % (sizeof(size_t) * 8)` (`UIntHeaderClight.sizeShiftLeft` and `sizeShiftRight`,
`UIntType.computes_sizeShiftLeft` and `computes_sizeShiftRight`), with the same premise
`System.Platform.numBits = 64`. The module imports only `Lean`: the
generated declarations name their constants by their full names, which the modules that run the
commands import.
-/

namespace CertiLean.Tactic.Header.Generate

open Lean Elab Command

/-- An unsigned word of `lean.h`, a `uintN_t` or `size_t`: `kind` is the name of its constructor in
`Source.ScalarKind`, `EmitC.OfNatClight.Kind` (`UIntType`) and `UIntHeaderClight.Width`,
`type` the Lean type, `symbol` the word in the `lean.h` names, and `bits` its width. -/
structure Word where
  kind : String
  type : String
  symbol : String
  bits : Nat
  deriving BEq

namespace Word

/-- `uint8_t`, the words of `UInt8`. -/
def uint8 : Word := ⟨"uint8", "UInt8", "uint8", 8⟩

/-- `uint16_t`, the words of `UInt16`. -/
def uint16 : Word := ⟨"uint16", "UInt16", "uint16", 16⟩

/-- `uint32_t`, the words of `UInt32`. -/
def uint32 : Word := ⟨"uint32", "UInt32", "uint32", 32⟩

/-- `uint64_t`, the words of `UInt64`. -/
def uint64 : Word := ⟨"uint64", "UInt64", "uint64", 64⟩

/-- `size_t`, the words of `USize`, a `UInt64` on LP64. -/
def usize : Word := ⟨"usize", "USize", "usize", 64⟩

/-- The constant `type.field`, such as `UInt8.add`, resolved to that declaration. -/
def const (w : Word) (field : String) : Ident :=
  mkCIdent (.str (.mkSimple w.type) field)

/-- The constructor (or the definition) named after the word in the namespace `space`. -/
def constructor (w : Word) (space : Name) : Ident :=
  mkCIdent (.str space w.kind)

/-- The value of the word `x` of type `w.type` passed to or returned by a Clight body:
`Concrete.Value.int` of its 32-bit zero extension up to 32 bits, `Concrete.Value.long` of its
`UInt64` at 64 bits. -/
def value (w : Word) (x : Term) : MacroM Term := do
  let int := mkCIdent `CertiLean.CompCert.V318.Concrete.Value.int
  let long := mkCIdent `CertiLean.CompCert.V318.Concrete.Value.long
  match w.kind with
  | "uint32" => `($int $x)
  | "uint64" => `($long $x)
  | "usize" => `($long ($(usize.const "toUInt64") $x))
  | _ => `($int ($(w.const "toUInt32") $x))

end Word

/-- The widths of the table. -/
def widths : List Word := [.uint8, .uint16, .uint32, .uint64, .usize]

/-- The width of the Clight bodies of the word: `UIntHeaderClight.Width.uint64` for `size_t`,
whose bodies are those of `uint64_t` on the LP64 targets. -/
def Word.bodyWord (w : Word) : Word :=
  if w == .usize then .uint64 else w

/-- The premise of the theorem of `Simulation.Rows.Unsigned` at a width of the table. -/
inductive Premise where
  /-- no premise -/
  | none
  /-- `UIntType.Platform` or `UIntType.ConversionPlatform`, `True` at the widths of the table -/
  | trivial
  /-- `t ≠ .usize`, decided -/
  | decide
  /-- `System.Platform.numBits = 64`, a premise of the generated theorem -/
  | numBits

/-- The arguments and result of an operation. -/
inductive Shape where
  /-- two words of the width, the result a word of the width -/
  | binary
  /-- two words and a temporary identifier, the result a word of the width (`div`, `mod`) -/
  | divisor
  /-- one word, the result a word of the width -/
  | unary
  /-- one word and the identifier of a local variable, the result a word of the width: the loop
  of `log2` (`UIntHeaderClight.log2`, `uintN_t res = 0; while (a >= 2) { res++; a /= 2; }`) -/
  | loop
  /-- the Boolean of the relation `relation` (`=`, `<` or `≤`) of two words, as a `uint8_t` -/
  | comparison (relation : String)
  /-- the conversion of one word to the word `target` -/
  | conversion (target : Word)

/-- An operation of the table: the field `name` of the Lean function (`UInt8.add` at `add`) and
the suffix of its theorem `computes_name`, the suffix `symbol` of its `lean.h` function
(`lean_uint8_add`), its shape, the premise of the theorem of `Simulation.Rows.Unsigned`, the end
`note` of the docstring of the theorem at the bits of the width, and, for `USize.mul` and the
shifts of `USize`, the body `body` of `UIntHeaderClight` and the theorem `generic` of
`Tactic.Header` at `size_t` in place of those of the operation at a width. -/
structure Operation where
  name : String
  symbol : String
  shape : Shape
  premise : Premise
  note : Nat → String := fun _ => ""
  body : Option Name := none
  generic : Option Name := none

/-- A binary operation. -/
def binary (name symbol : String) (premise : Premise) (note : Nat → String := fun _ => "") :
    Operation :=
  { name, symbol, shape := .binary, premise, note }

/-- The operations of the width `w`, in the order of `Source.rowTable`: the arithmetic, the bits,
`log2` (a loop over a local variable), the comparisons, and the conversions to the other words.
At `size_t`, `add`, `sub`, `mul`, the shifts, `complement`, `neg` and `log2` assume
`System.Platform.numBits = 64`, and `mul` and the shifts have the bodies of `size_t`
(`return a1*a2;`, `b % (sizeof(size_t) * 8)`). -/
def operations (w : Word) : List Operation :=
  let size := w == .usize
  let wrapping : Premise := if size then .numBits else .trivial
  let onSize64 (bits : Nat) := if size then s!", when `System.Platform.numBits = {bits}`" else ""
  [binary "add" "add" wrapping onSize64, binary "sub" "sub" wrapping onSize64,
    if size then
      { name := "mul", symbol := "mul", shape := .binary, premise := .numBits,
        note := fun bits => s!", when `System.Platform.numBits = {bits}` (the body \
          `return a1*a2;` of `size_t`)"
        body := some `CertiLean.EmitC.UIntHeaderClight.sizeMul
        generic := some `CertiLean.Tactic.Header.UIntType.computes_sizeMul }
    else binary "mul" "mul" .decide,
    { name := "div", symbol := "div", shape := .divisor, premise := .none,
      note := fun _ => ", which is `0` when `b = 0`" },
    { name := "mod", symbol := "mod", shape := .divisor, premise := .none,
      note := fun _ => ", which is `a` when `b = 0`" },
    binary "land" "land" .none, binary "lor" "lor" .none, binary "xor" "xor" .none] ++
  (if size then
    [{ name := "shiftLeft", symbol := "shift_left", shape := .binary, premise := .numBits,
       note := fun bits => s!", the shift of `a` by `b` modulo `sizeof(size_t) * 8`, when \
         `System.Platform.numBits = {bits}`"
       body := some `CertiLean.EmitC.UIntHeaderClight.sizeShiftLeft
       generic := some `CertiLean.Tactic.Header.UIntType.computes_sizeShiftLeft },
     { name := "shiftRight", symbol := "shift_right", shape := .binary, premise := .numBits,
       note := fun bits => s!", the logical shift of `a` by `b` modulo `sizeof(size_t) * 8`, \
         when `System.Platform.numBits = {bits}`"
       body := some `CertiLean.EmitC.UIntHeaderClight.sizeShiftRight
       generic := some `CertiLean.Tactic.Header.UIntType.computes_sizeShiftRight }]
  else
    [binary "shiftLeft" "shift_left" .decide fun bits =>
      s!", the shift of `a` by `b` modulo {bits}",
    binary "shiftRight" "shift_right" .decide fun bits =>
      s!", the logical shift of `a` by `b` modulo {bits}"]) ++
  [{ name := "complement", symbol := "complement", shape := .unary, premise := wrapping,
      note := onSize64 },
    { name := "neg", symbol := "neg", shape := .unary, premise := wrapping, note := onSize64 },
    { name := "log2", symbol := "log2", shape := .loop, premise := wrapping,
      note := fun bits =>
        s!", the base-2 logarithm of `a` rounded down (`0` at `0`){onSize64 bits}" },
    { name := "decEq", symbol := "dec_eq", shape := .comparison "=", premise := .none },
    { name := "decLt", symbol := "dec_lt", shape := .comparison "<", premise := .none },
    { name := "decLe", symbol := "dec_le", shape := .comparison "≤", premise := .none }] ++
  ([Word.uint8, .uint16, .uint32, .uint64, .usize].filter (· != w)).map fun target =>
    { name := "to" ++ target.type, symbol := "to_" ++ target.symbol, shape := .conversion target
      premise := if w == .uint64 && target == .usize then .numBits else .trivial
      note := fun _ =>
        if target != .usize then ""
        else if w == .uint64 then
          ", as its `UInt64`, on targets with 64-bit `size_t` \
            (`System.Platform.numBits = 64`; the body is the LP64 one)"
        else ", as its `UInt64`: `size_t` is `unsigned long` in the concrete model" }

/-- The extern name `w.type ++ "." ++ op.name` of the operation. -/
def Operation.function (op : Operation) (w : Word) : Name :=
  .str (.mkSimple w.type) op.name

/-- The `lean.h` function of the operation. -/
def Operation.cSymbol (op : Operation) (w : Word) : String :=
  s!"lean_{w.symbol}_{op.symbol}"

/-- Whether the kernel function of the source row of the operation at the width `w` is `none`
unless `System.Platform.numBits = 64`: at `size_t`, whose `USize` of a word is `UInt64.toUSize`,
and for `UInt64.toUSize`. -/
def Operation.platform (op : Operation) (w : Word) : Bool :=
  w == .usize || match op.premise with | .numBits => true | _ => false

/-- The name of the source row of the operation, such as `uint8Add`. -/
def Operation.rowName (op : Operation) (w : Word) : Name :=
  .mkSimple (w.kind ++ op.name.capitalize)

/-- The word of the result of the operation. -/
def Operation.result (op : Operation) (w : Word) : Word :=
  match op.shape with
  | .comparison _ => .uint8
  | .conversion target => target
  | _ => w

/-- A doc comment of the text `text`. -/
def docComment (text : String) : TSyntax ``Lean.Parser.Command.docComment :=
  mkMarkdownDocCommentFrom .missing text

/-- The relation `relation` of `a` and `b`. -/
def relationTerm (relation : String) (a b : Term) : MacroM Term :=
  match relation with
  | "=" => `($a = $b)
  | "<" => `($a < $b)
  | _ => `($a ≤ $b)

/-- The source row of the operation `op` at the width `w`: its name, symbol, scalar kinds and
kernel function on the words of the arguments. -/
def sourceRow (w : Word) (op : Operation) : MacroM Command := do
  let kind (v : Word) := v.constructor `CertiLean.Source.ScalarKind
  let ws := mkIdent `ws
  -- the `USize` of a `size_t` word, `UInt64.toUSize`, and the word of a `USize`, its `UInt64`
  let ofWord (x : Term) : MacroM Term :=
    if w == .usize then `($(mkCIdent ``UInt64.toUSize) $x) else pure x
  let toWord (v : Word) (x : Term) : MacroM Term :=
    if v == .usize then `($(Word.usize.const "toUInt64") $x) else pure x
  let first ← ofWord (← `(($ws).1))
  let second ← ofWord (← `(($ws).2.1))
  let type := mkCIdent (.mkSimple (if w == .usize then "UInt64" else w.type))
  let unit := mkCIdent `Unit
  let (arguments, words, word) ← match op.shape with
    | .binary | .divisor =>
      pure (#[kind w, kind w], ← `($type × $type × $unit),
        ← toWord w (← `($(op.function w |> mkCIdent) $first $second)))
    | .unary | .loop =>
      pure (#[kind w], ← `($type × $unit),
        ← toWord w (← `($(op.function w |> mkCIdent) $first)))
    | .comparison relation =>
      pure (#[kind w, kind w], ← `($type × $type × $unit),
        ← `($(mkCIdent ``Bool.toUInt8) (decide $(← relationTerm relation first second))))
    | .conversion target =>
      pure (#[kind w], ← `($type × $unit),
        ← toWord target (← `($(op.function w |> mkCIdent) $first)))
  let result ← if op.platform w then
      `(if $(mkCIdent ``System.Platform.numBits) = 64 then some $word else none)
    else `(some $word)
  let doc := docComment s!"The row of `{op.function w}`, the `lean.h` function `{op.cSymbol w}`\
    {if op.platform w then ", on 64-bit targets (`System.Platform.numBits = 64`)" else ""}."
  `(command| $doc:docComment def $(mkIdent (op.rowName w)) : $(mkCIdent `CertiLean.Source.Row) :=
      { name := $(quote (op.function w)), symbol := $(quote (op.cSymbol w)),
        arguments := [$arguments,*], result := $(kind (op.result w)),
        eval := fun ($ws : $words) => $result })

/-- The theorem `computes_name` of the operation `op` at the width `w`, with its attribute
`@[header_row]`: the Clight body of `op.cSymbol w` computes `op.function w`, by the theorem of
`Simulation.Rows.Unsigned` at the width. -/
def headerTheorem (w : Word) (op : Operation) : MacroM Command := do
  let program := mkIdent `program
  let runtime := mkIdent `runtime
  let first := mkIdent `first
  let second := mkIdent `second
  let result := mkIdent `result
  let temporary := mkIdent `temporary
  let distinct := mkIdent `distinct
  let numBits := mkIdent `numBits
  let a := mkIdent `a
  let b := mkIdent `b
  let ident := mkCIdent `CertiLean.CompCert.V318.Clight.Ident
  let type := mkCIdent (.mkSimple w.type)
  let width (v : Word) := v.bodyWord.constructor `CertiLean.EmitC.UIntHeaderClight.Width
  let uintType := w.constructor `CertiLean.EmitC.OfNatClight.Kind
  -- the body at the width, or the body `op.body` of `size_t` (which takes no width)
  let body (rest : Array Term) : MacroM Term := match op.body with
    | some name => `($(mkCIdent name) $rest*)
    | none =>
      let name := mkCIdent (.str `CertiLean.EmitC.UIntHeaderClight
        (match op.shape with | .conversion _ => "conversion" | _ => op.name))
      `($name $(width w) $rest*)
  -- the theorem of `Simulation.Rows.Unsigned` at the width, or `op.generic` at `size_t`
  let generic (rest : Array Term) : MacroM Term := match op.generic with
    | some name => `($(mkCIdent name) $rest*)
    | none =>
      let name := mkCIdent (.str `CertiLean.Tactic.Header.UIntType ("computes_" ++ op.name))
      `($name $uintType $rest*)
  let premise : Array Term ← match op.premise with
    | .none => pure #[]
    | .trivial => pure #[← `(trivial)]
    | .decide => pure #[← `(by decide)]
    | .numBits => pure #[numBits]
  let mut binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) :=
    #[← `(bracketedBinder| {$program : $(mkCIdent `CertiLean.CompCert.V318.Concrete.CheckedProgram)}),
      ← `(bracketedBinder|
        {$runtime : $(mkCIdent `CertiLean.CompCert.V318.Concrete.Runtime.Interface)})]
  let wordArgument (x : Term) := w.value x
  let (statement, proof, text) ← match op.shape with
    | .binary | .divisor | .comparison _ =>
      binders := binders.push (← `(bracketedBinder| {$first $second : $ident}))
      if let .numBits := op.premise then
        binders := binders.push
          (← `(bracketedBinder| ($numBits : $(mkCIdent ``System.Platform.numBits) = 64)))
      binders := binders.push (← `(bracketedBinder| ($distinct : $first ≠ $second)))
      let divisor := match op.shape with | .divisor => true | _ => false
      if divisor then
        binders := binders.push (← `(bracketedBinder| ($temporary : $ident)))
      binders := binders.push (← `(bracketedBinder| ($a $b : $type)))
      let clight ← if divisor then body #[first, second, temporary] else body #[first, second]
      let arguments := #[← wordArgument a, ← wordArgument b]
      let temporaries : Array Term := if divisor then #[temporary] else #[]
      match op.shape with
      | .comparison relation =>
        let decision ← `(@decide $(← relationTerm relation a b) ($(w.const op.name) $a $b))
        let result ← Word.uint8.value (← `($(mkCIdent ``Bool.toUInt8) $decision))
        pure (← `($(mkCIdent `CertiLean.Runtime.Header.Inline.Computes) $program $runtime
            $clight [$arguments,*] $result),
          ← generic #[distinct, a, b],
          s!"`{op.cSymbol w}` on `a` and `b` returns the Boolean of `{w.type}.{op.name} a b` \
            as a `uint8_t`.")
      | _ =>
        let result ← w.value (← `($(mkCIdent (op.function w)) $a $b))
        pure (← `($(mkCIdent `CertiLean.Runtime.Header.Inline.Computes) $program $runtime
            $clight [$arguments,*] $result),
          ← generic (premise ++ #[distinct] ++ temporaries ++ #[a, b]),
          s!"`{op.cSymbol w}` on `a` and `b` returns `{op.function w} a b`{op.note w.bits}.")
    | .loop =>
      binders := binders.push (← `(bracketedBinder| {$first $result : $ident}))
      if let .numBits := op.premise then
        binders := binders.push
          (← `(bracketedBinder| ($numBits : $(mkCIdent ``System.Platform.numBits) = 64)))
      binders := binders.push (← `(bracketedBinder| ($distinct : $first ≠ $result)))
      binders := binders.push (← `(bracketedBinder| ($a : $type)))
      pure (← `($(mkCIdent `CertiLean.Runtime.Header.Inline.Computes) $program $runtime
          $(← body #[first, result]) [$(← wordArgument a)]
          $(← w.value (← `($(mkCIdent (op.function w)) $a)))),
        ← generic (premise ++ #[distinct, a]),
        s!"`{op.cSymbol w}` on `a` returns `{op.function w} a`{op.note w.bits}.")
    | .unary | .conversion _ =>
      binders := binders.push (← `(bracketedBinder| {$first : $ident}))
      if let .numBits := op.premise then
        binders := binders.push
          (← `(bracketedBinder| ($numBits : $(mkCIdent ``System.Platform.numBits) = 64)))
      binders := binders.push (← `(bracketedBinder| ($a : $type)))
      let (clight, result, proof) ← match op.shape with
        | .conversion target =>
          pure (← body #[width target, first],
            ← target.value (← `($(mkCIdent (op.function w)) $a)),
            ← `($(mkCIdent `CertiLean.Tactic.Header.UIntType.computes_conversion) $uintType
              $(target.constructor `CertiLean.EmitC.OfNatClight.Kind) $premise* $a))
        | _ =>
          pure (← body #[first], ← w.value (← `($(mkCIdent (op.function w)) $a)),
            ← generic (premise.push a))
      pure (← `($(mkCIdent `CertiLean.Runtime.Header.Inline.Computes) $program $runtime
          $clight [$(← wordArgument a)] $result),
        proof, s!"`{op.cSymbol w}` on `a` returns `{op.function w} a`{op.note w.bits}.")
  let name := mkIdent (.mkSimple ("computes_" ++ op.name))
  let doc := docComment text
  let attr : TSyntax `attr := ⟨mkNode `CertiLean.Tactic.Header.headerRow
    #[mkAtom "header_row", mkIdent (op.function w), Syntax.mkStrLit (op.cSymbol w)]⟩
  `(command| $doc:docComment @[$attr:attr] theorem $name $binders* : $statement := $proof)

/-- The word of the table named `type` (`UInt8` ... `UInt64`, `USize`). -/
def width? (type : Name) : Option Word :=
  widths.find? (·.type == type.toString)

/-- `unsigned_source_rows` declares the source rows `uint8Add` ... `usizeToUInt64` of the
table, width by width and operation by operation, in the current namespace (`Source.Rows`). -/
elab "unsigned_source_rows" : command => do
  for w in widths do
    for op in operations w do
      elabCommand (← liftMacroM (sourceRow w op))

/-- `unsigned_rows% [r, …]` is the list of the source rows of the table, in the order of
`unsigned_source_rows`, followed by `r, …`. -/
syntax "unsigned_rows% " "[" term,* "]" : term

macro_rules
  | `(unsigned_rows% [$rest,*]) => do
    let rows : Array Term := widths.toArray.flatMap fun w =>
      (operations w).toArray.map fun op =>
        mkCIdent (`CertiLean.Source.Rows ++ op.rowName w)
    `([$(rows ++ rest.getElems),*])

/-- `unsigned_header_theorems UInt8` declares the header theorems `computes_add` ... of the width
`UInt8` (or `UInt16`, `UInt32`, `UInt64`, `USize`) in the current namespace, each with its
attribute `@[header_row]`. -/
elab "unsigned_header_theorems " type:ident : command => do
  let some w := width? type.getId
    | throwErrorAt type "{type.getId} is not a width of the table (UInt8, UInt16, UInt32, UInt64, \
        USize)"
  for op in operations w do
    elabCommand (← liftMacroM (headerTheorem w op))

end CertiLean.Tactic.Header.Generate
