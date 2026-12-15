/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.FrontEnd.Witness

/-!
# The `lean.h` bodies of the helpers, read from the text of `lean.h`

The bodies of the `lean.h` functions that Lean's emitter calls and does not print, read from the
text of `lean.h` by the reader and elaborated by the elaboration of the emitted C
(`FrontEnd.Elab`), and checked per program against the Clight program of the pipeline:
* `text` is a checked-in excerpt of `include/lean/lean.h` of the Lean 4.35 toolchain, verbatim:
  the typedefs of the object pointer types, the two macros that the functions use, and 28 function
  definitions (`FrontEnd.HeaderTest` checks each block against the toolchain's file at elaboration
  time). `platform` is the one line of the C library that the text needs, the LP64 `SIZE_MAX`;
* `source` lexes the text with the lexer of the reader (`Read.lex`), drops the layout, and replaces
  the object-like and function-like macros of its `#define` lines (`expand`, C11 6.10.3: each
  argument macro-replaced before it is substituted, the result scanned again with the rest of the
  text, and a macro's name not replaced again within its own replacement, by hide sets); any other
  directive is rejected, and the text has no `#` or `##` operator. There is no other
  preprocessing;
* `parse` reads the tokens into typedefs and function definitions (`static inline` heads, the
  typedef names declared before, `unsigned` alone as `unsigned int`, `return`, `if`/`else`,
  blocks, declarations with initializers, assignments, calls, casts, unary and binary operators by
  C precedence) and keeps the reading only when the tokens of the items (`Item.tokens`) are the
  tokens read: `tokens_of_parse`, for every list of tokens. Member access (`->`) is not read: the
  C surface of the emitter (`CertiLean.EmitC.Surface.Expr`) has no form of it, and no function
  of the text uses it;
* `definitions` replaces each typedef name by its type (C11 6.7.8) and reads
  `__builtin_expect(e, c)` in a controlling expression as `e` (`condition`): GCC's
  `__builtin_expect` returns the value of `e`, and a controlling expression is only compared with
  zero. Every other call stays a call, and the elaboration has no identifier for the builtins (the
  overflow builtins among them), so a function that calls one does not elaborate;
* `chars` is `(platform ++ text).toList`, an ordinary definition; `functions` is the reading of
  `chars` (`def_eval`), and the kernel checks `functions_eq`, the equation of `functions` to the
  reading of `chars`, at the list literals of `platform.toList_eq` and `text.toList_eq`
  (`#toList_eq`, checked by the kernel);
* `agrees t u q` is the check (a `Bool`, evaluated by the kernel per program): at every internal
  function of the Clight program `q` that the unit `u` does not define and the text defines, the
  elaboration of the text's definition (`Elab.function`) is the embedding of `q`'s function
  (`Elab.embedFunction`). `program` and `read` are `Elab.program` and `FrontEnd.read` with those
  bodies elaborated from the text, and when the check passes they give the same program
  (`program_eq`, `read_eq`, for every table, unit, text and Clight program).

The kernel compares identifiers in `agrees` by their natural numbers (`decEqByNat`).
-/

namespace CertiLean.FrontEnd.Header

open CertiLean.EmitC.Surface
open CertiLean.FrontEnd.Read (Token Punct Keyword lex takeWhile natural unknown afterPrefix
  binaryOperation precedence)
open CompCert4Lean CompCert4Lean.Cfrontend
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (positive posToNat posToNat_injective)

/-! ## Tokens without layout and the macros of the text -/

/-- The tokens without their layout: the spaces and line breaks dropped. -/
def layoutFree (tokens : List Token) : List Token :=
  tokens.filter fun
    | .space | .newline => false
    | _ => true

/-- A macro of a `#define` line: its name, its parameters (`none` for an object-like macro) and its
replacement tokens without layout. -/
structure Macro where
  name : List Char
  parameters : Option (List (List Char))
  body : List Token

/-- The parameters of a function-like macro after its `(`, and the tokens after the `)`. -/
def macroParameters : List Token → Option (List (List Char) × List Token)
  | .punct .rparen :: body => some ([], body)
  | .ident x :: .punct .rparen :: body => some ([x], body)
  | .ident x :: .punct .comma :: .space :: rest => do
      let (xs, body) ← macroParameters rest
      some (x :: xs, body)
  | .ident x :: .punct .comma :: rest => do
      let (xs, body) ← macroParameters rest
      some (x :: xs, body)
  | _ => none

/-- The macro that the directive line `define NAME body` or `define NAME(x, …) body` (the text after
its `#`) defines; `none` for every other line. -/
def define (line : List Char) : Option Macro := do
  let rest ← afterPrefix "define ".toList line
  match lex rest with
  | .ok (.ident name :: .punct .lparen :: tokens) => do
      let (parameters, body) ← macroParameters tokens
      some { name, parameters := some parameters, body := layoutFree body }
  | .ok (.ident name :: .space :: body) =>
    some { name, parameters := none, body := layoutFree body }
  | _ => none

/-- The macros of the directive lines of `tokens`, or an error at a directive that is not a
`define`. -/
def macros : List Token → Except String (List Macro)
  | [] => .ok []
  | .directive line :: rest =>
      match define line with
      | some m => return m :: (← macros rest)
      | none => .error s!"a directive that is not a macro definition: #{String.ofList line}"
  | _ :: rest => macros rest

/-- The names of the macros that a token comes from (its hide set): a name of this list is not
replaced again (C11 6.10.3.4:2). -/
abbrev Hidden := List (List Char)

/-- The arguments of a macro call after its `(`: the tokens up to the `)` that closes it, split at
the commas outside parentheses, the hide set of that `)`, and the tokens after it. -/
def macroArguments (depth : Nat) (current : List (Token × Hidden))
    (done : List (List (Token × Hidden))) :
    List (Token × Hidden) → Option (List (List (Token × Hidden)) × Hidden × List (Token × Hidden))
  | [] => none
  | (.punct .rparen, hs) :: rest =>
      if depth = 0 then some ((current.reverse :: done).reverse, hs, rest)
      else macroArguments (depth - 1) ((.punct .rparen, hs) :: current) done rest
  | (.punct .lparen, hs) :: rest =>
      macroArguments (depth + 1) ((.punct .lparen, hs) :: current) done rest
  | (.punct .comma, hs) :: rest =>
      if depth = 0 then macroArguments 0 [] (current.reverse :: done) rest
      else macroArguments depth ((.punct .comma, hs) :: current) done rest
  | t :: rest => macroArguments depth (t :: current) done rest

/-- The replacement tokens `body` with each parameter of `ps` replaced by its argument of `args`
(with the hide sets of the argument's tokens) and every other token with the empty hide set. -/
def substitute (ps : List (List Char)) (args : List (List (Token × Hidden))) :
    List Token → List (Token × Hidden)
  | [] => []
  | .ident x :: rest =>
      match (ps.zip args).lookup x with
      | some arg => arg ++ substitute ps args rest
      | none => (.ident x, []) :: substitute ps args rest
  | t :: rest => (t, []) :: substitute ps args rest

/-- The arguments of a call of a macro with the parameters `ps`: the empty argument list of `()`
when `ps` is empty (C11 6.10.3:4); `none` when their number is not the number of `ps`. -/
def callArguments (ps : List (List Char)) (args : List (List (Token × Hidden))) :
    Option (List (List (Token × Hidden))) :=
  match ps, args with
  | [], [[]] => some []
  | _, _ => if args.length = ps.length then some args else none

/-- **Macro replacement** (C11 6.10.3), in at most `fuel` steps; `none` when the fuel runs out or a
call has another number of arguments than its macro has parameters. Each token carries its hide
set (`Hidden`), as in Prosser's algorithm for the C standard's rules:
* a name in its own hide set is not replaced (6.10.3.4:2);
* an object-like macro is replaced by its replacement tokens, each with the hide set of the name
  and the name;
* a call of a function-like macro is replaced by its replacement tokens with each parameter
  replaced by its argument after the argument is macro-replaced on its own, as if it formed the
  rest of the text (6.10.3.1:1), each token with the hide sets common to the name and the `)` of
  the call and the name;
* the result is scanned again together with the tokens after it (6.10.3.4:1).
The text has no `#` or `##` operator: a `#` in a line is the token `Punct.other`, which the reader
does not read. -/
def expand (ms : List Macro) : Nat → List (Token × Hidden) → Option (List (Token × Hidden))
  | 0, _ => none
  | _ + 1, [] => some []
  | fuel + 1, (.ident x, hs) :: rest =>
      if hs.contains x then return (.ident x, hs) :: (← expand ms fuel rest)
      else match ms.find? (·.name == x) with
      | some { parameters := none, body, .. } =>
          expand ms fuel (body.map (·, x :: hs) ++ rest)
      | some { parameters := some ps, body, .. } =>
          match rest with
          | (.punct .lparen, _) :: rest => do
              let (args, closing, rest) ← macroArguments 0 [] [] rest
              let args ← callArguments ps args
              let args ← args.mapM (expand ms fuel)
              let hidden := x :: hs.filter closing.contains
              expand ms fuel ((substitute ps args body).map (fun (t, h) => (t, hidden ++ h)) ++
                rest)
          | _ => return (.ident x, hs) :: (← expand ms fuel rest)
      | none => return (.ident x, hs) :: (← expand ms fuel rest)
  | fuel + 1, t :: rest => return t :: (← expand ms fuel rest)

/-- **The tokens of a header text.** The tokens of `lex` without the directive lines and the layout,
with the macros of the directive lines replaced (`expand`); an error when a directive is not a
`#define` or a macro call does not expand. -/
def source (chars : List Char) : Except String (List Token) := do
  let tokens ← lex chars
  let ms ← macros tokens
  let body := layoutFree (tokens.filter fun | .directive _ => false | _ => true)
  match expand ms (64 * body.length + 64) (body.map (·, [])) with
  | some expanded => .ok (expanded.map (·.1))
  | none => .error "a macro call that does not expand"

/-! ## The trees of a header text and their tokens -/

/-- A top-level item of a header text: `typedef T name;` or a function definition. -/
inductive Item where
  | typedef (type : CType) (name : String)
  | function (definition : FunctionDefinition)

/-- The tokens of a type as the header reader reads it (`unsigned` for `unsigned int`); `?` for a
type it does not read. -/
def typeTokens : CType → List Token
  | .void => [.keyword .void]
  | .bool => [.keyword .bool]
  | .char .signed => [.keyword .signed, .keyword .char]
  | .char .unsigned => [.keyword .unsigned, .keyword .char]
  | .int .signed => [.keyword .int]
  | .int .unsigned => [.keyword .unsigned]
  | .long .signed => [.keyword .long]
  | .long .unsigned => [.keyword .unsigned, .keyword .long]
  | .longLong .signed => [.keyword .long, .keyword .long]
  | .longLong .unsigned => [.keyword .unsigned, .keyword .long, .keyword .long]
  | .uint8 => [.keyword .uint8]
  | .uint16 => [.keyword .uint16]
  | .uint32 => [.keyword .uint32]
  | .uint64 => [.keyword .uint64]
  | .size => [.keyword .size]
  | .float32 => [.keyword .float]
  | .float64 => [.keyword .double]
  | .leanObject => [.keyword .leanObject]
  | .named name => [.ident name.toList]
  | .pointer element => typeTokens element ++ [.punct .star]
  | _ => [.punct .other]

/-- The suffix of an integer constant in the spelling of `lean.h`: `U` for `unsigned`, `UL` for
`unsignedLongLong` (`unsigned long`, the same 64-bit type at LP64). -/
def suffixText : IntegerSuffix → List Char
  | .none => []
  | .unsigned => ['U']
  | .unsignedLongLong => ['U', 'L']

/-- The punctuator of a binary operator (the inverse of `Read.binaryOperation`). -/
def binaryPunct : BinaryOperation → Punct
  | .add => .plus
  | .subtract => .minus
  | .multiply => .star
  | .divide => .slash
  | .modulo => .percent
  | .shiftLeft => .shl
  | .shiftRight => .shr
  | .bitwiseAnd => .amp
  | .bitwiseOr => .bar
  | .bitwiseXor => .caret
  | .equal => .eqEq
  | .notEqual => .bangEq
  | .less => .lt
  | .lessEqual => .le
  | .greater => .gt
  | .greaterEqual => .ge
  | .logicalAnd => .ampAmp
  | .logicalOr => .barBar

/-- The punctuator of a unary operator. -/
def unaryPunct : UnaryOperation → Punct
  | .logicalNot => .bang
  | .bitwiseNot => .tilde
  | .negate => .minus

mutual

/-- The tokens of an expression as the header reader reads it; `?` for a construct it does not
read. -/
def exprTokens : Expr → List Token
  | .local name _ | .global name _ => [.ident name.toList]
  | .integer value suffix _ => [.number (Nat.toDigits 10 value ++ suffixText suffix)]
  | .call function arguments _ =>
      exprTokens function ++ .punct .lparen :: argumentTokens arguments ++ [.punct .rparen]
  | .cast type value => .punct .lparen :: typeTokens type ++ .punct .rparen :: exprTokens value
  | .addressOf value _ => .punct .amp :: exprTokens value
  | .unary operation value _ => .punct (unaryPunct operation) :: exprTokens value
  | .binary operation left right _ =>
      exprTokens left ++ .punct (binaryPunct operation) :: exprTokens right
  | .parenthesized value => .punct .lparen :: exprTokens value ++ [.punct .rparen]
  | _ => [.punct .other]

/-- The tokens of the arguments of a call, separated by commas. -/
def argumentTokens : List Expr → List Token
  | [] => []
  | [a] => exprTokens a
  | a :: rest => exprTokens a ++ .punct .comma :: argumentTokens rest

end

mutual

/-- The tokens of a statement as the header reader reads it; `?` for a construct it does not
read. -/
def statementTokens : Statement → List Token
  | .expression value => exprTokens value ++ [.punct .semicolon]
  | .assign left right =>
      exprTokens left ++ .punct .assign :: exprTokens right ++ [.punct .semicolon]
  | .declare .automatic type name (some (.expression value)) =>
      typeTokens type ++ .ident name.toList :: .punct .assign :: exprTokens value ++
        [.punct .semicolon]
  | .declare .automatic type name none => typeTokens type ++ [.ident name.toList, .punct .semicolon]
  | .block body => .punct .lbrace :: statementsTokens body ++ [.punct .rbrace]
  | .ifThenElse _ condition thenBranch .skip =>
      .keyword .if_ :: .punct .lparen :: exprTokens condition ++ .punct .rparen ::
        statementTokens thenBranch
  | .ifThenElse _ condition thenBranch elseBranch =>
      .keyword .if_ :: .punct .lparen :: exprTokens condition ++ .punct .rparen ::
        statementTokens thenBranch ++ .keyword .else_ :: statementTokens elseBranch
  | .return none => [.keyword .return_, .punct .semicolon]
  | .return (some value) => .keyword .return_ :: exprTokens value ++ [.punct .semicolon]
  | _ => [.punct .other]

/-- The tokens of a list of statements. -/
def statementsTokens : List Statement → List Token
  | [] => []
  | s :: rest => statementTokens s ++ statementsTokens rest

end

/-- The tokens of a parameter name. -/
def nameTokens : Option String → List Token
  | some name => [.ident name.toList]
  | none => []

/-- The tokens of the parameters of a function, separated by commas. -/
def parameterTokens : List Parameter → List Token
  | [] => []
  | [p] => typeTokens p.type ++ nameTokens p.name
  | p :: rest => typeTokens p.type ++ nameTokens p.name ++ .punct .comma :: parameterTokens rest

/-- The word `inline`. -/
def inlineWord : List Char := ['i', 'n', 'l', 'i', 'n', 'e']

/-- The word `typedef`. -/
def typedefWord : List Char := ['t', 'y', 'p', 'e', 'd', 'e', 'f']

/-- The tokens of a function definition as the header reader reads it: `static inline`, the
result type, the name, the parameter clause (`(void)` for none) and the braced body. -/
def functionTokens (d : FunctionDefinition) : List Token :=
  [.keyword .static, .ident inlineWord] ++ typeTokens d.result ++ .ident d.name.toList ::
    .punct .lparen :: (match d.parameters, d.emptyParameterStyle with
      | [], .void => [.keyword .void]
      | ps, _ => parameterTokens ps) ++
    .punct .rparen :: .punct .lbrace :: statementsTokens d.body ++ [.punct .rbrace]

/-- The tokens of an item. -/
def Item.tokens : Item → List Token
  | .typedef type name =>
    .ident typedefWord :: typeTokens type ++ [.ident name.toList, .punct .semicolon]
  | .function d => functionTokens d

/-! ## The reader -/

/-- Whether a token starts a type: a type keyword, or one of the typedef names `names`. -/
def typeStart (names : List (List Char)) : Token → Bool
  | .keyword .void | .keyword .bool | .keyword .signed | .keyword .unsigned | .keyword .int
  | .keyword .long | .keyword .uint8 | .keyword .uint16 | .keyword .uint32 | .keyword .uint64
  | .keyword .size | .keyword .float | .keyword .double | .keyword .leanObject => true
  | .ident name => names.contains name
  | _ => false

/-- The type without `*` at the start of `tokens`: type keywords (`unsigned` alone is
`unsigned int`), `lean_object` or one of the typedef names `names`. -/
def baseType (names : List (List Char)) : List Token → Option (CType × List Token)
  | .keyword .void :: rest => some (.void, rest)
  | .keyword .bool :: rest => some (.bool, rest)
  | .keyword .signed :: .keyword .char :: rest => some (.char .signed, rest)
  | .keyword .unsigned :: .keyword .char :: rest => some (.char .unsigned, rest)
  | .keyword .unsigned :: .keyword .long :: .keyword .long :: rest =>
      some (.longLong .unsigned, rest)
  | .keyword .unsigned :: .keyword .long :: rest => some (.long .unsigned, rest)
  | .keyword .unsigned :: rest => some (.int .unsigned, rest)
  | .keyword .int :: rest => some (.int .signed, rest)
  | .keyword .long :: .keyword .long :: rest => some (.longLong .signed, rest)
  | .keyword .long :: rest => some (.long .signed, rest)
  | .keyword .uint8 :: rest => some (.uint8, rest)
  | .keyword .uint16 :: rest => some (.uint16, rest)
  | .keyword .uint32 :: rest => some (.uint32, rest)
  | .keyword .uint64 :: rest => some (.uint64, rest)
  | .keyword .size :: rest => some (.size, rest)
  | .keyword .float :: rest => some (.float32, rest)
  | .keyword .double :: rest => some (.float64, rest)
  | .keyword .leanObject :: rest => some (.leanObject, rest)
  | .ident name :: rest => if names.contains name then some (.named (String.ofList name), rest)
      else none
  | _ => none

/-- The pointer types of `type` that the `*` at the start of `tokens` make. -/
def pointers (type : CType) : List Token → CType × List Token
  | .punct .star :: rest => pointers (.pointer type) rest
  | rest => (type, rest)

/-- The type at the start of `tokens`: a `baseType` and its `*`. -/
def ctype (names : List (List Char)) (tokens : List Token) : Option (CType × List Token) := do
  let (base, rest) ← baseType names tokens
  return pointers base rest

/-- The integer constant spelled `text` in `lean.h`: decimal digits without a leading zero and the
suffix `U`, `UL` or none. -/
def integer (text : List Char) : Option Expr :=
  let (digits, suffixText) := takeWhile Char.isDigit text
  let suffix : Option IntegerSuffix :=
    match suffixText with
    | [] => some IntegerSuffix.none
    | ['U'] => some IntegerSuffix.unsigned
    | ['U', 'L'] => some IntegerSuffix.unsignedLongLong
    | _ => none
  match natural digits, suffix with
  | some value, some suffix => some (.integer value suffix unknown)
  | _, _ => none

mutual

/-- The expression at the start of `tokens` whose binary operators all have at least the precedence
`least` (C11 6.5, as `Read.expr`). -/
def expr (names : List (List Char)) : Nat → Nat → List Token → Option (Expr × List Token)
  | 0, _, _ => none
  | fuel + 1, least, tokens => do
      let (left, rest) ← unary names fuel tokens
      binaryTail names fuel least left rest

/-- The binary operations of precedence at least `least` after `left`, left associative. -/
def binaryTail (names : List (List Char)) :
    Nat → Nat → Expr → List Token → Option (Expr × List Token)
  | 0, _, _, _ => none
  | fuel + 1, least, left, .punct p :: rest =>
      match binaryOperation p with
      | some operation =>
          if least ≤ precedence operation then do
            let (right, rest) ← expr names fuel (precedence operation + 1) rest
            binaryTail names fuel least (.binary operation left right unknown) rest
          else some (left, .punct p :: rest)
      | none => some (left, .punct p :: rest)
  | _ + 1, _, left, rest => some (left, rest)

/-- The unary expression at the start of `tokens`: `!`, `~`, `-` or `&` and an operand, a cast and
its operand, a parenthesized expression, a name or an integer constant, with its calls. -/
def unary (names : List (List Char)) : Nat → List Token → Option (Expr × List Token)
  | 0, _ => none
  | fuel + 1, .punct .bang :: rest => do
      let (value, rest) ← unary names fuel rest
      some (.unary .logicalNot value unknown, rest)
  | fuel + 1, .punct .tilde :: rest => do
      let (value, rest) ← unary names fuel rest
      some (.unary .bitwiseNot value unknown, rest)
  | fuel + 1, .punct .minus :: rest => do
      let (value, rest) ← unary names fuel rest
      some (.unary .negate value unknown, rest)
  | fuel + 1, .punct .amp :: rest => do
      let (value, rest) ← unary names fuel rest
      some (.addressOf value unknown, rest)
  | fuel + 1, .punct .lparen :: t :: rest =>
      if typeStart names t then do
        let (type, rest) ← ctype names (t :: rest)
        match rest with
        | .punct .rparen :: rest => do
            let (value, rest) ← unary names fuel rest
            some (.cast type value, rest)
        | _ => none
      else do
        let (inner, rest) ← expr names fuel 0 (t :: rest)
        match rest with
        | .punct .rparen :: rest => calls names fuel (.parenthesized inner) rest
        | _ => none
  | fuel + 1, .ident name :: rest => calls names fuel (.global (String.ofList name) unknown) rest
  | _ + 1, .number text :: rest => do
      let value ← integer text
      some (value, rest)
  | _ + 1, _ => none

/-- The calls after `function` (C11 6.5.2.2). -/
def calls (names : List (List Char)) : Nat → Expr → List Token → Option (Expr × List Token)
  | 0, _, _ => none
  | fuel + 1, function, .punct .lparen :: .punct .rparen :: rest =>
      calls names fuel (.call function [] unknown) rest
  | fuel + 1, function, .punct .lparen :: rest => do
      let (values, rest) ← arguments names fuel [] rest
      calls names fuel (.call function values unknown) rest
  | _ + 1, value, rest => some (value, rest)

/-- The arguments of a call after its `(`, in reverse order after `acc`, and the tokens after its
`)`. -/
def arguments (names : List (List Char)) :
    Nat → List Expr → List Token → Option (List Expr × List Token)
  | 0, _, _ => none
  | fuel + 1, acc, tokens => do
      let (value, rest) ← expr names fuel 0 tokens
      match rest with
      | .punct .comma :: rest => arguments names fuel (value :: acc) rest
      | .punct .rparen :: rest => some ((value :: acc).reverse, rest)
      | _ => none

end

/-- The tokens after a `;` at the start of `tokens`. -/
def semicolon : List Token → Option (List Token)
  | .punct .semicolon :: rest => some rest
  | _ => none

mutual

/-- The statement at the start of `tokens`: `return`, `if` with or without `else`, a braced block,
the declaration `T x = e;` or `T x;` of an automatic variable, `l = r;` or `e;`. -/
def statement (names : List (List Char)) : Nat → List Token → Option (Statement × List Token)
  | 0, _ => none
  | _ + 1, .keyword .return_ :: .punct .semicolon :: rest => some (.return none, rest)
  | fuel + 1, .keyword .return_ :: rest => do
      let (value, rest) ← expr names fuel 0 rest
      let rest ← semicolon rest
      some (.return (some value), rest)
  | fuel + 1, .keyword .if_ :: .punct .lparen :: rest => do
      let (condition, rest) ← expr names fuel 0 rest
      match rest with
      | .punct .rparen :: rest => do
          let (thenBranch, rest) ← statement names fuel rest
          match rest with
          | .keyword .else_ :: rest => do
              let (elseBranch, rest) ← statement names fuel rest
              some (.ifThenElse .code condition thenBranch elseBranch, rest)
          | rest => some (.ifThenElse .code condition thenBranch .skip, rest)
      | _ => none
  | fuel + 1, .punct .lbrace :: rest => do
      let (body, rest) ← statements names fuel [] rest
      some (.block body, rest)
  | fuel + 1, t :: rest =>
      if typeStart names t then do
        let (type, rest) ← ctype names (t :: rest)
        match rest with
        | .ident x :: .punct .assign :: rest => do
            let (value, rest) ← expr names fuel 0 rest
            let rest ← semicolon rest
            some (.declare .automatic type (String.ofList x) (some (.expression value)), rest)
        | .ident x :: .punct .semicolon :: rest =>
            some (.declare .automatic type (String.ofList x) none, rest)
        | _ => none
      else do
        let (value, rest) ← expr names fuel 0 (t :: rest)
        match rest with
        | .punct .semicolon :: rest => some (.expression value, rest)
        | .punct .assign :: rest => do
            let (right, rest) ← expr names fuel 0 rest
            let rest ← semicolon rest
            some (.assign value right, rest)
        | _ => none
  | _ + 1, [] => none

/-- The statements up to the `}` that closes a block, in reverse order after `acc`, and the tokens
after it. -/
def statements (names : List (List Char)) :
    Nat → List Statement → List Token → Option (List Statement × List Token)
  | 0, _, _ => none
  | _ + 1, acc, .punct .rbrace :: rest => some (acc.reverse, rest)
  | fuel + 1, acc, tokens => do
      let (s, rest) ← statement names fuel tokens
      statements names fuel (s :: acc) rest

end

/-- The parameters `T x, …` after the `(` of a function, and the tokens after the `)`. -/
def parameters (names : List (List Char)) :
    Nat → List Parameter → List Token → Option (List Parameter × List Token)
  | 0, _, _ => none
  | fuel + 1, acc, tokens => do
      let (type, rest) ← ctype names tokens
      match rest with
      | .ident x :: .punct .comma :: rest =>
          parameters names fuel (⟨type, some (String.ofList x)⟩ :: acc) rest
      | .ident x :: .punct .rparen :: rest =>
          some ((⟨type, some (String.ofList x)⟩ :: acc).reverse, rest)
      | _ => none

/-- The function definition `static inline T f(…) { … }` at the start of `tokens`. -/
def function (names : List (List Char)) (fuel : Nat) (tokens : List Token) :
    Option (FunctionDefinition × List Token) := do
  let rest ← match tokens with
    | .keyword .static :: .ident word :: rest => if word == inlineWord then some rest else none
    | _ => none
  let (result, rest) ← ctype names rest
  let (name, rest) ← match rest with
    | .ident name :: .punct .lparen :: rest => some (String.ofList name, rest)
    | _ => none
  let ((ps, style), rest) ← match rest with
    | .keyword .void :: .punct .rparen :: rest => some (([], EmptyParameterStyle.void), rest)
    | .punct .rparen :: rest => some (([], .unspecified), rest)
    | rest => do
        let (ps, rest) ← parameters names fuel [] rest
        some ((ps, .void), rest)
  let rest ← match rest with
    | .punct .lbrace :: rest => some rest
    | _ => none
  let (body, rest) ← statements names fuel [] rest
  some ({ linkage := .internal, result, name, parameters := ps, emptyParameterStyle := style,
          body }, rest)

/-- The items of `tokens`, in reverse order after `acc`, with the typedef names `names` declared
before them. -/
def items : Nat → List (List Char) → List Item → List Token → Option (List Item)
  | 0, _, _, _ => none
  | _ + 1, _, acc, [] => some acc.reverse
  | fuel + 1, names, acc, .ident word :: rest =>
      if word == typedefWord then do
        let (type, rest) ← ctype names rest
        match rest with
        | .ident name :: .punct .semicolon :: rest =>
            items fuel (name :: names) (.typedef type (String.ofList name) :: acc) rest
        | _ => none
      else none
  | fuel + 1, names, acc, tokens => do
      let (d, rest) ← function names fuel tokens
      items fuel names (.function d :: acc) rest

/-- **The header reader.** The items of the tokens `tokens` (`source`), kept only if their tokens
(`Item.tokens`) are `tokens` (`tokens_of_parse`); sixteen steps of fuel per token. -/
def parse (tokens : List Token) : Except String (List Item) :=
  match items (16 * tokens.length + 16) [] [] tokens with
  | some is =>
      if is.flatMap Item.tokens = tokens then .ok is
      else .error "the reading does not give back the tokens"
  | none => .error "the tokens are not a header text"

/-- **The round trip of the header reader (every list of tokens).** The tokens of the items that
`parse` reads from `tokens` are `tokens`. -/
theorem tokens_of_parse {tokens : List Token} {is : List Item} (h : parse tokens = .ok is) :
    is.flatMap Item.tokens = tokens := by
  unfold parse at h
  split at h
  · split at h
    · cases h
      assumption
    · cases h
  · cases h

/-! ## Typedef names and `__builtin_expect` -/

/-- The type with the typedef names of `ds` replaced by their types (a typedef name is a synonym
for its type, C11 6.7.8). -/
def resolveType (ds : List (String × CType)) : CType → CType
  | .named name => (ds.lookup name).getD (.named name)
  | .pointer element => .pointer (resolveType ds element)
  | type => type

mutual

/-- The expression with the typedef names of `ds` in its casts replaced by their types. -/
def resolveExpr (ds : List (String × CType)) : Expr → Expr
  | .call function arguments type =>
    .call (resolveExpr ds function) (resolveExprs ds arguments) type
  | .cast type value => .cast (resolveType ds type) (resolveExpr ds value)
  | .addressOf value type => .addressOf (resolveExpr ds value) type
  | .unary operation value type => .unary operation (resolveExpr ds value) type
  | .binary operation left right type =>
      .binary operation (resolveExpr ds left) (resolveExpr ds right) type
  | .parenthesized value => .parenthesized (resolveExpr ds value)
  | e => e

/-- `resolveExpr` on each expression of a list. -/
def resolveExprs (ds : List (String × CType)) : List Expr → List Expr
  | [] => []
  | e :: rest => resolveExpr ds e :: resolveExprs ds rest

end

/-- The name `__builtin_expect`. -/
def expectName : String := "__builtin_expect"

/-- A controlling expression with `__builtin_expect(e, c)` (an integer constant `c`), alone or in
parentheses, read as `e`. -/
def condition : Expr → Expr
  | .parenthesized value => .parenthesized (condition value)
  | e@(.call (.global name _) [value, .integer _ _ _] _) => if name = expectName then value else e
  | e => e

mutual

/-- The statement with `resolveExpr` on its expressions, `resolveType` on its declarations and
`condition` on the condition of each `if`. -/
def resolveStatement (ds : List (String × CType)) : Statement → Statement
  | .expression value => .expression (resolveExpr ds value)
  | .assign left right => .assign (resolveExpr ds left) (resolveExpr ds right)
  | .declare storage type name (some (.expression value)) =>
      .declare storage (resolveType ds type) name (some (.expression (resolveExpr ds value)))
  | .declare storage type name none => .declare storage (resolveType ds type) name none
  | .block body => .block (resolveStatements ds body)
  | .ifThenElse style c thenBranch elseBranch =>
      .ifThenElse style (condition (resolveExpr ds c)) (resolveStatement ds thenBranch)
        (resolveStatement ds elseBranch)
  | .return (some value) => .return (some (resolveExpr ds value))
  | s => s

/-- `resolveStatement` on each statement of a list. -/
def resolveStatements (ds : List (String × CType)) : List Statement → List Statement
  | [] => []
  | s :: rest => resolveStatement ds s :: resolveStatements ds rest

end

/-- The function definitions of the items, each with the typedef names of the typedefs before it
replaced by their types (`resolveType`, `resolveStatement`). -/
def definitions : List (String × CType) → List Item → List FunctionDefinition
  | _, [] => []
  | ds, .typedef type name :: rest => definitions ((name, resolveType ds type) :: ds) rest
  | ds, .function d :: rest =>
      { d with result := resolveType ds d.result
               parameters := d.parameters.map fun p => { p with type := resolveType ds p.type }
               body := resolveStatements ds d.body } :: definitions ds rest

/-! ## The text of `lean.h` -/

/-- **The `lean.h` text that the helpers are read from**: lines of `include/lean/lean.h` of the
Lean 4.35 toolchain, verbatim, in blocks separated by an empty line, in the order of the file
(`FrontEnd.HeaderTest` checks that each block is a part of the toolchain's file): the five
typedefs of the object pointer types, the `LEAN_LIKELY` of compilers with `__builtin_expect`,
`LEAN_MAX_SMALL_NAT`, and the function definitions of the helpers. `lean.h` is Copyright (c) 2019
Microsoft Corporation, released under Apache 2.0 license (author Leonardo de Moura); the excerpt
keeps its text unchanged. -/
def text : String :=
"typedef lean_object * lean_obj_arg;

typedef lean_object * b_lean_obj_arg;

typedef lean_object * u_lean_obj_arg;

typedef lean_object * lean_obj_res;

typedef lean_object * b_lean_obj_res;

#define LEAN_LIKELY(x) (__builtin_expect((x), 1))

#define LEAN_MAX_SMALL_NAT (SIZE_MAX >> 1)

static inline lean_object * lean_box(size_t n) { return (lean_object*)(((size_t)(n) << 1) | 1); }

static inline lean_obj_res lean_usize_to_nat(size_t n) {
    if (LEAN_LIKELY(n <= LEAN_MAX_SMALL_NAT))
        return lean_box(n);
    else
        return lean_big_usize_to_nat(n);
}

static inline lean_obj_res lean_unsigned_to_nat(unsigned n) {
    return lean_usize_to_nat(n);
}

static inline uint8_t lean_bool_to_uint8(uint8_t a) { return a; }

static inline uint8_t lean_uint8_sub(uint8_t a1, uint8_t a2) { return a1-a2; }

static inline uint8_t lean_uint8_land(uint8_t a, uint8_t b) { return a & b; }

static inline uint8_t lean_uint8_shift_left(uint8_t a, uint8_t b) { return a << (b % 8); }

static inline uint8_t lean_uint8_dec_eq(uint8_t a1, uint8_t a2) { return a1 == a2; }

static inline uint8_t lean_uint8_dec_lt(uint8_t a1, uint8_t a2) { return a1 < a2; }

static inline uint32_t lean_uint8_to_uint32(uint8_t a) { return ((uint32_t)a); }

static inline uint16_t lean_uint16_land(uint16_t a, uint16_t b) { return a & b; }

static inline uint8_t lean_uint16_dec_eq(uint16_t a1, uint16_t a2) { return a1 == a2; }

static inline uint8_t lean_uint16_dec_lt(uint16_t a1, uint16_t a2) { return a1 < a2; }

static inline uint32_t lean_uint32_add(uint32_t a1, uint32_t a2) { return a1+a2; }

static inline uint32_t lean_uint32_mul(uint32_t a1, uint32_t a2) { return 1U*a1*a2; }

static inline uint32_t lean_uint32_lor(uint32_t a, uint32_t b) { return a | b; }

static inline uint32_t lean_uint32_shift_left(uint32_t a, uint32_t b) { return a << (b % 32); }

static inline uint8_t lean_uint32_dec_eq(uint32_t a1, uint32_t a2) { return a1 == a2; }

static inline uint8_t lean_uint32_dec_lt(uint32_t a1, uint32_t a2) { return a1 < a2; }

static inline uint8_t lean_uint32_dec_le(uint32_t a1, uint32_t a2) { return a1 <= a2; }

static inline uint8_t lean_uint32_to_uint8(uint32_t a) { return ((uint8_t)a); }

static inline uint64_t lean_uint64_add(uint64_t a1, uint64_t a2) { return a1+a2; }

static inline uint64_t lean_uint64_land(uint64_t a, uint64_t b) { return a & b; }

static inline uint64_t lean_uint64_xor(uint64_t a, uint64_t b) { return a ^ b; }

static inline uint8_t lean_uint64_dec_lt(uint64_t a1, uint64_t a2) { return a1 < a2; }

static inline size_t lean_usize_lor(size_t a, size_t b) { return a | b; }

static inline uint8_t lean_usize_dec_lt(size_t a1, size_t a2) { return a1 < a2; }

static inline lean_obj_res lean_io_result_mk_ok(lean_obj_arg a) {
    lean_object * r = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(r, 0, a);
    return r;
}
"

/-- The `SIZE_MAX` of the C library at LP64 (C11 7.20.3, `<stdint.h>`), which `LEAN_MAX_SMALL_NAT`
names: the largest value of the 64-bit `size_t`. -/
def platform : String :=
"#define SIZE_MAX (18446744073709551615UL)
"

open Lean Elab Command Meta in
/-- `#toList_eq c`, for a definition `c` whose value is a string literal, adds the theorem
`c.toList_eq : c.toList = l`, where `l` is the list literal of the characters of the string
(`toExpr`, never copied by hand). Its proof is `String.toList_ofList` at `l`, which only the kernel
checks: it expands the string literal to `String.ofList` of its characters and compares the two
lists, so it decodes no UTF-8 (the elaborator's unification of the same equation is slow). -/
elab "#toList_eq " c:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let some (.defnInfo d) := (← getEnv).find? n | throwError "{n} is not a definition"
  let .lit (.strVal s) := d.value | throwError "the value of {n} is not a string literal"
  let l := toExpr s.toList
  let type ← mkEq (mkApp (mkConst ``String.toList) (mkConst n)) l
  let value := mkApp (mkConst ``String.toList_ofList) l
  addDecl (.thmDecl { name := n ++ `toList_eq, levelParams := [], type, value })
  addDocStringCore (n ++ `toList_eq) s!"The characters of `{n}` as a list literal, checked by \
    the kernel (`String.toList_ofList`)."

#toList_eq platform
#toList_eq text

/-- The characters of the platform line and the `lean.h` text. -/
def chars : List Char := (platform ++ text).toList

set_option maxRecDepth 100000 in
/-- The function definitions that the header reader reads from `chars`, with their typedef names
resolved (`definitions`). -/
def_eval functions : List FunctionDefinition :=
  ((source chars >>= parse).toOption.map (definitions [])).getD []

set_option maxRecDepth 100000 in
/-- The header reader reads `functions` from `chars`, the characters of `platform ++ text`: the
kernel evaluates the reader at the list literals of `platform.toList_eq` and `text.toList_eq`. -/
theorem functions_eq : (do return definitions [] (← parse (← source chars))) =
    (Except.ok functions : Except String (List FunctionDefinition)) := by
  rw [chars, String.toList_append, platform.toList_eq, text.toList_eq]
  kernel_rfl

/-! ## The helpers of a Clight program from the text

The kernel compares the definitions that `agrees` checks with the `DecidableEq` instances derived
here, which compare identifiers by their natural numbers (`posToNat`, injective), so each
comparison of two identifiers is one comparison of two numbers. -/

section

/-- Identifiers compared by their natural numbers. -/
@[instance_reducible] def decEqByNat : DecidableEq positive := fun a b =>
  decidable_of_iff (posToNat a = posToNat b) ⟨fun h => posToNat_injective h, fun h => h ▸ rfl⟩

attribute [local instance high] decEqByNat

local instance (priority := high) : DecidableEq Common.AST.ident := decEqByNat
local instance (priority := high) : DecidableEq Csyntax.label := decEqByNat
local instance (priority := high) : DecidableEq Common.Values.block := decEqByNat

deriving instance DecidableEq for Cop.unary_operation
deriving instance DecidableEq for Cop.binary_operation
deriving instance DecidableEq for Cop.incr_or_decr
deriving instance DecidableEq for Csyntax.expr
deriving instance DecidableEq for Csyntax.statement
deriving instance DecidableEq for Csyntax.function

end

/-- The function definitions of `functions` that have an identifier under `t`, each with the
natural number of its identifier. -/
def identified (t : Elab.Table) : List (Nat × FunctionDefinition) :=
  functions.filterMap fun d => (t.ident d.name).map fun i => (posToNat i, d)

/-- The function definition of `hs` at the identifier `i`, compared by natural number. -/
def lookup (hs : List (Nat × FunctionDefinition)) (i : positive) : Option FunctionDefinition :=
  (hs.find? (·.1 == posToNat i)).map (·.2)

/-- The natural numbers of the identifiers under `t` of the function definitions of the unit
`u`; `none` at a name that `t` has no identifier of. -/
def unitIds (t : Elab.Table) (u : TranslationUnit) : List (Option Nat) :=
  (Elab.definitions u).map fun e => (t.ident e.name).map posToNat

/-- The function definition of the text at the Clight definition `d`, with the Clight function of
`d`: at an internal function that the unit `u` does not define (`unitIds`) and the text defines
(`identified`), identifiers compared by natural number; `none` everywhere else. -/
def textual (t : Elab.Table) (u : TranslationUnit)
    (d : positive × Common.AST.globdef (Ctypes.fundef Clight.function) Ctypes.type) :
    Option (FunctionDefinition × Clight.function) :=
  match d.2 with
  | .Gfun (.Internal f) =>
    if (unitIds t u).contains (some (posToNat d.1)) then none
    else (lookup (identified t) d.1).map (·, f)
  | _ => none

/-- The CompCert C definition of the Clight definition `d`: the elaboration of the text's
definition (`textual`) with the globals `g` in scope where the text defines it, otherwise
`Elab.definition`. -/
def definition (t : Elab.Table) (u : TranslationUnit) (g : Elab.Globals)
    (d : positive × Common.AST.globdef (Ctypes.fundef Clight.function) Ctypes.type) :
    Option (positive × Common.AST.globdef Csyntax.fundef Ctypes.type) :=
  match textual t u d with
  | some (e, _) => return (d.1, .Gfun (.Internal (← Elab.function t g e)))
  | none => Elab.definition t u g d

/-- **The program with the helper bodies from the text**: `Elab.program t u q` with each internal
function of `q` that `u` does not define and the text defines elaborated from the text
(`definition`) instead of embedded from `q`. -/
def program (t : Elab.Table) (u : TranslationUnit) (q : Clight.program) :
    Option Csyntax.program := do
  return { prog_defs := ← q.prog_defs.mapM (definition t u (Elab.globals t u q))
           prog_public := q.prog_public
           prog_main := q.prog_main
           prog_types := q.prog_types
           prog_comp_env := q.prog_comp_env
           prog_comp_env_eq := q.prog_comp_env_eq }

/-- **The reader with the helper bodies from the text**: `program` at the unit that `parse` reads
from `text` (`FrontEnd.read` with `program` for `Elab.program`). -/
def read (t : Elab.Table) (text : String) (q : Clight.program) : Option Csyntax.program :=
  match FrontEnd.parse text with
  | .ok unit => program t unit q
  | .error _ => none

/-- **The check of the helper bodies of the text against `q`** (a `Bool`, evaluated by compiled
code and by the kernel): at every internal function of `q` that the unit `u` does not define and
the text defines, the elaboration of the text's definition with the globals of `u` and `q` is the
embedding of `q`'s function (`Elab.embedFunction`). -/
def agrees (t : Elab.Table) (u : TranslationUnit) (q : Clight.program) : Bool :=
  q.prog_defs.all fun d =>
    match textual t u d with
    | some (e, f) => decide (Elab.function t (Elab.globals t u q) e = Elab.embedFunction f)
    | none => true

/-- Where the text defines the Clight definition `d`, `Elab.definition` embeds its Clight
function. -/
theorem definition_of_textual {t : Elab.Table} {u : TranslationUnit} {g : Elab.Globals}
    {d : positive × Common.AST.globdef (Ctypes.fundef Clight.function) Ctypes.type}
    {e : FunctionDefinition} {f : Clight.function} (h : textual t u d = some (e, f)) :
    Elab.definition t u g d = return (d.1, .Gfun (.Internal (← Elab.embedFunction f))) := by
  obtain ⟨i, x⟩ := d
  unfold textual at h
  split at h
  · next f' internal =>
    split at h
    · cases h
    · next defined =>
      cases found : lookup (identified t) i <;>
        simp only [found, Option.map, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
      obtain ⟨-, rfl⟩ := h
      have unread : (Elab.definitions u).find? (fun e => t.ident e.name == some i) = none := by
        refine List.find?_eq_none.2 fun e mem same => defined ?_
        rw [beq_iff_eq] at same
        exact List.elem_iff.2 (List.mem_map.2 ⟨e, mem, by rw [same]; rfl⟩)
      simp only at internal
      simp only [Elab.definition, unread, internal]
  · cases h

/-- `mapM` at two functions that agree on the list. -/
theorem mapM_congr {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, List.mapM_cons, h a List.mem_cons_self,
      mapM_congr fun b hb => h b (List.mem_cons_of_mem a hb)]

/-- **The text gives the program of the elaboration when the check passes (every table, unit and
Clight program).** -/
theorem program_eq {t : Elab.Table} {u : TranslationUnit} {q : Clight.program}
    (h : agrees t u q = true) : program t u q = Elab.program t u q := by
  have same : q.prog_defs.mapM (definition t u (Elab.globals t u q)) =
      q.prog_defs.mapM (Elab.definition t u (Elab.globals t u q)) := mapM_congr fun d mem => by
    have hd := List.all_eq_true.1 h d mem
    unfold definition
    revert hd
    cases found : textual t u d with
    | none => intro _; rfl
    | some ef =>
      obtain ⟨e, f⟩ := ef
      intro hd
      simp only [decide_eq_true_eq] at hd
      simp only [definition_of_textual found, hd]
  unfold program Elab.program
  simp only [same]
  rfl

/-- The reader with the helper bodies from the text gives the program of `FrontEnd.read` when the
check passes at the unit that `parse` reads from `text` (every table, text and Clight program). -/
theorem read_eq {t : Elab.Table} {text : String} {q : Clight.program}
    (h : ∀ u, FrontEnd.parse text = .ok u → agrees t u q = true) :
    read t text q = FrontEnd.read t text q := by
  unfold read FrontEnd.read
  cases parsed : FrontEnd.parse text with
  | ok u => exact program_eq (h u parsed)
  | error _ => rfl

end CertiLean.FrontEnd.Header
