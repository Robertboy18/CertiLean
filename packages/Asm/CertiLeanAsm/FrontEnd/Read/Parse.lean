/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLeanAsm.FrontEnd.Read.Lex

@[expose] public section

/-!
# Reading the printed C back into the surface syntax

`unitOfTokens` reads the tokens of the text of a translation unit, as
`Surface.TranslationUnit.render` prints it, back into a `Surface.TranslationUnit`. It is a
recursive-descent parser over the tokens of `lex`, and it accepts exactly one layout for each tree:
the spaces, line breaks and punctuation that the renderers of `CertiLean.EmitC.Surface` print.

The reader is syntactic. The text shows no types and does not tell locals from globals, so every
expression carries the placeholder type `unknown`, every identifier in an expression is read as
`Expr.global`, and every string literal as one of `signed char`; the elaborator assigns the types
and resolves the names. Expressions are read with the C precedences and associativity of C11 6.5,
so a tree is read as a C compiler reads its text. A binary operator with a space on each side is
read as `Expr.binary` and one without spaces as `Expr.binaryCompact`.

Where several trees print the same text, the reader picks one:
* the type `lean_object` is `CType.leanObject` and `r()` is `CType.unprototypedFunction r`;
* `const B` inside a type is `CType.named` of the text `const B`;
* a cast or a declaration starts with a type keyword, `const` or one of the `lean.h` type names of
  `typedefName` (C tells a cast from a parenthesized expression by its typedef names);
* `{a}` and `{}` are `Initializer.list`, `{a,b}` is a packed list and `{a, b }` a padded one;
* a brace block that starts with declarations `T x; ` on one line is `Statement.codeBlock`, any
  other brace block is `Statement.block`, and no `Statement.sequence` is read;
* the body of a label is the one statement after it, as the emitter prints join points;
* an empty parameter clause `(void)` has the empty style `void`, `()` the style `unspecified`, and a
  nonempty clause the default style of its structure.

Every function is a structural recursion on a fuel argument, which `unitOfTokens` sets to sixteen
steps per token plus sixteen. Each step consumes a token or is one of a bounded number of steps
between two tokens, so the fuel is meant to suffice for every printed text (the round-trip theorem
would prove it; no file of the corpora ran out of it). Running out of fuel is a failure, never a
different reading.
-/

namespace CertiLean.FrontEnd.Read

open CertiLean.EmitC.Surface

/-- The type the reader gives every expression: the empty named type, a placeholder for the type the
elaborator assigns. -/
def unknown : CType :=
  .named ""

/-- Why the reader stopped: what it expected and the tokens at which it stopped. -/
structure Failure where
  expected : String
  rest : List Token

/-- Stop with the failure that `what` was expected at `rest`. -/
def expected {α : Type} (what : String) (rest : List Token) : Except Failure α :=
  .error ⟨what, rest⟩

/-- Stop because the fuel ran out. -/
def outOfFuel {α : Type} (rest : List Token) : Except Failure α :=
  expected "less nesting (the fuel ran out)" rest

/-- The tokens after the tokens `pattern`, which must start `tokens`. -/
def expect (pattern : List Token) (tokens : List Token) : Except Failure (List Token) :=
  match pattern, tokens with
  | [], rest => .ok rest
  | token :: pattern, next :: rest =>
      if token == next then expect pattern rest
      else expected (String.join ((token :: pattern).map Token.text)) (next :: rest)
  | pattern, [] => expected (String.join (pattern.map Token.text)) []

/-- The characters after the prefix `pre` of `chars`, if `pre` is a prefix of `chars`. -/
def afterPrefix : List Char → List Char → Option (List Char)
  | [], rest => some rest
  | c :: pre, d :: rest => if c == d then afterPrefix pre rest else none
  | _ :: _, [] => none

/-- The value of the decimal digits `text` as `toString` prints a natural number: no sign and no
leading zero. -/
def natural (text : List Char) : Option Nat :=
  match text with
  | [] => none
  | ['0'] => some 0
  | '0' :: _ => none
  | _ =>
      if text.all Char.isDigit then
        some (text.foldl (fun value digit => 10 * value + (digit.toNat - '0'.toNat)) 0)
      else
        none

/-! ## Types -/

/-- The `lean.h` type names that the printed C uses as types (C11 6.7.8 typedef names), read as
`CType.named`. -/
def typedefName : List Char → Bool
  | ['l', 'e', 'a', 'n', '_', 'c', 't', 'o', 'r', '_', 'o', 'b', 'j', 'e', 'c', 't']
  | ['l', 'e', 'a', 'n', '_', 'a', 'r', 'r', 'a', 'y', '_', 'o', 'b', 'j', 'e', 'c', 't']
  | ['l', 'e', 'a', 'n', '_', 's', 'a', 'r', 'r', 'a', 'y', '_', 'o', 'b', 'j', 'e', 'c', 't']
  | ['l', 'e', 'a', 'n', '_', 's', 't', 'r', 'i', 'n', 'g', '_', 'o', 'b', 'j', 'e', 'c', 't']
  | ['l', 'e', 'a', 'n', '_', 'c', 'l', 'o', 's', 'u', 'r', 'e', '_', 'o', 'b', 'j', 'e', 'c', 't']
  | ['l', 'e', 'a', 'n', '_', 'o', 'n', 'c', 'e', '_', 'c', 'e', 'l', 'l', '_', 't']
  | ['l', 'e', 'a', 'n', '_', 't', 'h', 'u', 'n', 'k', '_', 'o', 'b', 'j', 'e', 'c', 't']
  | ['l', 'e', 'a', 'n', '_', 't', 'a', 's', 'k', '_', 'o', 'b', 'j', 'e', 'c', 't']
  | ['l', 'e', 'a', 'n', '_', 'r', 'e', 'f', '_', 'o', 'b', 'j', 'e', 'c', 't']
  | ['l', 'e', 'a', 'n', '_', 'e', 'x', 't', 'e', 'r', 'n', 'a', 'l', '_',
      'o', 'b', 'j', 'e', 'c', 't'] =>
      true
  | _ => false

/-- The type without suffixes at the start of `tokens`: a type keyword or two, `lean_object`, or a
`typedefName`. -/
def baseType : List Token → Except Failure (CType × List Token)
  | .keyword .void :: rest => .ok (.void, rest)
  | .keyword .bool :: rest => .ok (.bool, rest)
  | .keyword .signed :: .space :: .keyword .char :: rest => .ok (.char .signed, rest)
  | .keyword .unsigned :: .space :: .keyword .char :: rest => .ok (.char .unsigned, rest)
  | .keyword .unsigned :: .space :: .keyword .int :: rest => .ok (.int .unsigned, rest)
  | .keyword .unsigned :: .space :: .keyword .long :: .space :: .keyword .long :: rest =>
      .ok (.longLong .unsigned, rest)
  | .keyword .unsigned :: .space :: .keyword .long :: rest => .ok (.long .unsigned, rest)
  | .keyword .int :: rest => .ok (.int .signed, rest)
  | .keyword .long :: .space :: .keyword .long :: rest => .ok (.longLong .signed, rest)
  | .keyword .long :: rest => .ok (.long .signed, rest)
  | .keyword .uint8 :: rest => .ok (.uint8, rest)
  | .keyword .uint16 :: rest => .ok (.uint16, rest)
  | .keyword .uint32 :: rest => .ok (.uint32, rest)
  | .keyword .uint64 :: rest => .ok (.uint64, rest)
  | .keyword .size :: rest => .ok (.size, rest)
  | .keyword .float :: rest => .ok (.float32, rest)
  | .keyword .double :: rest => .ok (.float64, rest)
  | .keyword .leanObject :: rest => .ok (.leanObject, rest)
  | .ident name :: rest =>
      if typedefName name then .ok (.named (String.ofList name), rest)
      else expected "a type" (.ident name :: rest)
  | rest => expected "a type" rest

/-- A `baseType`, or `const` and a `baseType` `B`, read as the named type `const B`. -/
def qualifiedBase : List Token → Except Failure (CType × List Token)
  | .keyword .const :: .space :: rest => do
      let (base, rest) ← baseType rest
      .ok (.named ("const " ++ base.render), rest)
  | rest => baseType rest

mutual

  /-- `type` followed by the pointer, array and function suffixes at the start of `tokens`. -/
  def typeSuffixes : Nat → CType → List Token → Except Failure (CType × List Token)
    | 0, _, rest => outOfFuel rest
    | fuel + 1, type, .punct .star :: rest => typeSuffixes fuel (.pointer type) rest
    | fuel + 1, type, .punct .lbracket :: .punct .rbracket :: rest =>
        typeSuffixes fuel (.array type none) rest
    | fuel + 1, type, .punct .lbracket :: .number text :: .punct .rbracket :: rest =>
        match natural text with
        | some length => typeSuffixes fuel (.array type (some length)) rest
        | none => expected "an array length" (.number text :: rest)
    | fuel + 1, type, .punct .lparen :: .punct .rparen :: rest =>
        typeSuffixes fuel (.unprototypedFunction type) rest
    | fuel + 1, type, .punct .lparen :: rest => do
        let (types, rest) ← typeArguments fuel [] rest
        typeSuffixes fuel (.function type types) rest
    | _ + 1, type, rest => .ok (type, rest)

  /-- The argument types of a function type after its `(`, in reverse order after `acc`, and the
  tokens after its `)`. -/
  def typeArguments : Nat → List CType → List Token → Except Failure (List CType × List Token)
    | 0, _, rest => outOfFuel rest
    | fuel + 1, acc, tokens => do
        let (type, rest) ← ctype fuel tokens
        match rest with
        | .punct .comma :: .space :: rest => typeArguments fuel (type :: acc) rest
        | .punct .rparen :: rest => .ok ((type :: acc).reverse, rest)
        | rest => expected "`, ` or `)` after an argument type" rest

  /-- The type at the start of `tokens`: a `qualifiedBase` and its suffixes. -/
  def ctype : Nat → List Token → Except Failure (CType × List Token)
    | 0, rest => outOfFuel rest
    | fuel + 1, tokens => do
        let (base, rest) ← qualifiedBase tokens
        typeSuffixes fuel base rest

end

/-! ## Expressions -/

/-- The binary operator spelled by a punctuator. -/
def binaryOperation : Punct → Option BinaryOperation
  | .plus => some .add
  | .minus => some .subtract
  | .star => some .multiply
  | .slash => some .divide
  | .percent => some .modulo
  | .shl => some .shiftLeft
  | .shr => some .shiftRight
  | .amp => some .bitwiseAnd
  | .bar => some .bitwiseOr
  | .caret => some .bitwiseXor
  | .eqEq => some .equal
  | .bangEq => some .notEqual
  | .lt => some .less
  | .le => some .lessEqual
  | .gt => some .greater
  | .ge => some .greaterEqual
  | .ampAmp => some .logicalAnd
  | .barBar => some .logicalOr
  | _ => none

/-- The precedence of a binary operator in C11 6.5.5 to 6.5.14, higher binding tighter. -/
def precedence : BinaryOperation → Nat
  | .multiply | .divide | .modulo => 9
  | .add | .subtract => 8
  | .shiftLeft | .shiftRight => 7
  | .less | .lessEqual | .greater | .greaterEqual => 6
  | .equal | .notEqual => 5
  | .bitwiseAnd => 4
  | .bitwiseXor => 3
  | .bitwiseOr => 2
  | .logicalAnd => 1
  | .logicalOr => 0

/-- The binary operator at the start of `tokens`, whether it has a space on each side (`true`) or
none (`false`), and the tokens after it and its spaces. -/
def binaryOperator : List Token → Option (BinaryOperation × Bool × List Token)
  | .space :: .punct symbol :: .space :: rest =>
      (binaryOperation symbol).map fun operation => (operation, true, rest)
  | .punct _ :: .space :: _ => none
  | .punct symbol :: rest =>
      (binaryOperation symbol).map fun operation => (operation, false, rest)
  | _ => none

/-- The integer constant spelled `text`: decimal digits without a leading zero and the suffix `u`,
`ULL` or none. -/
def integer (text : List Char) : Option Expr :=
  let (digits, suffixText) := takeWhile Char.isDigit text
  let suffix : Option IntegerSuffix :=
    match suffixText with
    | [] => some IntegerSuffix.none
    | ['u'] => some IntegerSuffix.unsigned
    | ['U', 'L', 'L'] => some IntegerSuffix.unsignedLongLong
    | _ => none
  match natural digits, suffix with
  | some value, some suffix => some (.integer value suffix unknown)
  | _, _ => none

/-- The identifier, integer constant or string literal at the start of `tokens`. -/
def primary : List Token → Except Failure (Expr × List Token)
  | .ident name :: rest => .ok (.global (String.ofList name) unknown, rest)
  | .number text :: rest =>
      match integer text with
      | some value => .ok (value, rest)
      | none => expected "a decimal integer constant" (.number text :: rest)
  | .string value :: rest => .ok (.string (String.ofList value) .signed, rest)
  | rest => expected "an expression" rest

mutual

  /-- The expression at the start of `tokens` whose binary operators all have at least the
  precedence `least`. -/
  def expr : Nat → Nat → List Token → Except Failure (Expr × List Token)
    | 0, _, rest => outOfFuel rest
    | fuel + 1, least, tokens => do
        let (left, rest) ← unary fuel tokens
        binaryTail fuel least left rest

  /-- The binary operations of precedence at least `least` that follow the operand `left`, read left
  associatively. -/
  def binaryTail : Nat → Nat → Expr → List Token → Except Failure (Expr × List Token)
    | 0, _, _, rest => outOfFuel rest
    | fuel + 1, least, left, tokens =>
        match binaryOperator tokens with
        | some (operation, spaced, rest) =>
            if least ≤ precedence operation then do
              let (right, rest) ← expr fuel (precedence operation + 1) rest
              let combined :=
                if spaced then Expr.binary operation left right unknown
                else Expr.binaryCompact operation left right unknown
              binaryTail fuel least combined rest
            else
              .ok (left, tokens)
        | none => .ok (left, tokens)

  /-- The unary expression at the start of `tokens` (C11 6.5.3 and 6.5.4): a prefix operator and its
  operand, `sizeof(T)`, a cast and its operand, or a postfix expression. -/
  def unary : Nat → List Token → Except Failure (Expr × List Token)
    | 0, rest => outOfFuel rest
    | fuel + 1, .punct .bang :: tokens => do
        let (value, rest) ← unary fuel tokens
        .ok (.unary .logicalNot value unknown, rest)
    | fuel + 1, .punct .tilde :: tokens => do
        let (value, rest) ← unary fuel tokens
        .ok (.unary .bitwiseNot value unknown, rest)
    | fuel + 1, .punct .minus :: tokens => do
        let (value, rest) ← unary fuel tokens
        .ok (.unary .negate value unknown, rest)
    | fuel + 1, .punct .amp :: tokens => do
        let (value, rest) ← unary fuel tokens
        .ok (.addressOf value unknown, rest)
    | fuel + 1, .keyword .sizeof :: .punct .lparen :: tokens => do
        let (measured, rest) ← ctype fuel tokens
        let rest ← expect [.punct .rparen] rest
        .ok (.sizeOf measured unknown, rest)
    | fuel + 1, .punct .lparen :: tokens =>
        match ctype fuel tokens with
        | .ok (type, .punct .rparen :: rest) => do
            let (value, rest) ← unary fuel rest
            .ok (.cast type value, rest)
        | _ => do
            let (inner, rest) ← expr fuel 0 tokens
            let rest ← expect [.punct .rparen] rest
            postfixTail fuel (.parenthesized inner) rest
    | fuel + 1, tokens => do
        let (value, rest) ← primary tokens
        postfixTail fuel value rest

  /-- The calls and subscripts that follow `value` (C11 6.5.2). -/
  def postfixTail : Nat → Expr → List Token → Except Failure (Expr × List Token)
    | 0, _, rest => outOfFuel rest
    | fuel + 1, function, .punct .lparen :: .punct .rparen :: rest =>
        postfixTail fuel (.call function [] unknown) rest
    | fuel + 1, function, .punct .lparen :: tokens => do
        let (values, rest) ← arguments fuel [] tokens
        postfixTail fuel (.call function values unknown) rest
    | fuel + 1, array, .punct .lbracket :: tokens => do
        let (index, rest) ← expr fuel 0 tokens
        let rest ← expect [.punct .rbracket] rest
        postfixTail fuel (.subscript array index unknown) rest
    | _ + 1, value, rest => .ok (value, rest)

  /-- The arguments of a call after its `(`, in reverse order after `acc`, and the tokens after its
  `)`. -/
  def arguments : Nat → List Expr → List Token → Except Failure (List Expr × List Token)
    | 0, _, rest => outOfFuel rest
    | fuel + 1, acc, tokens => do
        let (value, rest) ← expr fuel 0 tokens
        match rest with
        | .punct .comma :: .space :: rest => arguments fuel (value :: acc) rest
        | .punct .rparen :: rest => .ok ((value :: acc).reverse, rest)
        | rest => expected "`, ` or `)` after an argument" rest

end

/-! ## Initializers -/

mutual

  /-- The initializer at the start of `tokens`: a brace-enclosed list, a designated initializer or
  an expression. -/
  def initializer : Nat → List Token → Except Failure (Initializer × List Token)
    | 0, rest => outOfFuel rest
    | _ + 1, .punct .lbrace :: .punct .rbrace :: rest => .ok (.list [], rest)
    | _ + 1, .punct .lbrace :: .space :: .punct .rbrace :: rest => .ok (.listWith .padded [], rest)
    | fuel + 1, .punct .lbrace :: tokens => do
        let (first, rest) ← initializer fuel tokens
        initializerTail fuel none [first] rest
    | fuel + 1, .punct .dot :: .ident field :: .space :: .punct .assign :: .space :: tokens => do
        let (value, rest) ← initializer fuel tokens
        .ok (.designated (String.ofList field) value, rest)
    | fuel + 1, tokens => do
        let (value, rest) ← expr fuel 0 tokens
        .ok (.expression value, rest)

  /-- The rest of a brace-enclosed list after its elements `acc` (in reverse order). `bare` is
  `some true` after a separator `,`, `some false` after a separator `, `, and `none` before the
  first separator; all separators of a list are the same. -/
  def initializerTail : Nat → Option Bool → List Initializer → List Token →
      Except Failure (Initializer × List Token)
    | 0, _, _, rest => outOfFuel rest
    | fuel + 1, bare, acc, .punct .comma :: .space :: tokens =>
        if bare == some true then
          expected "the separator `,` of a packed list" (.punct .comma :: .space :: tokens)
        else do
          let (value, rest) ← initializer fuel tokens
          initializerTail fuel (some false) (value :: acc) rest
    | fuel + 1, bare, acc, .punct .comma :: tokens =>
        if bare == some false then
          expected "the separator `, ` of a list" (.punct .comma :: tokens)
        else do
          let (value, rest) ← initializer fuel tokens
          initializerTail fuel (some true) (value :: acc) rest
    | _ + 1, bare, acc, .punct .rbrace :: rest =>
        if bare == some true then .ok (.listWith .packed acc.reverse, rest)
        else .ok (.list acc.reverse, rest)
    | _ + 1, bare, acc, .space :: .punct .rbrace :: rest =>
        if bare == some true then
          expected "`}` after a packed list" (.space :: .punct .rbrace :: rest)
        else .ok (.listWith .padded acc.reverse, rest)
    | _ + 1, _, _, rest => expected "`,`, `, ` or `}` in an initializer list" rest

end

/-! ## Statements -/

/-- The declarator after the type `type`: a space and a name, followed for an array type by its
brackets (`CType.renderDeclaration`); the declared type and the name. -/
def declarator (type : CType) : List Token → Except Failure ((CType × String) × List Token)
  | .space :: .ident name :: .punct .lbracket :: .punct .rbracket :: rest =>
      .ok ((.array type none, String.ofList name), rest)
  | .space :: .ident name :: .punct .lbracket :: .number text :: .punct .rbracket :: rest =>
      match natural text with
      | some length => .ok ((.array type (some length), String.ofList name), rest)
      | none => expected "an array length" (.number text :: rest)
  | .space :: .ident name :: rest =>
      match type with
      | .array .. => expected "the brackets of an array type after the declared name" rest
      | _ => .ok ((type, String.ofList name), rest)
  | rest => expected "a space and a declared name" rest

/-- The declaration statement of storage class `storage` at the start of `tokens`: a type, a
declarator, an optional initializer, `;` and a line break. -/
def declaration (fuel : Nat) (storage : StorageClass) (tokens : List Token) :
    Except Failure (Statement × List Token) := do
  let (type, rest) ← ctype fuel tokens
  let ((type, name), rest) ← declarator type rest
  match rest with
  | .punct .semicolon :: .newline :: rest => .ok (.declare storage type name none, rest)
  | .space :: .punct .assign :: .space :: rest => do
      let (value, rest) ← initializer fuel rest
      let rest ← expect [.punct .semicolon, .newline] rest
      .ok (.declare storage type name (some value), rest)
  | rest => expected "`;` or ` = ` after a declarator" rest

/-- The declarations `T x; ` of the first line of a code block, in reverse order after `acc`. -/
def codeDeclarations : Nat → List Statement → List Token →
    Except Failure (List Statement × List Token)
  | 0, _, rest => outOfFuel rest
  | fuel + 1, acc, tokens =>
      let next : Except Failure (Statement × List Token) := do
        let (type, rest) ← ctype fuel tokens
        let ((type, name), rest) ← declarator type rest
        let rest ← expect [.punct .semicolon, .space] rest
        .ok (.declare .automatic type name none, rest)
      match next with
      | .ok (declared, rest) => codeDeclarations fuel (declared :: acc) rest
      | .error _ => .ok (acc.reverse, tokens)

/-- Whether `tokens` end a list of statements: at the end of the text, a `}`, a `case` or `default`
label, or an `else`. -/
def endsStatements : List Token → Bool
  | [] => true
  | .punct .rbrace :: _ => true
  | .keyword .case :: _ => true
  | .keyword .default :: _ => true
  | .keyword .else_ :: _ => true
  | _ => false

mutual

  /-- The statement at the start of `tokens`. -/
  def statement : Nat → List Token → Except Failure (Statement × List Token)
    | 0, rest => outOfFuel rest
    | _ + 1, .punct .semicolon :: .newline :: rest => .ok (.skip, rest)
    | fuel + 1, .punct .lbrace :: .newline :: tokens => do
        let (declared, rest) ← codeDeclarations fuel [] tokens
        match declared with
        | [] => do
            let (body, rest) ← statements fuel [] rest
            let rest ← expect [.punct .rbrace, .newline] rest
            .ok (.block body, rest)
        | _ => do
            let rest ← expect [.newline] rest
            let (body, rest') ← statements fuel [] rest
            match body with
            | .declare .automatic _ _ none :: _ =>
                expected "a statement other than a declaration without initializer after the \
                  declarations of a code block" rest
            | _ => do
                let rest ← expect [.punct .rbrace, .newline] rest'
                .ok (.codeBlock (declared ++ body), rest)
    | fuel + 1, .keyword .if_ :: .punct .lparen :: tokens => do
        let (condition, rest) ← expr fuel 0 tokens
        let rest ← expect [.punct .rparen] rest
        let (thenBranch, rest) ← statement fuel rest
        let rest ← expect [.keyword .else_] rest
        let (elseBranch, rest) ← statement fuel rest
        .ok (.ifThenElse .compact condition thenBranch elseBranch, rest)
    | fuel + 1, .keyword .if_ :: .space :: .punct .lparen :: tokens => do
        let (condition, rest) ← expr fuel 0 tokens
        let rest ← expect [.punct .rparen, .newline] rest
        let (thenBranch, rest) ← statement fuel rest
        let rest ← expect [.keyword .else_, .newline] rest
        let (elseBranch, rest) ← statement fuel rest
        .ok (.ifThenElse .code condition thenBranch elseBranch, rest)
    | fuel + 1, .keyword .switch :: .punct .lparen :: tokens => do
        let (discriminant, rest) ← expr fuel 0 tokens
        let rest ← expect [.punct .rparen, .newline, .punct .lbrace, .newline] rest
        let (alternatives, rest) ← arms fuel [] rest
        let rest ← expect [.punct .rbrace, .newline] rest
        .ok (.switch discriminant alternatives, rest)
    | fuel + 1, .keyword .while_ :: .space :: .punct .lparen :: tokens => do
        let (condition, rest) ← expr fuel 0 tokens
        let rest ← expect [.punct .rparen] rest
        let (body, rest) ← statement fuel rest
        .ok (.whileLoop condition body, rest)
    | _ + 1, .keyword .return_ :: .punct .semicolon :: .newline :: rest => .ok (.return none, rest)
    | fuel + 1, .keyword .return_ :: .space :: tokens => do
        let (value, rest) ← expr fuel 0 tokens
        let rest ← expect [.punct .semicolon, .newline] rest
        .ok (.return (some value), rest)
    | _ + 1, .keyword .goto :: .space :: .ident target :: .punct .semicolon :: .newline :: rest =>
        .ok (.goto (String.ofList target), rest)
    | fuel + 1, .ident name :: .punct .colon :: .newline :: tokens => do
        let (body, rest) ← statement fuel tokens
        .ok (.label (String.ofList name) [body], rest)
    | fuel + 1, .keyword .static :: .space :: tokens => declaration fuel .static tokens
    | fuel + 1, .keyword .extern :: .space :: tokens => declaration fuel .extern tokens
    | fuel + 1, tokens =>
        match ctype fuel tokens with
        | .ok _ => declaration fuel .automatic tokens
        | .error _ => do
            let (left, rest) ← expr fuel 0 tokens
            match rest with
            | .punct .semicolon :: .newline :: rest => .ok (.expression left, rest)
            | .space :: .punct .assign :: .space :: rest => do
                let (right, rest) ← expr fuel 0 rest
                let rest ← expect [.punct .semicolon, .newline] rest
                .ok (.assign left right, rest)
            | rest => expected "`;` or ` = ` after an expression" rest

  /-- The statements at the start of `tokens` up to one that `endsStatements`, in reverse order
  after `acc`. -/
  def statements : Nat → List Statement → List Token →
      Except Failure (List Statement × List Token)
    | 0, _, rest => outOfFuel rest
    | fuel + 1, acc, tokens =>
        if endsStatements tokens then
          .ok (acc.reverse, tokens)
        else do
          let (next, rest) ← statement fuel tokens
          statements fuel (next :: acc) rest

  /-- The `case` and `default` arms of a switch, in reverse order after `acc`. -/
  def arms : Nat → List (Option Nat × List Statement) → List Token →
      Except Failure (List (Option Nat × List Statement) × List Token)
    | 0, _, rest => outOfFuel rest
    | fuel + 1, acc,
        .keyword .case :: .space :: .number text :: .punct .colon :: .newline :: tokens =>
        match natural text with
        | some value => do
            let (body, rest) ← statements fuel [] tokens
            arms fuel ((some value, body) :: acc) rest
        | none => expected "a case value" (.number text :: tokens)
    | fuel + 1, acc, .keyword .default :: .punct .colon :: .space :: .newline :: tokens => do
        let (body, rest) ← statements fuel [] tokens
        arms fuel ((none, body) :: acc) rest
    | _ + 1, acc, rest => .ok (acc.reverse, rest)

end

/-! ## Top-level items -/

/-- The linkage prefix at the start of `tokens`. -/
def linkage : List Token → Linkage × List Token
  | .keyword .leanExport :: .space :: rest => (.exported, rest)
  | .keyword .static :: .space :: rest => (.internal, rest)
  | .keyword .extern :: .space :: rest => (.external, rest)
  | rest => (.plain, rest)

/-- The parameter at the start of `tokens`: a type and an optional declarator. -/
def parameter (fuel : Nat) (tokens : List Token) : Except Failure (Parameter × List Token) := do
  let (type, rest) ← ctype fuel tokens
  match rest with
  | .space :: .ident _ :: _ => do
      let ((type, name), rest) ← declarator type rest
      .ok (⟨type, some name⟩, rest)
  | rest => .ok (⟨type, none⟩, rest)

/-- The parameters of a nonempty parameter clause, in reverse order after `acc`, and the tokens
after its `)`. -/
def parameterList : Nat → List Parameter → List Token →
    Except Failure (List Parameter × List Token)
  | 0, _, rest => outOfFuel rest
  | fuel + 1, acc, tokens => do
      let (next, rest) ← parameter fuel tokens
      match rest with
      | .punct .comma :: .space :: rest => parameterList fuel (next :: acc) rest
      | .punct .rparen :: rest => .ok ((next :: acc).reverse, rest)
      | rest => expected "`, ` or `)` after a parameter" rest

/-- The parameter clause after a `(`: the parameters and, for an empty clause, its style. -/
def parameterClause (fuel : Nat) : List Token →
    Except Failure ((List Parameter × Option EmptyParameterStyle) × List Token)
  | .keyword .void :: .punct .rparen :: rest => .ok (([], some .void), rest)
  | .punct .rparen :: rest => .ok (([], some .unspecified), rest)
  | tokens => do
      let (parameters, rest) ← parameterList fuel [] tokens
      .ok ((parameters, none), rest)

/-- The type of a top-level item and whether the item is `const`: `const B` followed by a space is a
`const` item of type `B`, and every other type is read by `ctype`. -/
def itemType (fuel : Nat) : List Token → Except Failure ((Bool × CType) × List Token)
  | .keyword .const :: .space :: tokens => do
      let (base, rest) ← baseType tokens
      match rest with
      | .space :: _ => .ok ((true, base), rest)
      | rest => do
          let (type, rest) ← typeSuffixes fuel (.named ("const " ++ base.render)) rest
          .ok ((false, type), rest)
  | tokens => do
      let (type, rest) ← ctype fuel tokens
      .ok ((false, type), rest)

/-- The function declaration, function definition or global definition at the start of `tokens`. -/
def definition (fuel : Nat) (tokens : List Token) : Except Failure (ExternalItem × List Token) := do
  let (linkage, tokens) := linkage tokens
  let ((constant, type), rest) ← itemType fuel tokens
  match rest with
  | .space :: .ident name :: .punct .lparen :: rest => do
      let name := String.ofList name
      let result := if constant then CType.named ("const " ++ type.render) else type
      let ((parameters, style), rest) ← parameterClause fuel rest
      match rest with
      | .punct .semicolon :: .newline :: rest =>
          .ok (.functionDeclaration
            { linkage, result, name, parameters,
              emptyParameterStyle := style.getD .unspecified }, rest)
      | .punct .lbrace :: .newline :: rest => do
          let (body, rest) ← statements fuel [] rest
          let rest ← expect [.punct .rbrace, .newline] rest
          .ok (.functionDefinition
            { linkage, result, name, parameters,
              emptyParameterStyle := style.getD .void, body }, rest)
      | rest => expected "`;` or `{` after a parameter clause" rest
  | rest => do
      let ((type, name), rest) ← declarator type rest
      match rest with
      | .punct .semicolon :: .newline :: rest =>
          .ok (.globalDefinition ⟨linkage, constant, type, name, none⟩, rest)
      | .space :: .punct .assign :: .space :: rest => do
          let (value, rest) ← initializer fuel rest
          let rest ← expect [.punct .semicolon, .newline] rest
          .ok (.globalDefinition ⟨linkage, constant, type, name, some value⟩, rest)
      | rest => expected "`;`, ` = ` or a parameter clause after a declarator" rest

/-- Whether `tokens` end a list of items: at the end of the text, `#else` or `#endif`. -/
def endsItems : List Token → Bool
  | [] => true
  | .directive ['e', 'l', 's', 'e'] :: _ => true
  | .directive ['e', 'n', 'd', 'i', 'f'] :: _ => true
  | _ => false

mutual

  /-- The item at the start of `tokens`: a directive (`#include <h>`, `#pragma`, or `#if` with its
  items up to `#endif`) or a `definition`. -/
  def item : Nat → List Token → Except Failure (ExternalItem × List Token)
    | 0, rest => outOfFuel rest
    | fuel + 1, .directive line :: .newline :: tokens =>
        match afterPrefix ['i', 'n', 'c', 'l', 'u', 'd', 'e', ' ', '<'] line with
        | some header =>
            if header.getLast? == some '>' then
              .ok (.include (String.ofList header.dropLast), tokens)
            else expected "`>` at the end of an `#include`" (.directive line :: tokens)
        | none =>
            match afterPrefix ['p', 'r', 'a', 'g', 'm', 'a', ' '] line with
            | some body => .ok (.pragma (String.ofList body), tokens)
            | none =>
                match afterPrefix ['i', 'f', ' '] line with
                | some condition => do
                    let (thenItems, rest) ← items fuel [] tokens
                    match rest with
                    | .directive ['e', 'l', 's', 'e'] :: .newline :: rest => do
                        let (elseItems, rest) ← items fuel [] rest
                        let rest ← expect [.directive ['e', 'n', 'd', 'i', 'f'], .newline] rest
                        match elseItems with
                        | [] => expected "an item after `#else`" rest
                        | _ =>
                            .ok (.conditional (String.ofList condition) thenItems elseItems, rest)
                    | .directive ['e', 'n', 'd', 'i', 'f'] :: .newline :: rest =>
                        .ok (.conditional (String.ofList condition) thenItems [], rest)
                    | rest => expected "`#else` or `#endif`" rest
                | none =>
                    expected "`#include <...>`, `#pragma ...` or `#if ...`"
                      (.directive line :: .newline :: tokens)
    | fuel + 1, tokens => definition fuel tokens

  /-- The items at the start of `tokens` up to one that `endsItems`, in reverse order after `acc`.
  -/
  def items : Nat → List ExternalItem → List Token →
      Except Failure (List ExternalItem × List Token)
    | 0, _, rest => outOfFuel rest
    | fuel + 1, acc, tokens =>
        if endsItems tokens then
          .ok (acc.reverse, tokens)
        else do
          let (next, rest) ← item fuel tokens
          items fuel (next :: acc) rest

end

/-- The fuel of the reader for `tokens`: sixteen steps per token and sixteen more. -/
def fuelFor (tokens : List Token) : Nat :=
  16 * (tokens.length + 1)

/-- The description of a failure in a text of tokens `tokens`: the line where the reader stopped,
what it expected, and the text of the next tokens. -/
def Failure.describe (tokens : List Token) (failure : Failure) : String :=
  let consumed := tokens.length - failure.rest.length
  let line := (tokens.take consumed).countP (· == Token.newline) + 1
  let context := String.join ((failure.rest.take 12).map Token.text)
  s!"line {line}: expected {failure.expected} before {repr context}"

/-- The translation unit of the tokens `tokens`, which must all be read. -/
def unitOfTokens (tokens : List Token) : Except Failure TranslationUnit := do
  let (read, rest) ← items (fuelFor tokens) [] tokens
  match rest with
  | [] => .ok ⟨read⟩
  | rest => expected "an item" rest

end CertiLean.FrontEnd.Read
