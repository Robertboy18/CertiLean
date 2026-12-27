/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.Surface

@[expose] public section

/-!
# Tokens of the C text that Lean's emitter prints

`lex` splits C text into the tokens of C11 6.4 that the reader accepts, keeping the layout as
tokens: one `Token.space` per space and one `Token.newline` per line break, because the reader is
exact (the renderers of `CertiLean.EmitC.Surface` print one layout for each tree, and the reader
accepts only that layout). A line that starts with `#` is one `Token.directive` holding the rest of
the line. Identifiers that are keywords of the printed C become `Token.keyword`.

The lexer follows C's maximal munch for every punctuator, including those the reader never accepts
(`++`, `--`, `->`, the compound assignments, `?`, `...`, the digraphs): they become `Punct.other`,
so text such as `a--b` is not read as `a - -b`. String literals are decoded exactly as
`Surface.quoteString` encodes them (the escapes `\n`, `\r`, `\t`, `\\`, `\"`, `\?` and the
three-digit octal escapes of the codes below 32) and every other spelling is rejected. Comments,
character constants, line splices, tabs, carriage returns and any character outside these classes
are rejected. `Token.text` is the spelling of a token, except that every `Punct.other` has the text
`?` whatever it was lexed from, so the text of a lexed list with no `Punct.other` is the
concatenation of the texts of its tokens.

The lexer is a structural recursion on its fuel, one step per character, so the kernel can
evaluate it.
-/

namespace CertiLean.FrontEnd.Read

/-- The C punctuators of the printed C (C11 6.4.6). `other` is every punctuator the reader does not
accept (`++`, `--`, `->`, compound assignments, `?`, `...`, the digraphs, a `#` inside a line). -/
inductive Punct where
  | lparen | rparen | lbrace | rbrace | lbracket | rbracket
  | semicolon | comma | dot | colon
  | amp | ampAmp | bar | barBar | caret | tilde | bang | bangEq | assign | eqEq
  | lt | le | shl | gt | ge | shr
  | plus | minus | star | slash | percent
  | other
  deriving Repr, DecidableEq

/-- The keywords of the printed C: statement keywords, storage and linkage words (`LEAN_EXPORT`
is the export macro of `lean.h`), and the words of the C types of `Surface.CType`. -/
inductive Keyword where
  | if_ | else_ | switch | case | default | while_ | return_ | goto | sizeof
  | static | extern | const | leanExport
  | void | bool | signed | unsigned | char | int | long
  | uint8 | uint16 | uint32 | uint64 | size | float | double | leanObject
  deriving Repr, DecidableEq

/-- The C tokens of the printed text, with its layout: identifiers, keywords, preprocessing numbers
(as printed), decoded string literals, punctuators, one space, one line break, and a whole
directive line (the text after its leading `#`). -/
inductive Token where
  | ident (name : List Char)
  | keyword (word : Keyword)
  | number (text : List Char)
  | string (value : List Char)
  | punct (symbol : Punct)
  | space
  | newline
  | directive (line : List Char)
  deriving Repr, DecidableEq

/-- The spelling of a keyword. -/
def Keyword.text : Keyword → String
  | .if_ => "if"
  | .else_ => "else"
  | .switch => "switch"
  | .case => "case"
  | .default => "default"
  | .while_ => "while"
  | .return_ => "return"
  | .goto => "goto"
  | .sizeof => "sizeof"
  | .static => "static"
  | .extern => "extern"
  | .const => "const"
  | .leanExport => "LEAN_EXPORT"
  | .void => "void"
  | .bool => "bool"
  | .signed => "signed"
  | .unsigned => "unsigned"
  | .char => "char"
  | .int => "int"
  | .long => "long"
  | .uint8 => "uint8_t"
  | .uint16 => "uint16_t"
  | .uint32 => "uint32_t"
  | .uint64 => "uint64_t"
  | .size => "size_t"
  | .float => "float"
  | .double => "double"
  | .leanObject => "lean_object"

/-- The spelling of a punctuator; `other` stands for every punctuator the reader does not accept and
is spelled `?`. -/
def Punct.text : Punct → String
  | .lparen => "("
  | .rparen => ")"
  | .lbrace => "{"
  | .rbrace => "}"
  | .lbracket => "["
  | .rbracket => "]"
  | .semicolon => ";"
  | .comma => ","
  | .dot => "."
  | .colon => ":"
  | .amp => "&"
  | .ampAmp => "&&"
  | .bar => "|"
  | .barBar => "||"
  | .caret => "^"
  | .tilde => "~"
  | .bang => "!"
  | .bangEq => "!="
  | .assign => "="
  | .eqEq => "=="
  | .lt => "<"
  | .le => "<="
  | .shl => "<<"
  | .gt => ">"
  | .ge => ">="
  | .shr => ">>"
  | .plus => "+"
  | .minus => "-"
  | .star => "*"
  | .slash => "/"
  | .percent => "%"
  | .other => "?"

/-- The text of a token: its spelling, a string literal quoted by `Surface.quoteString`, and a
directive line after its `#`. -/
def Token.text : Token → String
  | .ident name => String.ofList name
  | .keyword word => word.text
  | .number text => String.ofList text
  | .string value => CertiLean.EmitC.Surface.quoteString (String.ofList value)
  | .punct symbol => symbol.text
  | .space => " "
  | .newline => "\n"
  | .directive line => "#" ++ String.ofList line

/-- The keyword spelled by `name`, if any. -/
def keyword? : List Char → Option Keyword
  | ['i', 'f'] => some .if_
  | ['e', 'l', 's', 'e'] => some .else_
  | ['s', 'w', 'i', 't', 'c', 'h'] => some .switch
  | ['c', 'a', 's', 'e'] => some .case
  | ['d', 'e', 'f', 'a', 'u', 'l', 't'] => some .default
  | ['w', 'h', 'i', 'l', 'e'] => some .while_
  | ['r', 'e', 't', 'u', 'r', 'n'] => some .return_
  | ['g', 'o', 't', 'o'] => some .goto
  | ['s', 'i', 'z', 'e', 'o', 'f'] => some .sizeof
  | ['s', 't', 'a', 't', 'i', 'c'] => some .static
  | ['e', 'x', 't', 'e', 'r', 'n'] => some .extern
  | ['c', 'o', 'n', 's', 't'] => some .const
  | ['L', 'E', 'A', 'N', '_', 'E', 'X', 'P', 'O', 'R', 'T'] => some .leanExport
  | ['v', 'o', 'i', 'd'] => some .void
  | ['b', 'o', 'o', 'l'] => some .bool
  | ['s', 'i', 'g', 'n', 'e', 'd'] => some .signed
  | ['u', 'n', 's', 'i', 'g', 'n', 'e', 'd'] => some .unsigned
  | ['c', 'h', 'a', 'r'] => some .char
  | ['i', 'n', 't'] => some .int
  | ['l', 'o', 'n', 'g'] => some .long
  | ['u', 'i', 'n', 't', '8', '_', 't'] => some .uint8
  | ['u', 'i', 'n', 't', '1', '6', '_', 't'] => some .uint16
  | ['u', 'i', 'n', 't', '3', '2', '_', 't'] => some .uint32
  | ['u', 'i', 'n', 't', '6', '4', '_', 't'] => some .uint64
  | ['s', 'i', 'z', 'e', '_', 't'] => some .size
  | ['f', 'l', 'o', 'a', 't'] => some .float
  | ['d', 'o', 'u', 'b', 'l', 'e'] => some .double
  | ['l', 'e', 'a', 'n', '_', 'o', 'b', 'j', 'e', 'c', 't'] => some .leanObject
  | _ => none

/-- Whether `c` may start a C identifier: an ASCII letter or `_`. -/
def identStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

/-- Whether `c` may continue a C identifier or a preprocessing number: an ASCII letter, digit or
`_`. -/
def identPart (c : Char) : Bool :=
  c.isAlphanum || c == '_'

/-- The longest prefix of `chars` whose characters satisfy `p`, and the rest. -/
def takeWhile (p : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs =>
      if p c then
        let (taken, rest) := takeWhile p cs
        (c :: taken, rest)
      else
        ([], c :: cs)

/-- The punctuator at the start of `chars` by maximal munch (C11 6.4:4) and the rest, for a first
character that is not a letter, digit, `_`, `"`, space or line break. A comment start is an error.
-/
def punct : List Char → Except String (Punct × List Char)
  | '(' :: cs => .ok (.lparen, cs)
  | ')' :: cs => .ok (.rparen, cs)
  | '{' :: cs => .ok (.lbrace, cs)
  | '}' :: cs => .ok (.rbrace, cs)
  | '[' :: cs => .ok (.lbracket, cs)
  | ']' :: cs => .ok (.rbracket, cs)
  | ';' :: cs => .ok (.semicolon, cs)
  | ',' :: cs => .ok (.comma, cs)
  | '~' :: cs => .ok (.tilde, cs)
  | '?' :: cs => .ok (.other, cs)
  | '#' :: cs => .ok (.other, cs)
  | '.' :: '.' :: '.' :: cs => .ok (.other, cs)
  | '.' :: c :: cs => if c.isDigit then .error "a number starting with ." else .ok (.dot, c :: cs)
  | ['.'] => .ok (.dot, [])
  | ':' :: '>' :: cs => .ok (.other, cs)
  | ':' :: cs => .ok (.colon, cs)
  | '&' :: '&' :: cs => .ok (.ampAmp, cs)
  | '&' :: '=' :: cs => .ok (.other, cs)
  | '&' :: cs => .ok (.amp, cs)
  | '|' :: '|' :: cs => .ok (.barBar, cs)
  | '|' :: '=' :: cs => .ok (.other, cs)
  | '|' :: cs => .ok (.bar, cs)
  | '^' :: '=' :: cs => .ok (.other, cs)
  | '^' :: cs => .ok (.caret, cs)
  | '!' :: '=' :: cs => .ok (.bangEq, cs)
  | '!' :: cs => .ok (.bang, cs)
  | '=' :: '=' :: cs => .ok (.eqEq, cs)
  | '=' :: cs => .ok (.assign, cs)
  | '<' :: '<' :: '=' :: cs => .ok (.other, cs)
  | '<' :: '<' :: cs => .ok (.shl, cs)
  | '<' :: '=' :: cs => .ok (.le, cs)
  | '<' :: ':' :: cs => .ok (.other, cs)
  | '<' :: '%' :: cs => .ok (.other, cs)
  | '<' :: cs => .ok (.lt, cs)
  | '>' :: '>' :: '=' :: cs => .ok (.other, cs)
  | '>' :: '>' :: cs => .ok (.shr, cs)
  | '>' :: '=' :: cs => .ok (.ge, cs)
  | '>' :: cs => .ok (.gt, cs)
  | '+' :: '+' :: cs => .ok (.other, cs)
  | '+' :: '=' :: cs => .ok (.other, cs)
  | '+' :: cs => .ok (.plus, cs)
  | '-' :: '-' :: cs => .ok (.other, cs)
  | '-' :: '=' :: cs => .ok (.other, cs)
  | '-' :: '>' :: cs => .ok (.other, cs)
  | '-' :: cs => .ok (.minus, cs)
  | '*' :: '=' :: cs => .ok (.other, cs)
  | '*' :: cs => .ok (.star, cs)
  | '/' :: '*' :: _ => .error "a comment"
  | '/' :: '/' :: _ => .error "a comment"
  | '/' :: '=' :: cs => .ok (.other, cs)
  | '/' :: cs => .ok (.slash, cs)
  | '%' :: '=' :: cs => .ok (.other, cs)
  | '%' :: '>' :: cs => .ok (.other, cs)
  | '%' :: ':' :: cs => .ok (.other, cs)
  | '%' :: cs => .ok (.percent, cs)
  | c :: _ => .error s!"the character {repr c}"
  | [] => .error "end of text"

/-- The value of the three octal digits `a b c` if it is below 32 (the codes `quoteString` prints in
octal), else `none`. -/
def octalEscape (a b c : Char) : Option Char :=
  if a == '0' && ('0' ≤ b && b ≤ '3') && ('0' ≤ c && c ≤ '7') then
    some (Char.ofNat ((b.toNat - '0'.toNat) * 8 + (c.toNat - '0'.toNat)))
  else
    none

/-- The body of a string literal after its opening quote: the decoded characters, in reverse
order after `acc`, and the text after the closing quote. Exactly the encodings of
`Surface.quoteString` are accepted. -/
def stringBody : Nat → List Char → List Char → Except String (List Char × List Char)
  | 0, _, _ => .error "out of fuel"
  | _ + 1, acc, '"' :: cs => .ok (acc.reverse, cs)
  | fuel + 1, acc, '\\' :: 'n' :: cs => stringBody fuel ('\n' :: acc) cs
  | fuel + 1, acc, '\\' :: 'r' :: cs => stringBody fuel ('\r' :: acc) cs
  | fuel + 1, acc, '\\' :: 't' :: cs => stringBody fuel ('\t' :: acc) cs
  | fuel + 1, acc, '\\' :: '\\' :: cs => stringBody fuel ('\\' :: acc) cs
  | fuel + 1, acc, '\\' :: '"' :: cs => stringBody fuel ('"' :: acc) cs
  | fuel + 1, acc, '\\' :: '?' :: cs => stringBody fuel ('?' :: acc) cs
  | fuel + 1, acc, '\\' :: a :: b :: c :: cs =>
      match octalEscape a b c with
      | some d => stringBody fuel (d :: acc) cs
      | none => .error "a string escape that quoteString does not print"
  | _ + 1, _, '\\' :: _ => .error "a string escape that quoteString does not print"
  | fuel + 1, acc, c :: cs =>
      if c.toNat ≤ 31 || c == '?' then
        .error "a raw character that quoteString escapes"
      else
        stringBody fuel (c :: acc) cs
  | _ + 1, _, [] => .error "an unterminated string"

/-- The message `message` at the line after the tokens `acc` (in reverse order). -/
def lexError {α} (acc : List Token) (message : String) : Except String α :=
  .error s!"line {acc.count .newline + 1}: {message}"

/-- The tokens of `chars`, in reverse order after `acc`. `lineStart` holds at the start of the
text and after a line break, where a `#` starts a directive line. -/
def lexAux : Nat → Bool → List Token → List Char → Except String (List Token)
  | 0, _, acc, _ => lexError acc "out of fuel"
  | _ + 1, _, acc, [] => .ok acc.reverse
  | fuel + 1, _, acc, ' ' :: cs => lexAux fuel false (.space :: acc) cs
  | fuel + 1, _, acc, '\n' :: cs => lexAux fuel true (.newline :: acc) cs
  | fuel + 1, true, acc, '#' :: cs =>
      let (line, rest) := takeWhile (· != '\n') cs
      if line.getLast? == some '\\' || line.contains '\r' then
        lexError acc "a directive with a line splice or carriage return"
      else
        lexAux fuel false (.directive line :: acc) rest
  | fuel + 1, _, acc, '"' :: cs =>
      match stringBody fuel [] cs with
      | .ok (value, rest) => lexAux fuel false (.string value :: acc) rest
      | .error message => lexError acc message
  | fuel + 1, _, acc, c :: cs =>
      if identStart c then
        let (name, rest) := takeWhile identPart (c :: cs)
        let token := match keyword? name with
          | some word => .keyword word
          | none => .ident name
        lexAux fuel false (token :: acc) rest
      else if c.isDigit then
        let (text, rest) := takeWhile identPart (c :: cs)
        lexAux fuel false (.number text :: acc) rest
      else
        match punct (c :: cs) with
        | .ok (symbol, rest) => lexAux fuel false (.punct symbol :: acc) rest
        | .error message => lexError acc message

/-- The tokens of `chars` (`lexAux` with one step of fuel per character). -/
def lex (chars : List Char) : Except String (List Token) :=
  lexAux (chars.length + 1) true [] chars

end CertiLean.FrontEnd.Read
