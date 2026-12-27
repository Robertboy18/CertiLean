/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import Lean.Elab.Term
public import CertiLean.EmitC.Surface

import all CertiLean.EmitC.Surface

@[expose] public section

/-!
# The C text of a Surface tree as a list of characters

`TranslationUnit.renderChars` prints a translation unit as the list of the characters of its C
text, with one function per renderer of `CertiLean.EmitC.Surface` and the same cases, and
`TranslationUnit.toList_render` proves for every unit `u` that `u.render.toList = u.renderChars`
(likewise `X.toList_render` for every other renderer `X.render`). The functions recurse
structurally on the trees and build lists of characters, so the kernel evaluates them without the
`String` operations of the renderers (appends of byte arrays, and the UTF-8 decoding that
`String.toList` does, which the kernel runs as a well-founded recursion); only the strings stored in
the tree (names, header names, string literals) are decoded with `String.toList`. The fixed texts
are list literals (`chars%`), numbers are `Nat.toDigits 10` (`Nat.toList_repr`), string literals
are escaped by `quoteChars` (`toList_quoteString`) and lists with separators are joined by
`List.intercalate` (`String.toList_intercalate`). Function bodies are built in front of the rest
of the text (`Statement.renderAllOnto`, equal to `Statement.renderAllChars` followed by the rest:
`Statement.renderAllOnto_eq`), so that each character of a nested statement is built once whatever
its depth.
-/

namespace CertiLean.EmitC.Surface

open Lean Elab Term in
/-- `chars% "text"` is the list literal of the characters of the string literal `"text"`, built
when the term is elaborated, so that the kernel works on it without decoding a `String`. -/
elab "chars% " text:str : term => return toExpr text.getString.toList

/-! ## Types -/

mutual

/-- The characters of `CType.render type`. -/
def CType.renderChars : CType → List Char
  | .void => chars% "void"
  | .bool => chars% "bool"
  | .char .signed => chars% "signed char"
  | .char .unsigned => chars% "unsigned char"
  | .int .signed => chars% "int"
  | .int .unsigned => chars% "unsigned int"
  | .long .signed => chars% "long"
  | .long .unsigned => chars% "unsigned long"
  | .longLong .signed => chars% "long long"
  | .longLong .unsigned => chars% "unsigned long long"
  | .uint8 => chars% "uint8_t"
  | .uint16 => chars% "uint16_t"
  | .uint32 => chars% "uint32_t"
  | .uint64 => chars% "uint64_t"
  | .size => chars% "size_t"
  | .float32 => chars% "float"
  | .float64 => chars% "double"
  | .leanObject => chars% "lean_object"
  | .named name => name.toList
  | .pointer element => element.renderChars ++ ['*']
  | .array element none => element.renderChars ++ ['[', ']']
  | .array element (some length) => element.renderChars ++ '[' :: Nat.toDigits 10 length ++ [']']
  | .function result arguments =>
      result.renderChars ++ '(' :: (chars% ", ").intercalate (CType.mapChars arguments) ++ [')']
  | .unprototypedFunction result => result.renderChars ++ ['(', ')']
  termination_by structural type => type

/-- `CType.renderChars` of each type of a list. -/
def CType.mapChars : List CType → List (List Char)
  | [] => []
  | type :: types => type.renderChars :: CType.mapChars types
  termination_by structural types => types

end

mutual

theorem CType.toList_render : ∀ type : CType, type.render.toList = type.renderChars
  | .void | .bool | .uint8 | .uint16 | .uint32 | .uint64 | .size | .float32 | .float64
  | .leanObject => by simp [CType.render, CType.renderChars]
  | .char s | .int s | .long s | .longLong s => by
      cases s <;> simp [CType.render, CType.renderChars]
  | .named name => by simp [CType.render, CType.renderChars]
  | .pointer element => by
      simp [CType.render, CType.renderChars, String.toList_append, CType.toList_render element]
  | .array element none => by
      simp [CType.render, CType.renderChars, String.toList_append, CType.toList_render element]
  | .array element (some length) => by
      simp [CType.render, CType.renderChars, String.toList_append, CType.toList_render element]
  | .function result arguments => by
      simp [CType.render, CType.renderChars, String.toList_append, CType.toList_render result,
        String.toList_intercalate, ← CType.mapChars_eq arguments]
  | .unprototypedFunction result => by
      simp [CType.render, CType.renderChars, String.toList_append, CType.toList_render result]
  termination_by structural type => type

theorem CType.mapChars_eq :
    ∀ types : List CType, (types.map CType.render).map String.toList = CType.mapChars types
  | [] => rfl
  | type :: types => by
      simp only [List.map, CType.mapChars, CType.toList_render type, CType.mapChars_eq types]
  termination_by structural types => types

end

/-- The characters of `CType.renderDeclaration type name`. -/
def CType.renderDeclarationChars (type : CType) (name : String) : List Char :=
  match type with
  | .array element none => element.renderChars ++ ' ' :: name.toList ++ ['[', ']']
  | .array element (some length) =>
      element.renderChars ++ ' ' :: name.toList ++ '[' :: Nat.toDigits 10 length ++ [']']
  | _ => type.renderChars ++ ' ' :: name.toList

theorem CType.toList_renderDeclaration (type : CType) (name : String) :
    (type.renderDeclaration name).toList = type.renderDeclarationChars name := by
  cases type with
  | array element length =>
      cases length <;>
        simp [CType.renderDeclaration, CType.renderDeclarationChars, CType.toList_render]
  | _ => simp [CType.renderDeclaration, CType.renderDeclarationChars, CType.toList_render]

/-! ## Expressions and initializers -/

/-- The characters of `IntegerSuffix.render`. -/
def IntegerSuffix.renderChars : IntegerSuffix → List Char
  | .none => []
  | .unsigned => ['u']
  | .unsignedLongLong => chars% "ULL"

theorem IntegerSuffix.toList_render (suffix : IntegerSuffix) :
    suffix.render.toList = suffix.renderChars := by
  cases suffix <;> simp [IntegerSuffix.render, IntegerSuffix.renderChars]

/-- The characters of `UnaryOperation.render`. -/
def UnaryOperation.renderChars : UnaryOperation → List Char
  | .logicalNot => ['!']
  | .bitwiseNot => ['~']
  | .negate => ['-']

theorem UnaryOperation.toList_render (operation : UnaryOperation) :
    operation.render.toList = operation.renderChars := by
  cases operation <;> simp [UnaryOperation.render, UnaryOperation.renderChars]

/-- The characters of `BinaryOperation.render`. -/
def BinaryOperation.renderChars : BinaryOperation → List Char
  | .add => ['+']
  | .subtract => ['-']
  | .multiply => ['*']
  | .divide => ['/']
  | .modulo => ['%']
  | .shiftLeft => ['<', '<']
  | .shiftRight => ['>', '>']
  | .bitwiseAnd => ['&']
  | .bitwiseOr => ['|']
  | .bitwiseXor => ['^']
  | .equal => ['=', '=']
  | .notEqual => ['!', '=']
  | .less => ['<']
  | .lessEqual => ['<', '=']
  | .greater => ['>']
  | .greaterEqual => ['>', '=']
  | .logicalAnd => ['&', '&']
  | .logicalOr => ['|', '|']

theorem BinaryOperation.toList_render (operation : BinaryOperation) :
    operation.render.toList = operation.renderChars := by
  cases operation <;> simp [BinaryOperation.render, BinaryOperation.renderChars]

/-- The characters that `quoteString` prints for the character `c` of a string literal. -/
def escapeChars (c : Char) : List Char :=
  if c == '\n' then ['\\', 'n']
  else if c == '\r' then ['\\', 'r']
  else if c == '\t' then ['\\', 't']
  else if c == '\\' then ['\\', '\\']
  else if c == '\"' then ['\\', '\"']
  else if c == '?' then ['\\', '?']
  else if c.toNat <= 31 then
    ['\\', (c.toNat / 64).digitChar, (c.toNat / 8 % 8).digitChar, (c.toNat % 8).digitChar]
  else [c]

/-- The characters of `quoteString value` from those of `value`. -/
def quoteChars (value : List Char) : List Char :=
  '\"' :: value.flatMap escapeChars ++ ['\"']

/-- The text that `quoteString` prints for one character, as `quoteString` computes it. -/
private def escape (c : Char) : String :=
  if c == '\n' then "\\n"
  else if c == '\r' then "\\r"
  else if c == '\t' then "\\t"
  else if c == '\\' then "\\\\"
  else if c == '\"' then "\\\""
  else if c == '?' then "\\?"
  else if c.toNat <= 31 then
    let code := c.toNat
    "\\" ++ String.singleton (code / 64).digitChar ++
      String.singleton ((code / 8) % 8).digitChar ++ String.singleton (code % 8).digitChar
  else
    String.singleton c

private theorem toList_escape (c : Char) : (escape c).toList = escapeChars c := by
  unfold escape escapeChars
  repeat' split
  all_goals simp

/-- **String literals as characters (all strings).** -/
theorem toList_quoteString (value : String) :
    (quoteString value).toList = quoteChars value.toList := by
  have unfolded : quoteString value =
      value.toList.foldl (fun quoted c => quoted ++ escape c) "\"" ++ "\"" := by
    rw [quoteString, String.foldl_eq_foldl_toList]
    rfl
  have fold : ∀ (l : List Char) (acc : String),
      (l.foldl (fun quoted c => quoted ++ escape c) acc).toList =
        acc.toList ++ l.flatMap escapeChars := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih => intro acc; simp [ih, String.toList_append, toList_escape]
  rw [unfolded, String.toList_append, fold]
  simp [quoteChars]

mutual

/-- The characters of `Expr.render expression`. -/
def Expr.renderChars : Expr → List Char
  | .local name _ | .global name _ => name.toList
  | .integer value suffix _ => Nat.toDigits 10 value ++ suffix.renderChars
  | .string value _ => quoteChars value.toList
  | .call function arguments _ =>
      function.renderChars ++ '(' :: (chars% ", ").intercalate (Expr.mapChars arguments) ++ [')']
  | .cast type value => '(' :: type.renderChars ++ ')' :: value.renderChars
  | .addressOf value _ => '&' :: value.renderChars
  | .unary operation value _ => operation.renderChars ++ value.renderChars
  | .binary operation left right _ =>
      left.renderChars ++ ' ' :: operation.renderChars ++ ' ' :: right.renderChars
  | .binaryCompact operation left right _ =>
      left.renderChars ++ operation.renderChars ++ right.renderChars
  | .sizeOf measured _ => chars% "sizeof(" ++ measured.renderChars ++ [')']
  | .subscript array index _ => array.renderChars ++ '[' :: index.renderChars ++ [']']
  | .parenthesized value => '(' :: value.renderChars ++ [')']
  termination_by structural expression => expression

/-- `Expr.renderChars` of each expression of a list. -/
def Expr.mapChars : List Expr → List (List Char)
  | [] => []
  | expression :: expressions => expression.renderChars :: Expr.mapChars expressions
  termination_by structural expressions => expressions

end

mutual

theorem Expr.toList_render : ∀ expression : Expr, expression.render.toList = expression.renderChars
  | .local name _ | .global name _ => by simp [Expr.render, Expr.renderChars]
  | .integer value suffix _ => by
      simp [Expr.render, Expr.renderChars, String.toList_append,
        IntegerSuffix.toList_render]
  | .string value _ => by simp [Expr.render, Expr.renderChars, toList_quoteString]
  | .call function arguments _ => by
      simp [Expr.render, Expr.renderChars, String.toList_append, Expr.toList_render function,
        String.toList_intercalate, ← Expr.mapChars_eq arguments]
  | .cast type value => by
      simp [Expr.render, Expr.renderChars, String.toList_append, CType.toList_render,
        Expr.toList_render value]
  | .addressOf value _ => by
      simp [Expr.render, Expr.renderChars, String.toList_append, Expr.toList_render value]
  | .unary operation value _ => by
      simp [Expr.render, Expr.renderChars, String.toList_append, UnaryOperation.toList_render,
        Expr.toList_render value]
  | .binary operation left right _ => by
      simp [Expr.render, Expr.renderChars, String.toList_append, BinaryOperation.toList_render,
        Expr.toList_render left, Expr.toList_render right]
  | .binaryCompact operation left right _ => by
      simp [Expr.render, Expr.renderChars, String.toList_append, BinaryOperation.toList_render,
        Expr.toList_render left, Expr.toList_render right]
  | .sizeOf measured _ => by
      simp [Expr.render, Expr.renderChars, String.toList_append, CType.toList_render]
  | .subscript array index _ => by
      simp [Expr.render, Expr.renderChars, String.toList_append, Expr.toList_render array,
        Expr.toList_render index]
  | .parenthesized value => by
      simp [Expr.render, Expr.renderChars, String.toList_append, Expr.toList_render value]
  termination_by structural expression => expression

theorem Expr.mapChars_eq :
    ∀ expressions : List Expr,
      (expressions.map Expr.render).map String.toList = Expr.mapChars expressions
  | [] => rfl
  | expression :: expressions => by
      simp only [List.map, Expr.mapChars, Expr.toList_render expression,
        Expr.mapChars_eq expressions]
  termination_by structural expressions => expressions

end

mutual

/-- The characters of `Initializer.render initializer`. -/
def Initializer.renderChars : Initializer → List Char
  | .expression value => value.renderChars
  | .list values => '{' :: (chars% ", ").intercalate (Initializer.mapChars values) ++ ['}']
  | .designated field value => '.' :: field.toList ++ chars% " = " ++ value.renderChars
  | .listWith .packed values => '{' :: [','].intercalate (Initializer.mapChars values) ++ ['}']
  | .listWith .padded values =>
      '{' :: (chars% ", ").intercalate (Initializer.mapChars values) ++ [' ', '}']
  termination_by structural initializer => initializer

/-- `Initializer.renderChars` of each initializer of a list. -/
def Initializer.mapChars : List Initializer → List (List Char)
  | [] => []
  | initializer :: initializers => initializer.renderChars :: Initializer.mapChars initializers
  termination_by structural initializers => initializers

end

mutual

theorem Initializer.toList_render :
    ∀ initializer : Initializer, initializer.render.toList = initializer.renderChars
  | .expression value => by simp [Initializer.render, Initializer.renderChars, Expr.toList_render]
  | .list values => by
      simp [Initializer.render, Initializer.renderChars, String.toList_append, String.toList_intercalate,
        ← Initializer.mapChars_eq values]
  | .designated field value => by
      simp [Initializer.render, Initializer.renderChars, String.toList_append,
        Initializer.toList_render value]
  | .listWith .packed values => by
      simp [Initializer.render, Initializer.renderChars, String.toList_append, String.toList_intercalate,
        ← Initializer.mapChars_eq values]
  | .listWith .padded values => by
      simp [Initializer.render, Initializer.renderChars, String.toList_append, String.toList_intercalate,
        ← Initializer.mapChars_eq values]
  termination_by structural initializer => initializer

theorem Initializer.mapChars_eq :
    ∀ initializers : List Initializer,
      (initializers.map Initializer.render).map String.toList = Initializer.mapChars initializers
  | [] => rfl
  | initializer :: initializers => by
      simp only [List.map, Initializer.mapChars, Initializer.toList_render initializer,
        Initializer.mapChars_eq initializers]
  termination_by structural initializers => initializers

end

/-! ## Statements -/

/-- The characters of `StorageClass.render`. -/
def StorageClass.renderChars : StorageClass → List Char
  | .automatic => []
  | .static => chars% "static "
  | .extern => chars% "extern "

theorem StorageClass.toList_render (storage : StorageClass) :
    storage.render.toList = storage.renderChars := by
  cases storage <;> simp [StorageClass.render, StorageClass.renderChars]

/-- The declaration `(type, name)` that a code block folds into its declaration prefix if
`statement` is `.declare .automatic type name none`. -/
def Statement.declared? : Statement → Option (CType × String)
  | .declare .automatic type name none => some (type, name)
  | _ => none

/-- The declarations at the start of a code block's body that its renderer folds into the
declaration prefix, and the statements after them. -/
def Statement.codeSplit : List Statement → List (CType × String) × List Statement
  | [] => ([], [])
  | statement :: rest =>
      match statement.declared? with
      | some declaration => ((declaration :: (codeSplit rest).1), (codeSplit rest).2)
      | none => ([], statement :: rest)

/-- Every body is its declaration prefix (`codeSplit`) followed by a rest that does not start with
another such declaration (all bodies). -/
theorem Statement.codeSplit_spec (body : List Statement) :
    Statement.codeDeclarations (Statement.codeSplit body).1 ++ (Statement.codeSplit body).2 =
        body ∧ Statement.noCodeDeclarationPrefix (Statement.codeSplit body).2 := by
  induction body with
  | nil => simp [Statement.codeSplit, Statement.codeDeclarations, Statement.noCodeDeclarationPrefix]
  | cons statement rest ih =>
      cases statement
      case declare storage type name initializer =>
        cases storage <;> cases initializer <;>
          simp_all [Statement.codeSplit, Statement.declared?, Statement.codeDeclarations,
            Statement.noCodeDeclarationPrefix]
      all_goals simp [Statement.codeSplit, Statement.declared?, Statement.codeDeclarations,
        Statement.noCodeDeclarationPrefix]

/-- The characters of the declaration that `Statement.render` prints for
`.declare storage type name initializer`, without the newline. -/
def Statement.declarationChars (storage : StorageClass) (type : CType) (name : String)
    (initializer : Option Initializer) : List Char :=
  storage.renderChars ++ type.renderDeclarationChars name ++
    match initializer with
    | none => [';']
    | some value => chars% " = " ++ value.renderChars ++ [';']

mutual

/-- The characters of `Statement.render statement`. -/
def Statement.renderChars : Statement → List Char
  | .skip => [';', '\n']
  | .expression value => value.renderChars ++ [';', '\n']
  | .assign left right => left.renderChars ++ chars% " = " ++ right.renderChars ++ [';', '\n']
  | .declare storage type name initializer =>
      Statement.declarationChars storage type name initializer ++ ['\n']
  | .block body => '{' :: '\n' :: Statement.renderAllChars body ++ ['}', '\n']
  | .codeBlock body =>
      let parts := Statement.codeChars body
      '{' :: '\n' :: parts.1 ++ (if parts.1.isEmpty then [] else ['\n']) ++ parts.2 ++ ['}', '\n']
  | .sequence body => Statement.renderAllChars body
  | .ifThenElse .compact condition thenBranch elseBranch =>
      chars% "if(" ++ condition.renderChars ++ ')' :: thenBranch.renderChars ++ chars% "else" ++
        elseBranch.renderChars
  | .ifThenElse .code condition thenBranch elseBranch =>
      chars% "if (" ++ condition.renderChars ++ ')' :: '\n' :: thenBranch.renderChars ++
        chars% "else\n" ++ elseBranch.renderChars
  | .switch discriminant arms =>
      chars% "switch(" ++ discriminant.renderChars ++ chars% ")\n{\n" ++
        Statement.renderArmsChars arms ++ ['}', '\n']
  | .whileLoop condition body => chars% "while (" ++ condition.renderChars ++ ')' :: body.renderChars
  | .return none => chars% "return;\n"
  | .return (some value) => chars% "return " ++ value.renderChars ++ [';', '\n']
  | .goto target => chars% "goto " ++ target.toList ++ [';', '\n']
  | .label name body => name.toList ++ ':' :: '\n' :: Statement.renderAllChars body
  termination_by structural statement => statement

/-- The characters of `Statement.renderAll statements`. -/
def Statement.renderAllChars : List Statement → List Char
  | [] => []
  | statement :: statements => statement.renderChars ++ Statement.renderAllChars statements
  termination_by structural statements => statements

/-- The characters of `Statement.renderArms arms`. -/
def Statement.renderArmsChars : List (Option Nat × List Statement) → List Char
  | [] => []
  | (some value, body) :: arms =>
      chars% "case " ++ Nat.toDigits 10 value ++ ':' :: '\n' :: Statement.renderAllChars body ++
        Statement.renderArmsChars arms
  | (none, body) :: arms =>
      chars% "default: \n" ++ Statement.renderAllChars body ++ Statement.renderArmsChars arms
  termination_by structural arms => arms

/-- The characters of the declaration prefix of a code block with body `body` and those of the
statements after it (`Statement.codeSplit`, `Statement.renderCodeDeclarationList`). -/
def Statement.codeChars : List Statement → List Char × List Char
  | [] => ([], [])
  | statement :: rest =>
      match statement.declared? with
      | some (type, name) =>
          (type.renderDeclarationChars name ++ [';', ' '] ++ (Statement.codeChars rest).1,
            (Statement.codeChars rest).2)
      | none => ([], statement.renderChars ++ Statement.renderAllChars rest)
  termination_by structural body => body

end

theorem Statement.toList_renderCodeDeclarationList (declarations : List (CType × String)) :
    (Statement.renderCodeDeclarationList declarations).toList =
      (declarations.map fun (type, name) => type.renderDeclarationChars name ++ [';', ' ']).flatten := by
  induction declarations with
  | nil => simp [Statement.renderCodeDeclarationList]
  | cons declaration declarations ih =>
      simp [Statement.renderCodeDeclarationList, ih, CType.toList_renderDeclaration]

mutual

theorem Statement.toList_render :
    ∀ statement : Statement, statement.render.toList = statement.renderChars
  | .skip => by simp [Statement.render, Statement.renderChars]
  | .expression value => by simp [Statement.render, Statement.renderChars, Expr.toList_render]
  | .assign left right => by simp [Statement.render, Statement.renderChars, Expr.toList_render]
  | .declare storage type name initializer => by
      cases initializer <;>
        simp [Statement.renderChars, Statement.declarationChars, StorageClass.toList_render,
          CType.toList_renderDeclaration, Initializer.toList_render]
  | .block body => by
      simp [Statement.render, Statement.renderChars, Statement.toList_renderAll body]
  | .codeBlock body => by
      obtain ⟨split, rest⟩ := Statement.codeSplit_spec body
      have rendered :=
        Statement.codeBlock_codeDeclarations_render (Statement.codeSplit body).1 _ rest
      rw [split] at rendered
      rw [rendered, Statement.renderChars, Statement.codeChars_eq body]
      cases h : (Statement.codeSplit body).1 <;>
        simp [Statement.toList_renderCodeDeclarationList, Statement.renderCodeDeclarationList]
  | .sequence body => by
      simp [Statement.render, Statement.renderChars, Statement.toList_renderAll body]
  | .ifThenElse .compact condition thenBranch elseBranch => by
      simp [Statement.render, Statement.renderChars, Expr.toList_render,
        Statement.toList_render thenBranch, Statement.toList_render elseBranch]
  | .ifThenElse .code condition thenBranch elseBranch => by
      simp [Statement.render, Statement.renderChars, Expr.toList_render,
        Statement.toList_render thenBranch, Statement.toList_render elseBranch]
  | .switch discriminant arms => by
      simp [Statement.render, Statement.renderChars, Expr.toList_render,
        Statement.toList_renderArms arms]
  | .whileLoop condition body => by
      simp [Statement.render, Statement.renderChars, Expr.toList_render,
        Statement.toList_render body]
  | .return none => by simp [Statement.render, Statement.renderChars]
  | .return (some value) => by simp [Statement.render, Statement.renderChars, Expr.toList_render]
  | .goto target => by simp [Statement.render, Statement.renderChars]
  | .label name body => by
      simp [Statement.render, Statement.renderChars, Statement.toList_renderAll body]
  termination_by structural statement => statement

theorem Statement.toList_renderAll :
    ∀ statements : List Statement,
      (Statement.renderAll statements).toList = Statement.renderAllChars statements
  | [] => by simp [Statement.renderAll, Statement.renderAllChars]
  | statement :: statements => by
      simp [Statement.renderAll, Statement.renderAllChars, Statement.toList_render statement,
        Statement.toList_renderAll statements]
  termination_by structural statements => statements

theorem Statement.toList_renderArms :
    ∀ arms : List (Option Nat × List Statement),
      (Statement.renderArms arms).toList = Statement.renderArmsChars arms
  | [] => by simp [Statement.renderArms, Statement.renderArmsChars]
  | (some value, body) :: arms => by
      simp [Statement.renderArms, Statement.renderArmsChars, Statement.toList_renderAll body,
        Statement.toList_renderArms arms]
  | (none, body) :: arms => by
      simp [Statement.renderArms, Statement.renderArmsChars, Statement.toList_renderAll body,
        Statement.toList_renderArms arms]
  termination_by structural arms => arms

theorem Statement.codeChars_eq :
    ∀ body : List Statement, Statement.codeChars body =
      ((Statement.renderCodeDeclarationList (Statement.codeSplit body).1).toList,
        (Statement.renderAll (Statement.codeSplit body).2).toList)
  | [] => by
      simp [Statement.codeChars, Statement.codeSplit, Statement.renderCodeDeclarationList,
        Statement.renderAll]
  | statement :: rest => by
      cases h : statement.declared? with
      | none =>
          simp [Statement.codeChars, Statement.codeSplit, h, Statement.renderCodeDeclarationList,
            Statement.renderAll, Statement.toList_render statement, Statement.toList_renderAll rest]
      | some declaration =>
          obtain ⟨type, name⟩ := declaration
          simp [Statement.codeChars, Statement.codeSplit, h, Statement.renderCodeDeclarationList,
            Statement.codeChars_eq rest, CType.toList_renderDeclaration]
  termination_by structural body => body

end

/-! ## Statements in front of a list

In `Statement.renderChars` the characters of a statement nested `n` blocks deep pass through about
`n` appends, so the kernel's cost of a text grows with its characters times its depth. The
functions below give the same lists (`Statement.renderOnto_eq` and the others) in front of a given
list, so that each character is built once. -/

mutual

/-- `Statement.renderOnto statement rest` is `statement.renderChars ++ rest`
(`Statement.renderOnto_eq`), built in front of `rest`. -/
def Statement.renderOnto : Statement → List Char → List Char
  | .skip, rest => ';' :: '\n' :: rest
  | .expression value, rest => value.renderChars ++ ';' :: '\n' :: rest
  | .assign left right, rest =>
      left.renderChars ++ chars% " = " ++ right.renderChars ++ ';' :: '\n' :: rest
  | .declare storage type name initializer, rest =>
      Statement.declarationChars storage type name initializer ++ '\n' :: rest
  | .block body, rest => '{' :: '\n' :: Statement.renderAllOnto body ('}' :: '\n' :: rest)
  | .codeBlock body, rest => '{' :: '\n' :: Statement.codeOnto false body ('}' :: '\n' :: rest)
  | .sequence body, rest => Statement.renderAllOnto body rest
  | .ifThenElse .compact condition thenBranch elseBranch, rest =>
      chars% "if(" ++ condition.renderChars ++ ')' ::
        Statement.renderOnto thenBranch (chars% "else" ++ Statement.renderOnto elseBranch rest)
  | .ifThenElse .code condition thenBranch elseBranch, rest =>
      chars% "if (" ++ condition.renderChars ++ ')' :: '\n' ::
        Statement.renderOnto thenBranch (chars% "else\n" ++ Statement.renderOnto elseBranch rest)
  | .switch discriminant arms, rest =>
      chars% "switch(" ++ discriminant.renderChars ++ chars% ")\n{\n" ++
        Statement.renderArmsOnto arms ('}' :: '\n' :: rest)
  | .whileLoop condition body, rest =>
      chars% "while (" ++ condition.renderChars ++ ')' :: Statement.renderOnto body rest
  | .return none, rest => chars% "return;\n" ++ rest
  | .return (some value), rest => chars% "return " ++ value.renderChars ++ ';' :: '\n' :: rest
  | .goto target, rest => chars% "goto " ++ target.toList ++ ';' :: '\n' :: rest
  | .label name body, rest => name.toList ++ ':' :: '\n' :: Statement.renderAllOnto body rest
  termination_by structural statement _ => statement

/-- `Statement.renderAllOnto statements rest` is `Statement.renderAllChars statements ++ rest`. -/
def Statement.renderAllOnto : List Statement → List Char → List Char
  | [], rest => rest
  | statement :: statements, rest =>
      Statement.renderOnto statement (Statement.renderAllOnto statements rest)
  termination_by structural statements _ => statements

/-- `Statement.renderArmsOnto arms rest` is `Statement.renderArmsChars arms ++ rest`. -/
def Statement.renderArmsOnto : List (Option Nat × List Statement) → List Char → List Char
  | [], rest => rest
  | (some value, body) :: arms, rest =>
      chars% "case " ++ Nat.toDigits 10 value ++ ':' :: '\n' ::
        Statement.renderAllOnto body (Statement.renderArmsOnto arms rest)
  | (none, body) :: arms, rest =>
      chars% "default: \n" ++ Statement.renderAllOnto body (Statement.renderArmsOnto arms rest)
  termination_by structural arms _ => arms

/-- The characters of the body `body` of a code block in front of `rest`: its declaration prefix,
a line break when the prefix is not empty or `started` (a declaration came before), and the
statements after the prefix (`Statement.codeOnto_eq`). -/
def Statement.codeOnto : Bool → List Statement → List Char → List Char
  | started, [], rest => if started then '\n' :: rest else rest
  | started, statement :: statements, rest =>
      match statement.declared? with
      | some (type, name) =>
          type.renderDeclarationChars name ++ ';' :: ' ' :: Statement.codeOnto true statements rest
      | none =>
          (if started then ['\n'] else []) ++
            Statement.renderOnto statement (Statement.renderAllOnto statements rest)
  termination_by structural _ body _ => body

end

mutual

theorem Statement.renderOnto_eq :
    ∀ (statement : Statement) (rest : List Char),
      Statement.renderOnto statement rest = statement.renderChars ++ rest
  | .skip, rest => by simp [Statement.renderOnto, Statement.renderChars]
  | .expression value, rest => by simp [Statement.renderOnto, Statement.renderChars]
  | .assign left right, rest => by simp [Statement.renderOnto, Statement.renderChars]
  | .declare storage type name initializer, rest => by
      simp [Statement.renderOnto, Statement.renderChars]
  | .block body, rest => by
      simp [Statement.renderOnto, Statement.renderChars, Statement.renderAllOnto_eq body]
  | .codeBlock body, rest => by
      simp only [Statement.renderOnto, Statement.renderChars, Statement.codeOnto_eq false body]
      generalize Statement.codeChars body = parts
      obtain ⟨declarations, code⟩ := parts
      cases declarations <;> simp
  | .sequence body, rest => by
      simp [Statement.renderOnto, Statement.renderChars, Statement.renderAllOnto_eq body]
  | .ifThenElse .compact condition thenBranch elseBranch, rest => by
      simp [Statement.renderOnto, Statement.renderChars, Statement.renderOnto_eq thenBranch,
        Statement.renderOnto_eq elseBranch]
  | .ifThenElse .code condition thenBranch elseBranch, rest => by
      simp [Statement.renderOnto, Statement.renderChars, Statement.renderOnto_eq thenBranch,
        Statement.renderOnto_eq elseBranch]
  | .switch discriminant arms, rest => by
      simp [Statement.renderOnto, Statement.renderChars, Statement.renderArmsOnto_eq arms]
  | .whileLoop condition body, rest => by
      simp [Statement.renderOnto, Statement.renderChars, Statement.renderOnto_eq body]
  | .return none, rest => by simp [Statement.renderOnto, Statement.renderChars]
  | .return (some value), rest => by simp [Statement.renderOnto, Statement.renderChars]
  | .goto target, rest => by simp [Statement.renderOnto, Statement.renderChars]
  | .label name body, rest => by
      simp [Statement.renderOnto, Statement.renderChars, Statement.renderAllOnto_eq body]
  termination_by structural statement _ => statement

theorem Statement.renderAllOnto_eq :
    ∀ (statements : List Statement) (rest : List Char),
      Statement.renderAllOnto statements rest = Statement.renderAllChars statements ++ rest
  | [], rest => by simp [Statement.renderAllOnto, Statement.renderAllChars]
  | statement :: statements, rest => by
      simp [Statement.renderAllOnto, Statement.renderAllChars, Statement.renderOnto_eq statement,
        Statement.renderAllOnto_eq statements]
  termination_by structural statements _ => statements

theorem Statement.renderArmsOnto_eq :
    ∀ (arms : List (Option Nat × List Statement)) (rest : List Char),
      Statement.renderArmsOnto arms rest = Statement.renderArmsChars arms ++ rest
  | [], rest => by simp [Statement.renderArmsOnto, Statement.renderArmsChars]
  | (some value, body) :: arms, rest => by
      simp [Statement.renderArmsOnto, Statement.renderArmsChars, Statement.renderAllOnto_eq body,
        Statement.renderArmsOnto_eq arms]
  | (none, body) :: arms, rest => by
      simp [Statement.renderArmsOnto, Statement.renderArmsChars, Statement.renderAllOnto_eq body,
        Statement.renderArmsOnto_eq arms]
  termination_by structural arms _ => arms

theorem Statement.codeOnto_eq :
    ∀ (started : Bool) (body : List Statement) (rest : List Char),
      Statement.codeOnto started body rest =
        (Statement.codeChars body).1 ++
          (if started || !(Statement.codeChars body).1.isEmpty then ['\n'] else []) ++
          (Statement.codeChars body).2 ++ rest
  | started, [], rest => by cases started <;> simp [Statement.codeOnto, Statement.codeChars]
  | started, statement :: statements, rest => by
      cases h : statement.declared? with
      | none =>
          cases started <;>
            simp [Statement.codeOnto, Statement.codeChars, h, Statement.renderOnto_eq statement,
              Statement.renderAllOnto_eq statements]
      | some declaration =>
          obtain ⟨type, name⟩ := declaration
          simp [Statement.codeOnto, Statement.codeChars, h, Statement.codeOnto_eq true statements]
  termination_by structural _ body _ => body

end

/-! ## Translation units -/

/-- The characters of `Parameter.render parameter`. -/
def Parameter.renderChars (parameter : Parameter) : List Char :=
  match parameter.name with
  | some name => parameter.type.renderDeclarationChars name
  | none => parameter.type.renderChars

theorem Parameter.toList_render (parameter : Parameter) :
    parameter.render.toList = parameter.renderChars := by
  rcases parameter with ⟨type, _ | name⟩ <;>
    simp [Parameter.render, Parameter.renderChars, CType.toList_render,
      CType.toList_renderDeclaration]

/-- The characters of `renderParameters parameters emptyStyle`. -/
def renderParametersChars (parameters : List Parameter) (emptyStyle : EmptyParameterStyle) :
    List Char :=
  if parameters.isEmpty then
    match emptyStyle with
    | .void => chars% "void"
    | .unspecified => []
  else
    (chars% ", ").intercalate (parameters.map Parameter.renderChars)

theorem toList_renderParameters (parameters : List Parameter) (emptyStyle : EmptyParameterStyle) :
    (renderParameters parameters emptyStyle).toList =
      renderParametersChars parameters emptyStyle := by
  unfold renderParameters renderParametersChars
  split
  · cases emptyStyle <;> simp
  · simp [String.toList_intercalate, List.map_map, Function.comp_def, Parameter.toList_render]

/-- The characters of `Linkage.render`. -/
def Linkage.renderChars : Linkage → List Char
  | .plain => []
  | .fromHeader _ => []
  | .internal => chars% "static "
  | .exported => chars% "LEAN_EXPORT "
  | .external => chars% "extern "

theorem Linkage.toList_render (linkage : Linkage) : linkage.render.toList = linkage.renderChars := by
  cases linkage <;> simp [Linkage.render, Linkage.renderChars]

/-- The characters of `FunctionDeclaration.render declaration`. -/
def FunctionDeclaration.renderChars (declaration : FunctionDeclaration) : List Char :=
  declaration.linkage.renderChars ++ declaration.result.renderChars ++ ' ' ::
    declaration.name.toList ++ '(' ::
    renderParametersChars declaration.parameters declaration.emptyParameterStyle ++ chars% ");\n"

theorem FunctionDeclaration.toList_render (declaration : FunctionDeclaration) :
    declaration.render.toList = declaration.renderChars := by
  simp [FunctionDeclaration.render, FunctionDeclaration.renderChars, Linkage.toList_render,
    CType.toList_render, toList_renderParameters]

/-- The characters of `FunctionDefinition.render definition`. -/
def FunctionDefinition.renderChars (definition : FunctionDefinition) : List Char :=
  definition.linkage.renderChars ++ definition.result.renderChars ++ ' ' ::
    definition.name.toList ++ '(' ::
    renderParametersChars definition.parameters definition.emptyParameterStyle ++ chars% "){\n" ++
    Statement.renderAllOnto definition.body ['}', '\n']

theorem FunctionDefinition.toList_render (definition : FunctionDefinition) :
    definition.render.toList = definition.renderChars := by
  simp [FunctionDefinition.render, FunctionDefinition.renderChars, Linkage.toList_render,
    CType.toList_render, toList_renderParameters, Statement.toList_renderAll,
    Statement.renderAllOnto_eq]

/-- The characters of `GlobalDefinition.render definition`. -/
def GlobalDefinition.renderChars (definition : GlobalDefinition) : List Char :=
  definition.linkage.renderChars ++ (if definition.const then chars% "const " else []) ++
    definition.type.renderDeclarationChars definition.name ++
    match definition.initializer with
    | none => [';', '\n']
    | some initializer => chars% " = " ++ initializer.renderChars ++ [';', '\n']

theorem GlobalDefinition.toList_render (definition : GlobalDefinition) :
    definition.render.toList = definition.renderChars := by
  rcases definition with ⟨linkage, const, type, name, _ | initializer⟩ <;> cases const <;>
    simp [GlobalDefinition.render, GlobalDefinition.renderChars, Linkage.toList_render,
      CType.toList_renderDeclaration, Initializer.toList_render]

mutual

/-- The characters of `ExternalItem.render item`. -/
def ExternalItem.renderChars : ExternalItem → List Char
  | .include header => chars% "#include <" ++ header.toList ++ ['>', '\n']
  | .conditional condition thenItems elseItems =>
      chars% "#if " ++ condition.toList ++ '\n' :: ExternalItem.renderAllChars thenItems ++
        (if elseItems.isEmpty then [] else chars% "#else\n" ++ ExternalItem.renderAllChars elseItems) ++
        chars% "#endif\n"
  | .pragma body => chars% "#pragma " ++ body.toList ++ ['\n']
  | .functionDeclaration declaration => declaration.renderChars
  | .functionDefinition definition => definition.renderChars
  | .globalDefinition definition => definition.renderChars
  termination_by structural item => item

/-- The characters of `ExternalItem.renderAll items`. -/
def ExternalItem.renderAllChars : List ExternalItem → List Char
  | [] => []
  | item :: items => item.renderChars ++ ExternalItem.renderAllChars items
  termination_by structural items => items

end

mutual

theorem ExternalItem.toList_render : ∀ item : ExternalItem, item.render.toList = item.renderChars
  | .include header => by simp [ExternalItem.render, ExternalItem.renderChars]
  | .conditional condition thenItems elseItems => by
      cases elseItems <;>
        simp [ExternalItem.render, ExternalItem.renderChars,
          ExternalItem.toList_renderAll thenItems, ExternalItem.toList_renderAll]
  | .pragma body => by simp [ExternalItem.render, ExternalItem.renderChars]
  | .functionDeclaration declaration => by
      simp [ExternalItem.render, ExternalItem.renderChars, FunctionDeclaration.toList_render]
  | .functionDefinition definition => by
      simp [ExternalItem.render, ExternalItem.renderChars, FunctionDefinition.toList_render]
  | .globalDefinition definition => by
      simp [ExternalItem.render, ExternalItem.renderChars, GlobalDefinition.toList_render]
  termination_by structural item => item

theorem ExternalItem.toList_renderAll :
    ∀ items : List ExternalItem,
      (ExternalItem.renderAll items).toList = ExternalItem.renderAllChars items
  | [] => by simp [ExternalItem.renderAll, ExternalItem.renderAllChars]
  | item :: items => by
      simp [ExternalItem.renderAll, ExternalItem.renderAllChars, ExternalItem.toList_render item,
        ExternalItem.toList_renderAll items]
  termination_by structural items => items

end

/-- The characters of `TranslationUnit.render unit`. -/
def TranslationUnit.renderChars (unit : TranslationUnit) : List Char :=
  ExternalItem.renderAllChars unit.items

/-- **The text of a translation unit as characters (every unit).** The characters of the C text
that `TranslationUnit.render` prints for `unit` are `unit.renderChars`. -/
theorem TranslationUnit.toList_render (unit : TranslationUnit) :
    unit.render.toList = unit.renderChars :=
  ExternalItem.toList_renderAll unit.items

/-- info: 'CertiLean.EmitC.Surface.TranslationUnit.toList_render' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TranslationUnit.toList_render

end CertiLean.EmitC.Surface
