/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.Surface

/-!
# The C functions a typed translation unit calls

`TranslationUnit.calledFunctions` lists the functions that the typed C of a translation unit calls
by name (an `Expr.call` of an `Expr.global`), each once, in the order of their first call, through
every expression, statement, initializer, function body and global initializer.
`TranslationUnit.undeclaredCalls` leaves out the functions the unit defines or declares: in a
function section of the emitter, which declares the functions of other modules and the external
functions it calls, these are the functions of `lean.h` that the C calls, such as
`lean_alloc_ctor` and `lean_ctor_set` for a constructor, whether or not a Lean declaration with
`@[extern]` stands for them.
-/

@[expose] public section

namespace CertiLean.EmitC.Surface

/-- `calls` and then `name`, unless `calls` has it. -/
def pushCalled (calls : Array String) (name : String) : Array String :=
  if calls.contains name then calls else calls.push name

/-- `calls` and then the functions `expression` calls by name. -/
partial def Expr.calledFunctions (calls : Array String) : Expr → Array String
  | .call (.global name _) arguments _ =>
      arguments.foldl Expr.calledFunctions (pushCalled calls name)
  | .call function arguments _ =>
      arguments.foldl Expr.calledFunctions (function.calledFunctions calls)
  | .cast _ value | .addressOf value _ | .unary _ value _ | .parenthesized value =>
      value.calledFunctions calls
  | .binary _ left right _ | .binaryCompact _ left right _ | .subscript left right _ =>
      right.calledFunctions (left.calledFunctions calls)
  | .local .. | .global .. | .integer .. | .string .. | .sizeOf .. => calls

/-- `calls` and then the functions `initializer` calls by name. -/
partial def Initializer.calledFunctions (calls : Array String) : Initializer → Array String
  | .expression value => value.calledFunctions calls
  | .list values | .listWith _ values => values.foldl Initializer.calledFunctions calls
  | .designated _ value => value.calledFunctions calls

/-- `calls` and then the functions `statement` calls by name. -/
partial def Statement.calledFunctions (calls : Array String) : Statement → Array String
  | .skip | .goto _ | .return none | .declare _ _ _ none => calls
  | .expression value | .return (some value) => value.calledFunctions calls
  | .assign left right => right.calledFunctions (left.calledFunctions calls)
  | .declare _ _ _ (some initializer) => initializer.calledFunctions calls
  | .block body | .codeBlock body | .sequence body | .label _ body =>
      body.foldl Statement.calledFunctions calls
  | .ifThenElse _ condition thenBranch elseBranch =>
      elseBranch.calledFunctions (thenBranch.calledFunctions (condition.calledFunctions calls))
  | .switch discriminant arms =>
      arms.foldl (fun calls arm => arm.2.foldl Statement.calledFunctions calls)
        (discriminant.calledFunctions calls)
  | .whileLoop condition body => body.calledFunctions (condition.calledFunctions calls)

/-- `calls` and then the functions `item` calls by name. -/
partial def ExternalItem.calledFunctions (calls : Array String) : ExternalItem → Array String
  | .include _ | .pragma _ | .functionDeclaration _ => calls
  | .conditional _ thenItems elseItems =>
      elseItems.foldl ExternalItem.calledFunctions
        (thenItems.foldl ExternalItem.calledFunctions calls)
  | .functionDefinition definition => definition.body.foldl Statement.calledFunctions calls
  | .globalDefinition definition =>
      match definition.initializer with
      | some initializer => initializer.calledFunctions calls
      | none => calls

/-- `names` and then the names of the functions `item` defines or declares. -/
partial def ExternalItem.declaredFunctions (names : Array String) : ExternalItem → Array String
  | .conditional _ thenItems elseItems =>
      elseItems.foldl ExternalItem.declaredFunctions
        (thenItems.foldl ExternalItem.declaredFunctions names)
  | .functionDefinition definition => names.push definition.name
  | .functionDeclaration declaration => names.push declaration.name
  | .include _ | .pragma _ | .globalDefinition _ => names

/-- The functions `unit` calls by name, each once, in the order of their first call. -/
def TranslationUnit.calledFunctions (unit : TranslationUnit) : Array String :=
  unit.items.foldl ExternalItem.calledFunctions #[]

/-- The functions `unit` calls by name and neither defines nor declares, in the order of their
first call. -/
def TranslationUnit.undeclaredCalls (unit : TranslationUnit) : Array String :=
  let functions := unit.items.foldl ExternalItem.declaredFunctions #[]
  unit.calledFunctions.filter (!functions.contains ·)

end CertiLean.EmitC.Surface
