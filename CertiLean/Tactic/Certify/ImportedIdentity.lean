/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import Lean.Compiler.IR.Basic
public import Lean.Compiler.LCNF.Types

/-!
# Comparing imported declarations with their elaborated source

The comparisons that `recordImportedFrom` makes between the build of an imported module and its
source elaborated again: `difference?` gives the first name at which two lookups disagree,
`sameCode` compares two IR declarations up to the renaming of parameters (`IR.FnBody.alphaEqv`),
`codeDifference?` applies it at names and their `_boxed` variants, and `kernelDeclaration?` gives
the kernel type and value of a declaration.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.Imported

open Lean

/-- The first of `names` at which the lookups `found` and `stored` disagree: one of them finds a
value and the other does not, or both find values that `same` does not identify; `none` when they
agree at every name. -/
def difference? {α : Type} (same : α → α → Bool) (names : Array Name)
    (found stored : Name → Option α) : Option Name :=
  names.find? fun n => match found n, stored n with
    | some a, some b => !same a b
    | none, none => false
    | _, _ => true

/-- Whether two IR declarations are the same compiled code: the same name and result type,
parameter types and borrow annotations. Definitions must have equal `IR.DeclInfo.sorryDep?`
fields and alpha-equivalent bodies after renaming parameters; externs must have equal
implementations. -/
def sameCode : IR.Decl → IR.Decl → Bool
  | .fdecl f xs t b i, .fdecl g ys u c j =>
    f == g && t == u && i.sorryDep? == j.sorryDep? &&
      (IR.addParamsRename ∅ xs ys).any (IR.FnBody.alphaEqv · b c)
  | .extern f xs t e, .extern g ys u d =>
    f == g && t == u && e == d && (IR.addParamsRename ∅ xs ys).isSome
  | .extern .., .fdecl .. | .fdecl .., .extern .. => false

/-- The first of `names` and their boxed variants `n._boxed` whose compiled code differs between
the IR lookups `found` and `stored` (`sameCode`), or that only one of them finds; `none` when they
agree at all of them. -/
def codeDifference? (names : Array Name) (found stored : Name → Option IR.Decl) : Option Name :=
  difference? sameCode (names.flatMap fun n => #[n, Compiler.LCNF.mkBoxedName n]) found stored

/-- The kernel type and value (opaque values included) of the declaration `n` of `env`; `none`
when `env` has no declaration `n`. `Environment.find?` does not see a constant that Lean added on
demand while it elaborated the module, such as the splitter of a `match`; the kernel environment has it. -/
def kernelDeclaration? (env : Environment) (n : Name) : Option (Expr × Option Expr) :=
  (env.find? n <|> env.toKernelEnv.find? n).map fun c => (c.type, c.value? (allowOpaque := true))

end CertiLean.Tactic.Certify.Imported
