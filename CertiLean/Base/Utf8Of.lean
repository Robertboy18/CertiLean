/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import Lean.Elab.SyntheticMVars
public meta import Lean.Meta.Eval

public import CertiLean.Base.Utf8
public import Lean.Elab.SyntheticMVars
public import Lean.Meta.Eval

/-!
# The UTF-8 bytes of a closed list of strings

`utf8_bytes_of% e`, for a closed term `e : List String`, is the list of the UTF-8 bytes of the strings of `e`: the
elaborator evaluates `e` by the interpreter and elaborates `[utf8_bytes% "s₁", …, utf8_bytes% "sₙ"]`, so the term is a
list of list literals of `UInt8` numerals, and `e.map Utf8.bytes` is that list by evaluation (`decide`). A table of
strings, such as the symbols of `EmitC.UIntHeaderClight.definitions`, is so encoded once, when the term is
elaborated, and a selection from the table by bytes (`Utf8.selectByBytes`) encodes only the strings it compares with
the table when it is evaluated.
-/

@[expose] public section

namespace CertiLean.EmitC.Utf8

open Lean Elab Term Meta

/-- `utf8_bytes_of% e` is the list of the UTF-8 bytes of the strings of the closed term `e : List String`, as the list
of the list literals `utf8_bytes% "s"` of its strings, which the elaborator computes by evaluating `e`. -/
elab "utf8_bytes_of% " e:term:max : term => do
  let type := mkApp (mkConst ``List [.zero]) (mkConst ``String)
  let term ← elabTermEnsuringType e type
  synthesizeSyntheticMVarsNoPostponing
  let term ← instantiateMVars term
  if term.hasMVar || term.hasFVar then
    throwError "utf8_bytes_of%: the term is not closed{indentExpr term}"
  let strings ← unsafe evalExpr (List String) type term
  let literals ← strings.mapM fun string => `(utf8_bytes% $(Syntax.mkStrLit string))
  elabTerm (← `([$(literals.toArray),*]))
    (some (mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8))))

end CertiLean.EmitC.Utf8
