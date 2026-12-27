/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import Lean.Elab.Tactic.BuiltinTactic

public import Lean.Elab.Tactic.BuiltinTactic

/-!
# Selecting the entries of a list literal by position

`entries_except% marks entries`, for a closed term `marks : List Bool` and a term `entries : List α` that reduces to
a list literal (it may mention local variables), is the list literal of the entries of `entries` whose mark, at the
same position of `marks`, is `false`. The elaborator evaluates `marks` by the interpreter and reduces `entries` to its
cons cells (`whnf`), and it fails unless `marks` has one mark per entry. A selection that would compare the entries,
such as a filter by a test of their names, is so computed once, when the term is elaborated: evaluating the result
unfolds the kept entries only, as they occur in `entries`, and decides nothing. The equation with the filter it
replaces is a separate theorem, proved by `rfl`.

`entries% entries` is the list literal of all the entries of `entries`, each in literal form: an
entry whose type is a structure is reduced to its constructor (`whnf`), and each field of it that is
closed and of type `String` or `Nat` is replaced by the literal of its value (the interpreter
evaluates it), each field that is a list reducing to cons cells by their list literal; other fields,
such as terms of a local variable, are kept. A table computed by a formula (a name built by `++` and
`toString` from a position) is so a literal whose names are literals: evaluating it builds no
string, and its equation with the formula is a separate theorem, proved by `rfl`.

`mem_by_index` closes a goal `a ∈ l` by `List.mem_of_getElem?` at the first index `i` at which the entry of `l` is `a`
(definitionally), with `l[i]? = some a` by `rfl`: the proof term reduces `l` up to its entry `i` and meets `a` there,
so for a list built by `entries_except%` the membership proof decides no test of the entries either.
-/

@[expose] public meta section

namespace CertiLean.Tactic.ListEntries

open Lean Elab Term Meta Tactic

/-- The numerals of `head`: every closed subterm of type `Nat` that `Meta.evalNat` evaluates (such as `2 + 1` from a
`List.range` map) as the numeral of its value. -/
def normalizeNumerals (head : Expr) : MetaM Expr :=
  Meta.transform head (post := fun subterm => do
    if subterm.hasFVar || subterm.hasMVar || subterm.isRawNatLit then return .continue
    unless ← isDefEq (← inferType subterm) (mkConst ``Nat) do return .continue
    match ← evalNat subterm with
    | some value => return .done (mkNatLit value)
    | none => return .continue)

/-- `entries_except% marks entries` is the list literal of the entries of `entries` (reduced to its cons cells) whose
mark in the closed list `marks` is `false`; `marks` has one mark per entry. -/
elab "entries_except% " marks:term:max entries:term:max : term => do
  let boolList := mkApp (mkConst ``List [.zero]) (mkConst ``Bool)
  let marksTerm ← elabTermEnsuringType marks boolList
  let entriesTerm ← elabTerm entries none
  synthesizeSyntheticMVarsNoPostponing
  let marksTerm ← instantiateMVars marksTerm
  let entriesTerm ← instantiateMVars entriesTerm
  if marksTerm.hasMVar || marksTerm.hasFVar then
    throwError "entries_except%: the marks are not closed{indentExpr marksTerm}"
  let marks ← unsafe evalExpr (List Bool) boolList marksTerm
  let .app (.const ``List [level]) elementType ← whnf (← inferType entriesTerm)
    | throwError "entries_except%: the entries are not a list{indentExpr entriesTerm}"
  let mut rest := entriesTerm
  let mut kept : Array Expr := #[]
  let mut index : Nat := 0
  repeat
    let cell ← whnf rest
    match cell.getAppFnArgs with
    | (``List.nil, _) => break
    | (``List.cons, #[_, head, tail]) =>
        unless marks[index]?.getD true do
          kept := kept.push (← normalizeNumerals head.headBeta)
        index := index + 1
        rest := tail
    | _ => throwError "entries_except%: entry {index} of the entries is not a cons cell{indentExpr cell}"
  unless index == marks.length do
    throwError "entries_except%: {marks.length} marks for {index} entries"
  return kept.foldr (fun head tail => mkApp3 (.const ``List.cons [level]) elementType head tail)
    (mkApp (.const ``List.nil [level]) elementType)

/-- The cons cells of `list` (reduced by `whnf`), or `none` if a tail reduces to neither `List.cons`
nor `List.nil`. -/
def consCells (list : Expr) : MetaM (Option (Array Expr)) := do
  let mut rest := list
  let mut cells : Array Expr := #[]
  repeat
    let cell ← whnf rest
    match cell.getAppFnArgs with
    | (``List.nil, _) => return some cells
    | (``List.cons, #[_, head, tail]) =>
        cells := cells.push head
        rest := tail
    | _ => return none
  return none

/-- The literal form of the field `field` of an entry: the literal of its value if it is closed and
of type `String` or `Nat` (the interpreter evaluates it), the list literal of its cons cells (with
their closed numerals as numerals) if it is a list that reduces to cons cells, else `field`. -/
def literalField (field : Expr) : MetaM Expr := do
  let field := field.headBeta
  let type ← whnf (← inferType field)
  if !field.hasFVar && !field.hasMVar then
    if type.isConstOf ``String then
      return mkStrLit (← unsafe evalExpr String (mkConst ``String) field)
    if type.isConstOf ``Nat then
      return mkNatLit (← unsafe evalExpr Nat (mkConst ``Nat) field)
  let .app (.const ``List [level]) elementType := type | return field
  let some cells ← consCells field | return field
  let cells ← cells.mapM fun cell => normalizeNumerals cell.headBeta
  return cells.foldr (fun head tail => mkApp3 (.const ``List.cons [level]) elementType head tail)
    (mkApp (.const ``List.nil [level]) elementType)

/-- The literal form of the entry `entry`: if its type is a structure, its constructor (`whnf`)
applied to the literal forms of its fields (`literalField`), else `entry` with its closed numerals
as numerals. -/
def literalEntry (entry : Expr) : MetaM Expr := do
  let entry := entry.headBeta
  let type ← whnf (← inferType entry)
  let some structureName := type.getAppFn.constName? | return (← normalizeNumerals entry)
  unless isStructure (← getEnv) structureName do return (← normalizeNumerals entry)
  let reduced ← whnf entry
  let .const constructorName _ := reduced.getAppFn
    | throwError "entries%: the entry does not reduce to a constructor{indentExpr entry}"
  let .ctorInfo constructor ← getConstInfo constructorName
    | throwError "entries%: the entry does not reduce to a constructor{indentExpr entry}"
  let arguments := reduced.getAppArgs
  let parameters := arguments.extract 0 constructor.numParams
  let fields ← (arguments.extract constructor.numParams arguments.size).mapM literalField
  return mkAppN reduced.getAppFn (parameters ++ fields)

/-- `entries% entries` is the list literal of the entries of `entries` (reduced to its cons cells),
each in literal form (`literalEntry`): a structure entry is its constructor applied to its fields,
with closed `String` and `Nat` fields as literals and list fields as list literals. -/
elab "entries% " entries:term:max : term => do
  let entriesTerm ← elabTerm entries none
  synthesizeSyntheticMVarsNoPostponing
  let entriesTerm ← instantiateMVars entriesTerm
  let .app (.const ``List [level]) elementType ← whnf (← inferType entriesTerm)
    | throwError "entries%: the entries are not a list{indentExpr entriesTerm}"
  let some cells ← consCells entriesTerm
    | throwError "entries%: the entries do not reduce to a list literal{indentExpr entriesTerm}"
  let cells ← cells.mapM fun cell => literalEntry cell
  return cells.foldr (fun head tail => mkApp3 (.const ``List.cons [level]) elementType head tail)
    (mkApp (.const ``List.nil [level]) elementType)

/-- `mem_by_index` closes `a ∈ l` by `List.mem_of_getElem?` at the first index `i` at which the entry of `l` (reduced
to its cons cells) is `a` up to definitional equality, with `l[i]? = some a` by `rfl`. -/
syntax (name := memByIndex) "mem_by_index" : tactic

/-- Runs `mem_by_index` on a goal `a ∈ l` (after `whnfR`): walks the cons cells of `l` and, at the first
entry definitionally equal to `a`, at index `i`, closes the goal with
`exact List.mem_of_getElem? (i := i) rfl`. It fails when the goal is not a membership or the cells
end without such an entry. -/
@[tactic memByIndex] def evalMemByIndex : Tactic := fun _ => withMainContext do
  let target ← whnfR (← getMainTarget)
  let (``Membership.mem, #[_, _, _, list, element]) := target.getAppFnArgs
    | throwError "mem_by_index: the goal is not a membership{indentExpr target}"
  let mut rest := list
  let mut index : Nat := 0
  repeat
    let cell ← whnf rest
    match cell.getAppFnArgs with
    | (``List.cons, #[_, head, tail]) =>
        if ← withNewMCtxDepth (isDefEq head element) then
          evalTactic (← `(tactic| exact List.mem_of_getElem? (i := $(Syntax.mkNumLit (toString index))) rfl))
          return
        index := index + 1
        rest := tail
    | _ => throwError "mem_by_index: none of the {index} entries of the list is the element"

end CertiLean.Tactic.ListEntries
