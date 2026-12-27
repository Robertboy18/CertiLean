/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Covered.Jumps

/-!
# The tables of the covered route with jumps

The covered route with reset blocks (`CoveredJoinsRoute`) takes, last, a body whose join points are
declared by `.jp` and reached by jumps: `checkShapedJumpsOnAt` at `resetCalls = true` and
`resetEntry = true` (Body/Covered/JumpsReset.lean), for a call-free body at `scalarReads = true`,
whose claim is `Closing.Input.coveredJumpsEntryRefines` (EndToEnd/Closing/Covered/Jumps.lean), and
for a body that calls the other members of its module at `scalarReads = false`, whose claim is
`Closing.Input.coveredJumpsMembersRefines` (EndToEnd/Closing/Covered/JumpsMembers.lean). That check
takes two tables: the owned locals `ownedAt j` at the entry of each join point `j` and the headroom
`roomAt j` of its body. This module computes them, at the meta level, before the kernel steps:

* `binders`, `joinScopes` and `objectLocals`: the binders of a body with their types, its join
  points with the join points in scope at each (inner bodies first), and the object locals of a
  declaration;
* `ownedOf`: the owned table at a join point, its owned parameters and then the object locals its
  body uses and does not bind;
* `Tables` and `tables?`: both tables and the least budget at which the check accepts the body,
  each headroom the least at which the check accepts the body of its join point;
* `ownedAtE` and `roomAtE`: the tables as terms whose comparisons are `FVarId.bytesBEq`.

It is meta code and states no theorem itself.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.CoveredJumpsRoute

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean.EmitC
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap

/-- The binders of `code` with their types: its `let`s, its join points' parameters and the
binders of their bodies, through its arms and stores. -/
partial def binders : Code .impure → List (FVarId × Expr)
  | .let declaration next => (declaration.fvarId, declaration.type) :: binders next
  | .jp declaration next =>
      declaration.params.toList.map (fun parameter => (parameter.fvarId, parameter.type)) ++
        binders declaration.value ++ binders next
  | .cases cases => cases.alts.toList.flatMap fun alternative => binders alternative.getCode
  | .oset _ _ _ next | .uset _ _ _ next | .sset _ _ _ _ _ next | .setTag _ _ next
  | .inc _ _ _ _ next | .dec _ _ _ _ _ next | .del _ next => binders next
  | _ => []

/-- The join points of `code`, each with the join points in scope at its declaration, the join
points of the body of a join point before it, so that a body is listed after the join points it
jumps to. -/
partial def joinScopes (joins : List (FunDecl .impure)) :
    Code .impure → List (FunDecl .impure × List (FunDecl .impure))
  | .let _ next => joinScopes joins next
  | .jp declaration next =>
      joinScopes joins declaration.value ++ [(declaration, joins)] ++
        joinScopes (declaration :: joins) next
  | .cases cases => cases.alts.toList.flatMap fun alternative =>
      joinScopes joins alternative.getCode
  | .oset _ _ _ next | .uset _ _ _ next | .sset _ _ _ _ _ next | .setTag _ _ next
  | .inc _ _ _ _ next | .dec _ _ _ _ _ next | .del _ next => joinScopes joins next
  | _ => []

/-- The object locals of the declaration `declaration` with body `code`: its owned parameters of
object type, then the binders of `code` of object type (`Direct.isObjectType`). -/
def objectLocals (declaration : Decl .impure) (code : Code .impure) : List FVarId :=
  (declaration.params.toList.filter fun parameter =>
      !parameter.borrow && Direct.isObjectType parameter.type).map (·.fvarId) ++
    ((binders code).filter fun (_, type) => Direct.isObjectType type).map (·.1)

/-- The owned locals at the entry of the join point `declaration`: its owned parameters, then the
locals of `objects` that its body uses and does not bind. -/
def ownedOf (objects : List FVarId) (declaration : FunDecl .impure) : List FVarId :=
  let parameters := declaration.params.toList
  let bound := parameters.map (·.fvarId) ++ (binders declaration.value).map (·.1)
  let used := declaration.value.collectUsed
  CertiLean.Runtime.ownedArguments (parameters.map (·.borrow)) (parameters.map (·.fvarId)) ++
    objects.filter fun x => used.contains x && !bound.contains x

/-- The tables of `checkShapedJumpsOnAt` for a body and the least budget at which it accepts the
body. -/
structure Tables where
  /-- The owned locals at the entry of each join point (`ownedOf`). -/
  owned : List (FVarId × List FVarId)
  /-- The headroom of the body of each join point. -/
  rooms : List (FVarId × Nat)
  /-- The least budget at which the check accepts the body. -/
  cost : Nat

/-- The value of `table` at `j`, `default` when it has none. -/
def Tables.at {α : Type} (table : List (FVarId × α)) (default : α) (j : FVarId) : α :=
  ((table.find? (·.1 == j)).map (·.2)).getD default

/-- The tables of `checkShapedJumpsOnAt boxes scalarReads true true` with the call check `call`
for the body `code` of `declaration` in the emitter context `context`, at the layouts `layoutsOf`
and field layouts `fieldLayoutsOf`, the parameters and owned parameters of the declaration, no
selected arm and the fuel `fuel`: the owned table of `ownedOf` at the object locals; for each join
point (in the order of `joinScopes`), the least headroom at most `most` at which
`checkCoveredJumpsOnAt scalarReads` accepts its body from its owned table and the join points in
scope, and headroom 0 for a join point with none, such as the join points of a reset block, which
the check takes through `checkResetPrefixJumpsAt`; and the least budget at most `most` at which the
check accepts the body. `none` when the body has no such budget; each search asks the check at the
largest value first and stops there when it fails. The route takes `scalarReads = true` with the
call check that accepts no call and `most` the number of nodes of `code`, and `scalarReads = false`
with the call check of the members of the module of the declaration. -/
def tables? (boxes scalarReads : Bool) (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (declaration : Decl .impure) (code : Code .impure)
    (layoutsOf : FVarId → Option (List ConstructorLayout))
    (fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))) (fuel most : Nat) :
    Option Tables := do
  let least (check : Nat → Bool) : Option Nat :=
    if check most then (List.range (most + 1)).find? check else none
  let objects := objectLocals declaration code
  let owned := (joinScopes [] code).map fun (join, _) => (join.fvarId, ownedOf objects join)
  let ownedAt := Tables.at owned []
  let rooms := (joinScopes [] code).foldl (init := []) fun rooms (join, joins) =>
    match least fun room =>
        checkCoveredJumpsOnAt scalarReads context call ownedAt
          (Tables.at ((join.fvarId, room) :: rooms) 0) 0 joins fuel room (ownedAt join.fvarId)
          join.value with
    | some room => (join.fvarId, room) :: rooms
    | none => rooms
  let parameters := declaration.params.toList
  let shaped := parameters.map (·.fvarId)
  let cost ← least fun budget =>
    checkShapedJumpsOnAt boxes scalarReads true true context call ownedAt (Tables.at rooms 0) 0
      shaped fieldLayoutsOf true [] fuel budget layoutsOf
      (CertiLean.Runtime.ownedArguments (parameters.map (·.borrow)) shaped) [] code
  return { owned, rooms, cost }

/-- `fun j => cond (j == j₁) v₁ (… default)` over `table`, with the comparisons of
`FVarId.bytesBEq`, which is the default `BEq FVarId` and which the kernel evaluates on the bytes of
the names; `value` is the term of a value of type `type`. -/
def tableE {α : Type} (type : Expr) (table : List (FVarId × α)) (default : Expr)
    (value : α → MetaM Expr) : MetaM Expr :=
  withLocalDeclD `j (mkConst ``FVarId) fun j => do
    let mut result := default
    for (j', entry) in table.reverse do
      let test ← mkAppOptM ``BEq.beq #[mkConst ``FVarId, mkConst ``Utf8.FVarId.bytesBEq, j,
        mkApp (mkConst ``FVarId.mk) (toExpr j'.name)]
      result := mkApp4 (mkConst ``cond [1]) type test (← value entry) result
    mkLambdaFVars #[j] result

/-- The owned table of `tables` as a term of type `FVarId → List FVarId` (`tableE`). -/
def ownedAtE (tables : Tables) : MetaM Expr := do
  let fvarId := mkConst ``FVarId
  tableE (mkApp (mkConst ``List [.zero]) fvarId) tables.owned
    (mkApp (mkConst ``List.nil [.zero]) fvarId) fun locals =>
      mkListLit fvarId (locals.map fun x => mkApp (mkConst ``FVarId.mk) (toExpr x.name))

/-- The headroom table of `tables` as a term of type `FVarId → Nat` (`tableE`). -/
def roomAtE (tables : Tables) : MetaM Expr :=
  tableE (mkConst ``Nat) tables.rooms (mkNatLit 0) fun room => pure (mkNatLit room)

end CertiLean.Tactic.Certify.CoveredJumpsRoute
