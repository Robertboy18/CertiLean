/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.PathsCases

/-!
# Bodies headed by a tree of `cases` blocks on object parameters

The counted route of `certilean` (`certifyClosure`, `Tactic/Certify/Counted.lean`)
certifies a body whose head is one `cases` block on a parameter of object type by
`ClosureCasesReady` (the claim `headerEntryClosureSpinesRefines`). This module reads such a body
whose arms hold `cases` blocks too, at any depth, as a tree of blocks (`PathsTree`, `pathsTree`)
on the parameters of object type that its blocks inspect, which the claim then tags, so that
`pathsReady` proves it: one `ClosureCasesReadyWith.objectCases` per block, one
`ClosureCasesReadyWith.decrementOwned` per release before a block, and
`ClosureCasesReadyWith.owned` of each other body. A block on a field `let y := proj[i] x` of a
tagged parameter `x`, or of such a field, is a block on a spine: the claim then states the
positions of these projections as spines of `x` and of `y` (`pathsSpines`), and `pathsReady`
proves the tree by `ClosureCasesReadyOn` at these spines, with one
`ClosureCasesReadyOn.projection` per such projection and one `ClosureCasesReadyOn.objectCasesSpine`
per block on such a field.

* `blockDiscriminants`: the discriminants of the `cases` blocks of a body behind `let`s,
  increments and releases, at any depth;
* `pathsHead?`: the tree of a body whose steps hold a block with a block in the steps of an
  arm, at the parameters of object type among those discriminants and the fields of them that
  the others are;
* `pathsSpines`: the spines of the projections of such a tree;
* `pathsHeadLocals`: the locals that such a tree owns and the locals that the closure
  applications of its leaves consume;
* `pathsHeadText`: the text of its proof.
-/

namespace CertiLean.Tactic.Certify.Counted

open Lean Meta Elab
open Lean.Compiler.LCNF

/-- The names of the discriminants of the `cases` blocks of the body `code` that lie behind
`let`s, increments and releases only, in the arms of such blocks too, at any depth, in order, and
the names of the locals of object type (`EmitC.Direct.isObjectType`) that those `let`s bind, as
the kernel's head normal forms show. -/
partial def blockDiscriminants (code : Expr) : MetaM (Array Name × Array Name) := do
  let head ← Body.kernelWhnf code
  match head.getAppFnArgs with
  | (``Code.cases, #[_, cases]) =>
    let #[_, _, _, discriminant, alternatives] := (← Body.kernelWhnf cases).getAppArgs
      | return (#[], #[])
    let mut names := (← Body.decodeName (mkApp (mkConst ``FVarId.name) discriminant)).toArray
    let mut objects := #[]
    for alternative in ← Body.listElements (← mkAppM ``Array.toList #[alternatives]) do
      let (armNames, armObjects) ← blockDiscriminants (← mkAppM ``Alt.getCode #[alternative])
      names := names ++ armNames
      objects := objects ++ armObjects
    return (names, objects)
  | (``Code.let, #[_, declaration, next]) =>
    let (names, objects) ← blockDiscriminants next
    let impure := mkConst ``Purity.impure
    let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name)
        (mkApp2 (mkConst ``LetDecl.fvarId) impure declaration))
      | return (names, objects)
    let object ← Body.kernelTrue (mkApp (mkConst ``EmitC.Direct.isObjectType)
      (mkApp2 (mkConst ``LetDecl.type) impure declaration))
    return (names, if object then objects.push name else objects)
  | (``Code.inc, #[_, _, _, _, _, next, _])
  | (``Code.dec, #[_, _, _, _, _, _, next, _]) => blockDiscriminants next
  | _ => return (#[], #[])

/-- The tree (`pathsTree`) of the body `code` of steps `steps` (`closureApplications` at
`nested`) when a `cases` block among them holds a block in the steps of an arm, at the parameters
among `params` of object type that are discriminants of its blocks (`blockDiscriminants`), and
the names of those parameters; `none` when no such block holds one. A block on a local of object
type that a `let` binds is read as a block on a spine (`pathsTree` at the names of those locals),
and it throws when such a block is off the projections of the tree (a `let` other than a field
projection of a tagged local, or of such a field), when the tree is not a block, or when a leaf
calls a callee or partially applies (`ClosureStep.callsOrPaps`). -/
def pathsHead? (projections : Bool) (callees : List Name) (params : Array Expr)
    (steps : Array ClosureStep) (code : Expr) : MetaM (Option (PathsTree × Array Name)) := do
  unless steps.any fun
      | .branch _ _ _ _ arms => arms.any (·.2.2.1.any (· matches .branch ..))
      | _ => false do
    return none
  let (discriminants, objects) ← blockDiscriminants code
  let fields := discriminants.filter objects.contains
  let mut tagged := #[]
  for param in params do
    let some name ← Body.decodeName
        (mkApp (mkConst ``FVarId.name) (← mkAppM ``Param.fvarId #[param]))
      | continue
    if discriminants.contains name && !tagged.contains name && (← Body.kernelTrue
        (mkApp (mkConst ``EmitC.Direct.isObjectType) (← mkAppM ``Param.type #[param]))) then
      tagged := tagged.push name
  let tree ← pathsTree projections callees tagged code fields
  let projected ← tree.projections.filterMapM fun (fvarId, _, _) =>
    Body.decodeName (mkApp (mkConst ``FVarId.name) fvarId)
  if let some name := fields.find? (!projected.contains ·) then
    throwError "counted: a `cases` block on the local {name} of object type, which is no parameter"
  if !(tree matches .cases ..) || tree.leaves.any (·.any ClosureStep.callsOrPaps) then
    throwError "counted: a `cases` block in an arm of a `cases` block, off a tree of blocks on \
      parameters of object type whose leaves call no callee and partially apply nothing"
  return some (tree, tagged)

/-- The spines of the tree `tree` (`pathsHead?`): `none` when it projects no field; else, for each
tagged parameter `x` whose fields `let y := proj[i] x` it projects, the pair of `x` and the
positions `i` of the fields that it projects from `x` and from those fields, at any depth, in
increasing order, then the pair of each such `y` and the positions of its parameter. -/
def pathsSpines (tree : PathsTree) : MetaM (Option Expr) := do
  let projections := tree.projections
  if projections.isEmpty then return none
  let nameOf (fvarId : Expr) : MetaM Name := do
    let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name) fvarId)
      | throwError "counted: the local {fvarId} of a projection has no name"
    return name
  -- the root parameter of each projected local, in order
  let mut roots : Array (Name × Expr × Array Nat) := #[]
  let mut rootOf : Array (Name × Name) := #[]
  for (fvarId, objectId, index) in projections do
    let .lit (.natVal position) := index
      | throwError "counted: the position {index} of a projection is not a literal"
    let source ← nameOf objectId
    let root := ((rootOf.find? (·.1 == source)).map (·.2)).getD source
    rootOf := rootOf.push (← nameOf fvarId, root)
    roots := match roots.findIdx? (·.1 == root) with
      | some slot => roots.modify slot fun (name, param, positions) =>
        (name, param, if positions.contains position then positions else positions.push position)
      | none => roots.push (root, objectId, #[position])
  let natList ← mkAppM ``List #[mkConst ``Nat]
  let entry (fvarId : Expr) (positions : Array Nat) : MetaM Expr := do
    mkAppM ``Prod.mk #[fvarId,
      ← mkListLit (mkConst ``Nat) ((positions.qsort (· < ·)).toList.map mkNatLit)]
  let mut entries : Array Expr := #[]
  for (_, param, positions) in roots do
    entries := entries.push (← entry param positions)
  for (fvarId, _, _) in projections, (_, root) in rootOf do
    let some (_, _, positions) := roots.find? (·.1 == root)
      | throwError "counted: a projection off the tagged parameters"
    entries := entries.push (← entry fvarId positions)
  return some (← mkListLit (← mkAppM ``Prod #[mkConst ``FVarId, natList]) entries.toList)

/-- The locals that the tree `tree` of a body of the parameters `params` owns: the locals of the
parameters among them named in `tagged`, then those that the tree releases or that the closure
applications of the owned heads of its leaves consume (`pathsLocals`); and the locals that the
closure applications of its leaves consume, at any depth (`headConsumed` at `all`). -/
def pathsHeadLocals (params : Array Expr) (tagged : Array Name) (tree : PathsTree) :
    MetaM (Array Expr × Array Expr) := do
  let mut locals := #[]
  for param in params do
    let fvarId ← mkAppM ``Param.fvarId #[param]
    if (← Body.decodeName (mkApp (mkConst ``FVarId.name) fvarId)).any tagged.contains then
      locals := locals.push fvarId
  let applied ← tree.leaves.foldlM (init := #[]) fun applied steps =>
    return applied ++ (← headConsumed steps (all := true))
  return (locals ++ (← pathsLocals tree), applied)

/-- The text of the proof of a tree of blocks (`pathsHead?`) on the parameters `tagged`, with
the projections of its spines when `spines` holds (`pathsSpines`). -/
def pathsHeadText (tagged : List Name) (spines : Bool := false) : String :=
  s!", the tree of case blocks on the parameters {tagged} of object type that heads the body, \
    lowered to `lean_obj_tag`, by one `ClosureCasesReadyWith.objectCases` per block, with the \
    object type of the discriminant and the join points of the arms by `Eq.refl`, one \
    `ClosureCasesReadyWith.decrementOwned` per release before a block, at the decrement \
    declarations of the inline-closure header, and one `ClosureCasesReadyWith.owned` per other \
    body" ++ if spines then
    ", each as the `ClosureCasesReadyOn` constructor at the spines of the claim, with one \
      `ClosureCasesReadyOn.projection` per field of a spine that a block inspects and one \
      `ClosureCasesReadyOn.objectCasesSpine` per block on such a field" else ""

end CertiLean.Tactic.Certify.Counted
