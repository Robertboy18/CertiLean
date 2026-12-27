/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Body.Search
public import CertiLean.Tactic.Certify.Module

/-!
# The scans of bodies that the counted route reads

The counted route of `certilean` (`Tactic/Certify/Counted.lean`) takes a body when it has a
nonpersistent increment or a partial application. At the inline-closure header a projection or
unboxing also qualifies. On the module route all decrements must be persistent and the search
must cover every call. This module holds
those scans:

* `countedIncs`: the number of nonpersistent increments of a body, as the kernel's head normal
  forms show;
* `codeCountedIncs` and `persistentDecs`: the number of nonpersistent increments of an impure LCNF
  body, and whether each of its decrements is persistent;
* `takesCalls`: whether the counted route may take the calls of a body on the module route.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify.Counted

open Lean Meta
open Lean.Compiler.LCNF
open CertiLean.EndToEnd

/-- The number of nonpersistent increments `inc x n c false` of the body `code`, through its `let`,
`inc`, `dec`, `sset`, `uset` and `cases` nodes, as the kernel's head normal forms show; other
nodes and persistence flags that do not reduce to a literal add none. -/
partial def countedIncs (code : Expr) : MetaM Nat := do
  let head ← Body.kernelWhnf code
  match head.getAppFnArgs with
  | (``Code.inc, #[_, _, _, _, persistent, next, _]) =>
      let here := if (← Body.kernelWhnf persistent).isConstOf ``Bool.false then 1 else 0
      return here + (← countedIncs next)
  | (``Code.dec, #[_, _, _, _, _, _, next, _]) => countedIncs next
  | (``Code.let, #[_, _, next]) => countedIncs next
  | (``Code.sset, arguments) =>
      if h : 6 < arguments.size then countedIncs arguments[6] else return 0
  | (``Code.uset, arguments) =>
      if h : 4 < arguments.size then countedIncs arguments[4] else return 0
  | (``Code.cases, #[_, cases]) =>
      let cases ← Body.kernelWhnf cases
      let #[_, _, _, _, alternatives] := cases.getAppArgs | return 0
      let alternatives ← Body.listElements (← mkAppM ``Array.toList #[alternatives])
      alternatives.foldlM (init := 0) fun total alternative => do
        return total + (← countedIncs (← mkAppM ``Alt.getCode #[alternative]))
  | _ => return 0

/-- The number of nonpersistent increments `inc x n c false` of an impure LCNF body, through all
its nodes. -/
partial def codeCountedIncs : Code .impure → Nat
  | .inc _ _ _ persistent next _ => (if persistent then 0 else 1) + codeCountedIncs next
  | .let _ next | .oset _ _ _ next _ | .uset _ _ _ next _ | .sset _ _ _ _ _ next _
  | .setTag _ _ next _ | .del _ next _ | .dec _ _ _ _ _ next _ => codeCountedIncs next
  | .fun declaration next _ | .jp declaration next =>
      codeCountedIncs declaration.value + codeCountedIncs next
  | .cases cases =>
      cases.alts.foldl (fun total alternative => total + codeCountedIncs alternative.getCode) 0
  | .jmp .. | .return _ | .unreach _ => 0

/-- Whether every decrement of an impure LCNF body is persistent (`dec x n c true k`): the body
validator without drops certifies no other, at either value of `counted`
(`BodyModule.checkAt_rc_dec_nonpersistent`). With drops (`BodyModule.checkAtWith`) it takes a
nonpersistent decrement by one, in the contract module route (`Tactic.Certify.ReleasedRoute`). -/
partial def persistentDecs : Code .impure → Bool
  | .dec _ _ _ persistent _ next _ => persistent && persistentDecs next
  | .let _ next | .oset _ _ _ next _ | .uset _ _ _ next _ | .sset _ _ _ _ _ next _
  | .setTag _ _ next _ | .del _ next _ | .inc _ _ _ _ next _ => persistentDecs next
  | .fun declaration next _ | .jp declaration next =>
      persistentDecs declaration.value && persistentDecs next
  | .cases cases => cases.alts.all fun alternative => persistentDecs alternative.getCode
  | .jmp .. | .return _ | .unreach _ => true

/-- Partial applications require the counted validator. Projections and unboxings
need the generated header's helper facts even when the body has no increments. -/
def needsProfile (header : Bool) (body : Code .impure) : Bool :=
  !(Module.codePartialApplications body).isEmpty || (header && Module.projects body)

/-- Whether the counted route may take the calls of the impure body `code` of the definition
`index` of `evaluation` on the module route: `index` reaches another definition, or `alone`
holds and the module is `index` alone (`Module.memberBodies?`), the bodies of the members have a
nonpersistent increment (`codeCountedIncs`) or need the profile (`needsProfile`),
there is no nonpersistent decrement (`persistentDecs`), and the search of
`Module.holeFreeAt true` at `applies` with one call target per member and the call targets
`headerNames` after them leaves no hole in these bodies. -/
def takesCalls (evaluation : Evaluation) (index : Nat) (code : Code .impure)
    (headerNames : Array (Option Name) := #[]) (alone : Bool := false) (header : Bool := false)
    (applies : Bool := false) : MetaM Bool := do
  let some (targetNames, bodies) := Module.memberBodies? evaluation index alone | return false
  if !(code :: bodies).any fun body =>
      codeCountedIncs body != 0 || needsProfile header body then
    return false
  if !(code :: bodies).all persistentDecs then return false
  Module.holeFreeAt true (targetNames ++ headerNames) (code :: bodies) (applies := applies)

/-- The members `members` of a module of `evaluation` with the functions of the C file that they
partially apply (`Module.memberPapTargets`), and the other definitions these reach, added as members
while the counted route with closure applications may certify them: the added function has only
parameters of object types, none void (`lean_apply_n` passes objects); every added definition has a
body with no nonpersistent decrement (`persistentDecs`) and no hole in the search with closure
applications (`Module.holeFreeAt`), with one call target per member and the call targets
`headerNames`; and off the inline-closure header (`header`) no added body reads a field or unboxes
(`Module.projects`). A function that fails a test is left out with the definitions it reaches. -/
def builtMembers (evaluation : Evaluation) (members : List Nat)
    (headerNames : Array (Option Name) := #[]) (header : Bool := false) : MetaM (List Nat) := do
  let takes (target : Nat) (members added : List Nat) : MetaM Bool := do
    let some definition := evaluation.definitions[target]? | return false
    unless definition.declaration.params.all fun parameter =>
        EmitC.Direct.isObjectType parameter.type && !parameter.type.isVoid do return false
    let some bodies := added.mapM fun index => do
        let .code code := (← evaluation.definitions[index]?).declaration.value | none
        some code
      | return false
    unless bodies.all fun code => persistentDecs code && (header || !Module.projects code) do
      return false
    let names := (members.filterMap (evaluation.definitions[·]?)).map (some ·.declaration.name)
    Module.holeFreeAt true (names.toArray ++ headerNames) bodies (applies := true)
  let mut members := members
  let mut refused : List Nat := []
  for _ in [0:evaluation.definitions.length] do
    let some target := (Module.memberPapTargets evaluation members).find? (!refused.contains ·)
      | break
    let added := ((Module.members? evaluation target true).getD [target]).filter
      (!members.contains ·)
    if ← takes target (members ++ added) added then members := members ++ added
    else refused := target :: refused
  return members

end CertiLean.Tactic.Certify.Counted
