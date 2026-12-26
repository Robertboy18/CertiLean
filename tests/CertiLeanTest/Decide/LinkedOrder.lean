/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EmitC.Resolve
import CertiLean.Tactic.Decide.Linker
import CertiLeanTest.Decide.LinkedCallees

/-! # The order and ownership of recompiled declarations -/

namespace CertiLean.Tactic.DecideTests.LinkedOrder

open Lean Compiler.LCNF CertiLean.Tactic.Decide

private def consistent (env : Environment) : Bool := Id.run do
  let (order, names) := declOrderExt.getState env
  let bodies := (impureExt.getState env).toArray
  return order.length == names.size && order.eraseDups == order &&
    names.size == bodies.size && bodies.all fun (n, d) =>
      d.name == n && names.contains n && order.contains n

private def compileFlip : CoreM Linked := do
  match ← linkCalleeWith (fun _ => pure false) ``Linked.flip with
  | .ok link => return link
  | .error reason => throwError "{reason}"

-- A repeated attempt leaves the first link intact. Carry preserves the compiler's order,
-- and undo preserves both an earlier signature and an unrelated later declaration.
/-- info: true -/
#guard_msgs in
#eval show CoreM Bool from withoutModifyingEnv do
  let initial ← getEnv
  let first ← compileFlip
  let compiled ← getEnv
  let order := (declOrderExt.getState compiled).1
  let some d ← getLocalImpureDecl? ``Linked.flip | return false
  let .error _ ← linkCalleeWith (fun _ => pure false) d.name | return false
  unless consistent (← getEnv) && (declOrderExt.getState (← getEnv)).1 == order &&
      (← getLocalImpureDecl? d.name) == some d do return false
  unlinkCallees #[first]
  unless consistent (← getEnv) &&
      (declOrderExt.getState (← getEnv)).1 == (declOrderExt.getState initial).1 do return false
  modifyEnv (impureSigExt.addEntry · d.toSignature)
  let second ← carry compiled first
  unless consistent (← getEnv) && (declOrderExt.getState (← getEnv)).1 == order do return false
  for name in first.declarations do
    unless (← getLocalImpureDecl? name) == (impureExt.getState compiled).find? name do return false
  let later := { d with name := `later }
  modifyEnv fun env => recordFinalImpureDecl (saveImpureDeclCore env later) later.name
  unlinkCallees #[second]
  let env ← getEnv
  return consistent env && (declOrderExt.getState env).1 ==
    later.name :: (declOrderExt.getState initial).1 &&
    (impureSigExt.getState env).find? d.name == some d.toSignature &&
    (← getLocalImpureDecl? later.name) == some later

-- The target owns a different body with exactly the generated wrapper's signature.
-- Neither a direct link nor its fallback to the clean workshop may replace it.
/-- info: true -/
#guard_msgs in
#eval show CoreM Bool from withoutModifyingEnv do
  let workshop ← getEnv
  discard <| compileFlip
  let some wrapper ← getLocalImpureDecl? (mkBoxedName ``Linked.flip) | return false
  let other := { wrapper with value := .code (.unreach wrapper.type) }
  if other == wrapper then return false
  let target := recordFinalImpureDecl (saveImpureDeclCore workshop other) other.name
  setEnv target
  let (.error why, returned) ← linkFrom (fun _ => pure false) ``Linked.flip (some workshop)
    workshop false | return false
  let env ← getEnv
  return why.contains other.name.toString && consistent env &&
    (declOrderExt.getState env).1 == (declOrderExt.getState target).1 &&
    (declOrderExt.getState returned).1 == (declOrderExt.getState workshop).1 &&
    (← getLocalImpureDecl? other.name) == some other &&
    (← getLocalImpureDecl? ``Linked.flip).isNone

-- A source definition with no code under its own name cannot serve as a link root.
def implementation (n : Nat) := n + 1
@[implemented_by implementation] def specification (n : Nat) := n + 1

/-- info: true -/
#guard_msgs in
#eval show CoreM Bool from withoutModifyingEnv do
  let links ← linkCalleesWith (fun _ => pure false) ``specification
  return links.linked.isEmpty && links.unlinked.map Prod.fst == #[``specification] &&
    (← getLocalImpureDecl? ``implementation).isSome

@[noinline] def next (n : Nat) := n + 1
def caller (n : Nat) := next n

-- The root is present, but an outgoing call has neither a body nor a signature.
/-- info: true -/
#guard_msgs in
#eval show CoreM Bool from withoutModifyingEnv do
  let some d ← getLocalImpureDecl? ``caller | return false
  let to (n : Name) : Option CertiLean.Source.ResolvedCall :=
    if n == ``next then some { function := `unavailable } else none
  let bad := { d with value := d.value.mapCode (CertiLean.Source.redirect to) }
  modifyEnv fun env => impureExt.modifyState env (·.insert d.name bad)
  let links ← linkCalleesWith (fun _ => pure false) d.name
  return links.linked.isEmpty && links.unlinked.any (·.2.contains "unavailable")

/-- A body that reads a closed term, whose initializer calls `isEven` and `flipFlip`, and then calls
`flip`. -/
@[noinline] def both (b : Bool) : Bool × Bool :=
  (Linked.flipFlip (Linked.isEven 5), Linked.flip b)

/-- An extern that the function `implements` implements. -/
@[extern "test_linked_order"] opaque declared (n : Nat) : Nat
/-- The implementation of `declared`. -/
@[export test_linked_order] def implements (n : Nat) : Nat := n + 3

/-- A body whose closed terms call the extern `declared` and then `flipFlip`, and that then calls `flip`. -/
@[noinline] def bothExtern (b : Bool) : Bool × Bool :=
  (Linked.flipFlip (declared 5 == 8), Linked.flip b)

/-- A body whose only calls of functions of other modules are in a closed term. -/
@[noinline] def closedOnly (n : Nat) : Bool × Nat := (Linked.flipFlip (Linked.isEven 5), n)

/-- What compilation has recorded in `env` and not in `start`, or not in the same way, and the reverse: the bodies of the
three phases, the impure signatures, the order, the closed terms, and for the functions `names` the static values, the
IR declarations and the C names. The bodies are printed, so that two compilations of one body agree. -/
private def difference (names : Array Name) (start env : Environment) : CoreM (List String) := do
  let bodies (phase : Phase) (state : Environment → DeclExtState phase.toPurity) : CoreM (Array String) := do
    let mut lines := #[]
    for (n, d) in (state env).toList do
      unless (state start).find? n == some d do lines := lines.push s!"{← ppDecl' d phase}"
    for (n, _) in (state start).toList do
      unless (state env).contains n do lines := lines.push s!"no {n}"
    return lines
  let mut lines := (← bodies .impure impureExt.getState) ++ (← bodies .mono monoExt.getState) ++
    (← bodies .base baseExt.getState)
  let signatures (e : Environment) := (impureSigExt.getState e)
  for (n, s) in (signatures env).toList do
    unless (signatures start).find? n == some s do
      lines := lines.push s!"signature {n} {s.params.map (·.borrow)}"
  for (n, _) in (signatures start).toList do
    unless (signatures env).contains n do lines := lines.push s!"no signature {n}"
  let about (e : Environment) (n : Name) :=
    s!"{n} {(getExternAttrData? e n).isSome} {getExportNameFor? e n} {isSimpleGroundDecl e n} \
      {(IR.declMapExt.getState e).contains n}"
  for n in names do
    unless about start n == about env n do lines := lines.push (about env n)
  let closed (e : Environment) :=
    let cache := closedTermCacheExt.getState e
    cache.revExprs.map fun expr => s!"{expr} {cache.map.find? expr}"
  let order (e : Environment) := (declOrderExt.getState e).1.map toString
  let lists := (if closed env == closed start then [] else closed env) ++
    (if order env == order start then [] else order env)
  return (lines.qsort (· < ·)).toList ++ lists

/-- What `linkCalleesWith` gives for `root`. -/
private structure Outcome where
  /-- The functions linked. -/
  linked : Array Name
  /-- The functions not linked, with the reasons. -/
  unlinked : Array (Name × String)
  /-- Whether the recording has to leave the initializers out. -/
  cut : Bool
  /-- The number of declarations of a recording with the initializers after the links. -/
  size : Nat
  /-- What compilation has recorded after the links and not before them. -/
  state : List String
  /-- Whether the state is that of before once the links are removed. -/
  restored : Bool

/-- The names whose data `difference` compares. -/
private def observed : Array Name :=
  #[``Linked.flip, mkBoxedName ``Linked.flip, ``Linked.isEven, ``Linked.flipFlip, ``declared, ``implements, ``both,
    ``bothExtern]

/-- Links the callees of `root` with the limit `limit` and the rule `recorded?`. -/
private def outcome (root : Name) (limit : Nat) (recorded? : Option Nat) (source? : Option Environment := none)
    (closedTerms : Bool := false) : CoreM Outcome := withoutModifyingEnv do
  let start ← getEnv
  let links ← linkCalleesWith (fun _ => pure false) root limit source? closedTerms recorded?
  let sound := consistent (← getEnv)
  let size := (← calledElsewhere #[root]).declarations
  let state ← difference observed start (← getEnv)
  unlinkCallees links.linked
  return { linked := links.linked.map (·.callee), unlinked := links.unlinked, cut := links.cut, size, state,
           restored := sound && (← difference observed start (← getEnv)).isEmpty }

/-- The reason for a function that only initializers call when the search ended for the reason `stop`. -/
private def initializerOnly (stop : String) : String := s!"only initializers of closed terms call it, and {stop}"
private def tooLarge : String := "a recording with all of them is too large"
private def exhausted (limit : Nat) : String := s!"the root calls more than {limit} functions of other modules"

-- The body reads the closed term first, so without a rule the calls of its initializer come first.
-- With one, the call of the body comes first, whatever the limit is.
/-- info: true -/
#guard_msgs in
#eval show CoreM Bool from do
  let links ← outcome ``both 64 none
  let body ← outcome ``both 1 (some 96)
  let all ← outcome ``both 64 (some 96)
  return links.restored && body.restored && all.restored && !links.cut && !all.cut &&
    links.linked.qsort Name.lt == all.linked.qsort Name.lt && all.linked.size == 4 &&
    links.linked[0]? != some ``Linked.flip && all.linked[0]? == some ``Linked.flip && all.unlinked.isEmpty &&
    body.linked == #[``Linked.flip]

/-- The rule at every number of declarations, one before and after the boundary included: the functions that only
initializers call are all linked exactly when the recording with all of them has room. Otherwise none is, also when
only the last of them makes the recording too large, the environment is that of the links outside the initializers,
each function that is left has its reason, and the recording has to leave the initializers out also when it would have
room for them without the links. -/
private def boundary (root : Name) (outside : Array Name) (left : Array Name) (source? : Option Environment := none)
    (closedTerms : Bool := false) : CoreM Bool := do
  let all ← outcome root 64 (some 96) source? closedTerms
  let without ← outcome root 64 (some 0) source? closedTerms
  unless all.restored && !all.cut && all.unlinked.isEmpty && without.linked == outside && without.size < all.size do
    return false
  for declarations in [without.size - 1 : all.size + 2] do
    let found ← outcome root 64 (some declarations) source? closedTerms
    unless found.restored do return false
    if all.size ≤ declarations then
      unless found.linked == all.linked && found.unlinked.isEmpty && !found.cut && found.state == all.state do
        return false
    else
      unless found.linked == outside && found.state == without.state && found.size == without.size &&
          found.cut == decide (without.size ≤ declarations) &&
          found.unlinked.map (·.1) == left && found.unlinked.all (·.2 == initializerOnly tooLarge) do return false
  return true

/-- info: true -/
#guard_msgs in
#eval boundary ``both #[``Linked.flip] #[``Linked.isEven, ``Linked.flipFlip]

/-- info: true -/
#guard_msgs in
#eval boundary ``closedOnly #[] #[``Linked.isEven, ``Linked.flipFlip]

-- The link of an extern to its implementation is undone with the others, and the extern is reported.
/-- info: true -/
#guard_msgs in
#eval boundary ``bothExtern #[``Linked.flip] #[``Linked.flipFlip, ``declared]

-- The same rule as `certify` runs it: with the stored declarations of an environment that has all data, and with the
-- constants that the linked functions read.
/-- info: true -/
#guard_msgs in
#eval show CoreM Bool from do
  let source ← getEnv
  return (← boundary ``both #[``Linked.flip] #[``Linked.isEven, ``Linked.flipFlip] source true) &&
    (← boundary ``bothExtern #[``Linked.flip] #[``Linked.flipFlip, ``declared] source true)

-- The tries: a search that has tried every function keeps its links, also when it used the last try for the last
-- function. One that ends before gives the tries as the reason, not the size, also for the calls of initializers that
-- it did not come to.
/-- info: true -/
#guard_msgs in
#eval show CoreM Bool from do
  for (root, tries, left) in [(``both, 4, #[``Linked.isEven, ``Linked.flipFlip]),
      (``bothExtern, 4, #[``Linked.flipFlip, ``declared])] do
    for limit in [0:7] do
      let found ← outcome root limit (some 96)
      unless found.restored do return false
      if tries ≤ limit then
        unless found.linked.size == tries && found.unlinked.isEmpty && !found.cut do return false
      else if limit == 0 then
        unless found.linked.isEmpty && found.cut &&
            found.unlinked.contains (``Linked.flip, exhausted 0) &&
            left.all (fun g => found.unlinked.contains (g, initializerOnly (exhausted 0))) &&
            found.unlinked.size == left.size + 1 do return false
      else
        unless found.linked == #[``Linked.flip] && found.cut &&
            found.unlinked == left.map (fun g => (g, initializerOnly (exhausted limit))) do return false
  return true

-- Without a rule for the recording, no extern is inspected once the tries are used: the calls that are left get the
-- same reason as ever, and an extern none.
/-- info: true -/
#guard_msgs in
#eval show CoreM Bool from do
  let none' ← outcome ``bothExtern 0 none
  let one ← outcome ``both 1 none
  return none'.restored && one.restored && !none'.cut && !one.cut && none'.linked.isEmpty &&
    none'.unlinked.all (·.2 == exhausted 0) && !none'.unlinked.any (·.1 == ``declared) &&
    none'.unlinked.any (·.1 == ``Linked.flip) && one.linked.size == 1 && one.unlinked.all (·.2 == exhausted 1)

-- The calls outside the initializers, and the number of declarations with and without these.
/-- info: true -/
#guard_msgs in
#eval show CoreM Bool from do
  let inside ← calledElsewhere #[``both] (chains := false)
  let all ← calledElsewhere #[``both]
  return inside.functions == #[``Linked.flip] && all.functions.size == 3 &&
    inside.declarations < all.declarations

-- A workshop must have exactly one position for each body, even if the body is unchanged.
/-- info: true -/
#guard_msgs in
#eval show CoreM Bool from withoutModifyingEnv do
  let target ← getEnv
  let link ← compileFlip
  let compiled ← getEnv
  setEnv target
  let extra := recordFinalImpureDecl compiled link.callee
  let omitted := declOrderExt.modifyState compiled fun (order, names) =>
    (order.erase link.callee, names.erase link.callee)
  for env in [extra, omitted] do
    try
      discard <| carry env link
      return false
    catch _ =>
      unless consistent (← getEnv) && (← getLocalImpureDecl? link.callee).isNone &&
          (declOrderExt.getState (← getEnv)).1 == (declOrderExt.getState target).1 do
        return false
  return true

-- A declaration without an index is an error, and no order is made up for it.
/-- error: no index of the compiled declaration CertiLean.Tactic.DecideTests.Linked.flip -/
#guard_msgs in
run_meta withoutModifyingEnv do
  discard compileFlip
  let some declaration ← getLocalImpureDecl? ``Linked.flip | throwError "not compiled"
  discard <| CertiLean.EmitC.Resolve.prepareUsedDeclarations #[] (#[declaration], #[])

end CertiLean.Tactic.DecideTests.LinkedOrder
