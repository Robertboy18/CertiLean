/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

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
  let (links, failures) ← linkCalleesWith (fun _ => pure false) ``specification
  return links.isEmpty && failures.map Prod.fst == #[``specification] &&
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
  let (links, failures) ← linkCalleesWith (fun _ => pure false) d.name
  return links.isEmpty && failures.any (·.2.contains "unavailable")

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

end CertiLean.Tactic.DecideTests.LinkedOrder
