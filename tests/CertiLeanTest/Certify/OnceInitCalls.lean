/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Once.InitCalls

/-!
# The initializer of a once cell on the call route

`coldChar` reads the once cell of its closed term `coldChar._closed_0`, the call `pickC true`.
The Lean meaning of the closed term is that call (`Once.closedMeaning?`); the call route proves
that its initializer computes `'a'` (`Once.initializerComputes`), with the callee `pickC`; and
`Once.initRefinesProof` turns that into the premise `OnceInitRefines` of the cold claims of
`coldChar` at its program. certify does all three (`Once.addInitialClosedClaim`) and states
`coldChar.certified.refines_initial_closed`, the claim from the initial memory of the program with no
premise, as the principal claim of `coldChar`. The tests below check its head, that it has no
binder, its axioms, and the premise `OnceInitRefines` from the theorem of the call route alone.
`coldFloat` reads a closed term whose initializer the call route rejects: it keeps
`refines_initial` under its premises and no `refines_initial_closed`.

`coldDrop` reads the closed term `dropUnused._redArg 200`: the compiler drops the unused second
parameter of `dropUnused` into the auxiliary `dropUnused._redArg`, which has no kernel constant.
The Lean meaning of the closed term is `dropUnused 200 default` (`Once.reducedApplications?`), and
the call route takes the initializer with the callee `dropUnused._redArg`. In `useConst` the call
of `constWord._redArg`, an auxiliary that keeps no parameter of `constWord` (the compiler gives it
the parameter `_dummy : lcVoid`, which its C function does not have), is a closed term: the call
route takes its initializer with a callee whose Lean function is `constWord default`, and
`useConst` is certified with no premise too.
-/

open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd CertiLean.EmitC

namespace OnceInitCalls

/-- `'a'` at `true`, `'b'` at `false`; not inlined, so `pickC true` stays a call. -/
@[noinline] def pickC (b : Bool) : Char := if b then 'a' else 'b'

/-- A closed term of `Char` that Lean's compiler does not fold: the call of `pickC` on `true`. -/
def coldChar : Char := pickC true

/-- A closed term of `Float`, whose initializer converts a decimal literal at run time. -/
def coldFloat : Float := 2.5

/-- `199` below `7`, `200` from `7` on; the second parameter is unused. -/
def dropUnused (x0 : USize) (x1 : USize) : UInt64 :=
  200 - ((if x0 < 7 then 1 else 0) * (let _y : USize := x1; 1))

/-- Compares with the closed term `dropUnused 200 _`, the call `dropUnused._redArg 200`. -/
def coldDrop (x0 : UInt64) : Bool :=
  x0 < dropUnused 200 (if x0 < 7 then 200 else 4294967295)

/-- `200`; the parameter is unused. -/
@[noinline] def constWord (_x0 : UInt64) : UInt64 := 200

/-- `y + 200`, with the call `constWord._redArg`. -/
def useConst (y : UInt64) : UInt64 := y + constWord y

end OnceInitCalls

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean OnceInitCalls.coldChar

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean OnceInitCalls.coldFloat

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean OnceInitCalls.coldDrop

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean OnceInitCalls.useConst

open Lean Meta Elab in
/-- The head of the statement of the constant `name` after its leading binders, and whether it
has a binder. -/
def claimShape (name : Name) : MetaM (Option Name × Bool) := do
  let info ← getConstInfo name
  return (info.type.consumeMData.getForallBody.consumeMData.getAppFn.constName?,
    info.type.consumeMData.isForall)

/-- info: (some `CertiLean.EndToEnd.OnceInitialRefines, false) -/
#guard_msgs in
#eval claimShape ``OnceInitCalls.coldChar.certified.refines_initial_closed

/-- info: (some `CertiLean.EndToEnd.OnceInitialRefines, true) -/
#guard_msgs in
#eval claimShape ``OnceInitCalls.coldChar.certified.refines_initial

/-- info: (some `CertiLean.EndToEnd.OnceInitialRefines, false) -/
#guard_msgs in
#eval claimShape ``OnceInitCalls.coldDrop.certified.refines_initial_closed

/-- info: (true, false) -/
#guard_msgs in
#eval show Lean.CoreM (Bool × Bool) from do
  let env ← Lean.getEnv
  return (env.contains `OnceInitCalls.coldFloat.certified.refines_initial,
    env.contains `OnceInitCalls.coldFloat.certified.refines_initial_closed)

/-- info: (some `CertiLean.EndToEnd.OnceInitialRefines, false) -/
#guard_msgs in
#eval claimShape ``OnceInitCalls.useConst.certified.refines_initial_closed

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms OnceInitCalls.coldChar.certified.refines_initial_closed
  OnceInitCalls.coldDrop.certified.refines_initial_closed
  OnceInitCalls.useConst.certified.refines_initial_closed

/-- The premise `OnceInitRefines` of the cold claims of `coldChar`, with the stored value `'a'`
(the scalar `97`), from the theorem of the call route on the initializer alone. -/
example : OnceInitRefines OnceInitCalls.coldChar.certified.program
    OnceInitCalls.coldChar.certified.init._closed_0.certified.function (.scalar (.uint32 97)) :=
  .of_computes_scalar rfl (OnceInitCalls.coldChar.certified.init._closed_0.certified.computes _ ())

/-- info: true -/
#guard_msgs in
#eval show Lean.CoreM Bool from do
  return (← Lean.getEnv).contains <|
    `OnceInitCalls.useConst.certified.init._closed_0.certified.callee ++
      `OnceInitCalls.constWord._redArg.computes
