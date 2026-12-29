/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# The initializer of an object once cell that reads tagged statics

`pairU x` is `(x, some 7)` at `Option UInt32`: the compiler extracts `some 7` into the closed term
`pairU._closed_0`, whose body reads the static `pairU._closed_0._boxed_const_1`, the boxed
`UInt32` literal that the module initializer stores, and returns `some` of it. The body of `pairU`
reads `_closed_0` through its object once cell (`lean_obj_once`). certify states the cold claim
`refines_cold` of the read, and, since the body of the closed term reads ground statics, the
declarations of its initializer on the static route (`Tactic.Certify.Once.staticInitRefines`:
`statics`, `body_ready` and `refines`, `StaticCallRefines` at every value of the statics) and the
principal claim `refines_static_closed`: `OnceCellsCallRefinesWarm` from every caller world that
places the statics (`StaticValues.Placed`), with the cell cold or warm, at every stored object of
the read and every value of the statics that is a tagged scalar at each of them.

The examples check the shape of `refines_static_closed`; that its premise `tagged` holds at the
value `.tagged 7` of every static (`tagged_seven`), so the claim applies at that value
(the example after it); that it is the principal claim of `pairU`; that `pairF`,
whose closed term reads the boxed `Float` literal, a heap object, gets no `refines_static_closed`;
that `leastChar`, the shape of `Char.instLeast?` of Init.Data.Range.Polymorphic.Char, gets it; and
that `least8`, the shape of `Int8.instLeast?` of Init.Data.Range.Polymorphic.SInt, whose closed
term boxes the scalar once cell of `Int8.minValue` instead of reading a static, does not.
-/

open Lean
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd

namespace CertiLeanTest.Certify.OnceInitStatic

/-- A pair of `x` and the closed term `some 7` at `UInt32`. -/
def pairU (x : Nat) : Nat × Option UInt32 := (x, some 7)

/-- A pair of `x` and the closed term `some 1.5` at `Float`. -/
def pairF (x : Nat) : Nat × Option Float := (x, some 1.5)

/- The principal claim of `pairU` is `refines_static_closed` (`certifyDeclaration`, in a copy
of the environment). -/
/-- info: CertiLeanTest.Certify.OnceInitStatic.pairU.certified.refines_static_closed -/
#guard_msgs (drop warning, all) in
run_cmd do
  let saved ← getEnv
  let result ← Elab.Command.liftTermElabM
    (CertiLean.Tactic.Certify.certifyDeclaration ``pairU).run
  setEnv saved
  match result with
  | .ok certified => logInfo m!"{certified.refines}"
  | .error rejection => logInfo m!"{rejection.phase}: {rejection.reason}"

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pairU

/- `refines_static_closed` of `pairU` binds the map of stored values, its two premises at
`_closed_0` (its IR type, an object), the values of the statics and their premise `tagged`, and
concludes `OnceCellsCallRefinesWarm`. -/
run_meta do
  let info ← getConstInfo ``pairU.certified.refines_static_closed
  Meta.forallTelescope info.type fun xs body => do
    unless xs.size == 5 && body.isAppOf ``OnceCellsCallRefinesWarm do
      throwError "unexpected statement of refines_static_closed: {info.type}"

/-- The premise `tagged` of `refines_static_closed` of `pairU` at the value `.tagged 7` of every
static. -/
theorem tagged_seven : ∀ name ∈ [`CertiLeanTest.Certify.OnceInitStatic.pairU._closed_0._boxed_const_1],
    (∃ payload, (⟨pairU.certified.init._closed_0.certified.statics, fun _ => .tagged 7⟩ :
        StaticValues).stored name = some (.tagged payload)) ∧
      pairU.certified.init._closed_0.certified.input.declaration.name ≠ name := by
  intro name member
  obtain rfl := List.mem_singleton.mp member
  exact ⟨⟨7, StaticValues.stored_of_mem (List.mem_singleton.mpr rfl)⟩, by decide⟩

/-- `refines_static_closed` of `pairU` at the value `.tagged 7` of every static: the claim from
every caller world that places the statics at that value. -/
example (value : Name → CertiLean.Runtime.Value)
    (typed : GeneratedValueType (value `CertiLeanTest.Certify.OnceInitStatic.pairU._closed_0)
      (.const `tobj []))
    (stored : (value `CertiLeanTest.Certify.OnceInitStatic.pairU._closed_0).IsObject) :=
  pairU.certified.refines_static_closed value typed stored _ tagged_seven

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pairF

/- The closed term of `pairF` reads the boxed `Float` literal, a heap object, not a tagged
scalar (`taggedBoxCheck` rejects its body): certify states its cold claim `refines_cold` and no
`refines_static_closed`. -/
run_meta do
  let env ← getEnv
  unless env.contains ``pairF.certified.refines_cold do
    throwError "no cold claim at the object once read of pairF"
  if env.contains `CertiLeanTest.Certify.OnceInitStatic.pairF.certified.refines_static_closed then
    throwError "a refines_static_closed claim at the closed term of pairF"

/-- The shape of `Char.instLeast?`: the closed term `some '\x00'`. -/
def leastChar : Option Char := some '\x00'

/-- The shape of `Int8.instLeast?`: the closed term `some Int8.minValue`. -/
def least8 : Option Int8 := some Int8.minValue

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean leastChar

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean least8

/-- The shape of `Int16.instLeast?`: the closed term `some Int16.minValue`. -/
def least16 : Option Int16 := some Int16.minValue

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean least16

/-- The shape of `Int32.instLeast?`: the closed term `some Int32.minValue`. -/
def least32 : Option Int32 := some Int32.minValue

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean least32

/-- The shape of `Int64.instLeast?`: the closed term `some Int64.minValue`. -/
def least64 : Option Int64 := some Int64.minValue

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean least64

-- Both getters retain the refinement and also recover the exact source value.
/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms leastChar.certified.refines leastChar.certified.total
  least32.certified.refines least32.certified.total

/- The body of `leastChar` is the object once read of its closed term, whose body reads the static
of the boxed `Char` literal, a tagged scalar: certify states `refines_static_closed`.
The closed term of `least8` boxes the value of the scalar once cell `least8._closed_1`, not a
static: certify states its cold claim and no `refines_static_closed`. The initializer of that
scalar cell reads the scalar once cell `least8._closed_0`, the literal `Int8.ofNat 128`, whose
initializer the call route takes at the node of `lean_int8_of_nat` of the inline-closure header:
certify states the object claim from the initial memory over object and scalar cells
(`refines_initial_nested`, `EndToEnd.OnceObjectScalarRefines` at depth 3), and the same at
`least16`. The closed terms of `least32` and `least64` read the compiler's boxed constant of the
value, not a scalar once cell, so their initializers read no once cell and this claim does not
apply there. -/
run_meta do
  let env ← getEnv
  unless env.contains ``leastChar.certified.refines_static_closed do
    throwError "no refines_static_closed claim at the closed term of leastChar"
  unless env.contains ``least8.certified.refines_cold do
    throwError "no cold claim at the object once read of least8"
  if env.contains `CertiLeanTest.Certify.OnceInitStatic.least8.certified.refines_static_closed then
    throwError "a refines_static_closed claim at the closed term of least8"
  for f in [``least8, ``least16] do
    let some info := env.find? (f ++ `certified ++ `refines_initial_nested)
      | throwError "no refines_initial_nested claim at {f}"
    unless info.type.getAppFn.constName? == some ``CertiLean.EndToEnd.OnceObjectScalarRefines do
      throwError "the claim of {f} is not OnceObjectScalarRefines"
    unless info.type.getAppArgs[1]? == some (mkNatLit 3) do
      throwError "the claim of {f} is not at depth 3"

end CertiLeanTest.Certify.OnceInitStatic
