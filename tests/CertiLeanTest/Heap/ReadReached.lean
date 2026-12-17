/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.ReadReached
import CertiLeanTest.Heap.CoveredGroundRead

/-!
# The claim of owned reads from the memories reached from an initial world with statics

`greetIf` (`CertiLeanTest.Heap.CoveredGroundRead`) reads the constant `greeting` and is certified
by the owned reads of the covered read route: its `refines` is a counted signature at which
`ReadCallRefines true` holds, at every value of the reads. `ReadCallRefines.staticReached` gives the
same claim from every memory reached from an initial world with statics (`ReadCallReached true`),
whose counted call has no premise on the counts, the relation or the validity of that memory. This
is one example; the theorem is the library theorem for every program, module, table, name and
counted signature. Certify states it as `greetIf.certified.refines_reached`, the claim that the report
reads.
-/

namespace CertiLeanTest.Heap.ReadReached

open CertiLean
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLeanTest.Heap.CoveredGroundRead

/-- `refines` of `greetIf` from every memory reached from an initial world with statics, at every
value of the reads (`ReadCallRefines.staticReached` at its counted signature). -/
theorem greetIf_staticReached :
    type_of% fun value typed => (greetIf.certified.refines value typed).imp fun _ claim =>
      (⟨claim.1, claim.2.1, claim.2.2.1, ReadCallRefines.staticReached claim.2.2.2⟩ :
        _ ∧ _ ∧ _ ∧ ReadCallReached _ _ _ _ _ _ _ _ _) :=
  fun value typed => (greetIf.certified.refines value typed).imp fun _ claim =>
    ⟨claim.1, claim.2.1, claim.2.2.1, ReadCallRefines.staticReached claim.2.2.2⟩

-- `greetIf_staticReached` states `ReadCallReached true`, not `ReadCallRefines`.
run_meta do
  let type := (← Lean.getConstInfo ``greetIf_staticReached).type
  unless (type.find? (·.isConstOf ``ReadCallReached)).isSome &&
      (type.find? (·.isConstOf ``ReadCallRefines)).isNone do
    throwError "greetIf_staticReached is not stated in ReadCallReached alone"

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms greetIf_staticReached

-- Certify adds that claim as `refines_reached` to the functions of owned reads (`greetIf`,
-- `pickFlag`, `pickBigX`), stated in `ReadCallReached` alone, and none to `nameIf`, of borrowed
-- reads.
run_meta do
  let env ← Lean.getEnv
  for f in [``greetIf, ``pickFlag, ``pickBigX] do
    let some info := env.find? (f ++ `certified ++ `refines_reached)
      | throwError "{f}.certified.refines_reached is missing"
    unless (info.type.find? (·.isConstOf ``ReadCallReached)).isSome &&
        (info.type.find? (·.isConstOf ``ReadCallRefines)).isNone do
      throwError "{f}.certified.refines_reached is not stated in ReadCallReached alone"
  if env.contains (``nameIf ++ `certified ++ `refines_reached) then
    throwError "nameIf.certified.refines_reached exists"

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms greetIf.certified.refines_reached

end CertiLeanTest.Heap.ReadReached
