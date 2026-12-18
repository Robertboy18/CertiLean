/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Ownership.ResetSwitchRun
import CertiLeanTest.Ownership.ReuseRun

/-!
# An instance of the runs of the reset switch with carried facts

`resetCode_switchWith`: `Exec.resetSwitchWith` on the counted run `resetCode_exec` of `resetCode`
(`tests/CertiLeanTest/Ownership/ReuseRun.lean`), in the model of
`Primitives.withConcreteReferenceEffects` (`withConcreteReferenceEffects_refines`), with the fast
fact "no field left, `p` reads `.heap 0` and `c` reads `0`". The cell of `p` has count 1, so the
fast arm runs and the jump binds the parameters of `resetJoin` to `[.heap 0, .scalar (.uint8 0)]`.
-/

namespace CertiLeanTest.Ownership.ResetSwitchRun

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source.Ownership
open CertiLeanTest.Ownership.Invariant CertiLeanTest.Ownership.ReuseRun

/-- `Exec.resetSwitchWith` on `resetCode_exec`: the fast arm reaches the jump at a state in which
`p` reads `.heap 0`, with the parameters of `resetJoin` bound to `[.heap 0, .scalar (.uint8 0)]`,
and the run continues with the body `unreach`. -/
theorem resetCode_switchWith (primitives : Primitives) (joins : JoinEnv) :
    ∃ atJump atEntry : Runtime.State,
      atJump.read (uniqFVarId 1) = some (.heap 0) ∧
      bindParams (Runtime.model primitives.withConcreteReferenceEffects) [tokenParam, flagParam]
        [.heap 0, .scalar (.uint8 0)] atJump = some atEntry ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) (joins.insert resetJoin)
        atEntry (.unreach (.const `obj [])) (.unreachable twoCellEntry) := by
  obtain ⟨atJump, atEntry, arm, hbody⟩ :=
    Exec.resetSwitchWith (withConcreteReferenceEffects_refines primitives) (object := outerCell)
      (fast := fun pairs state => pairs = [] ∧ state.read (uniqFVarId 1) = some (.heap 0) ∧
        state.read checkId = some (.scalar (.uint8 0)))
      (slow := fun _ _ => True) (slowDone := fun _ => True)
      resetSwitchOf?_resetCode (resetCode_exec primitives joins) twoCell_read_p rfl
      (fun _ => ⟨rfl, (State.read_write_of_name_ne _ _ _ _ (by decide)).trans twoCell_read_p,
        by simp [ReuseRun.resetSwitch, State.read, State.write]⟩)
      (fun holds _ _ _ => nomatch holds.1) (fun _ => trivial) (fun _ _ _ => trivial)
      (fun _ _ _ => trivial)
  rcases arm with ⟨_, token, flag, ⟨-, hp, hc⟩, htoken, hflag, hbind⟩ | ⟨hshared, -⟩
  · obtain rfl := Option.some.inj (htoken.symm.trans hp)
    obtain rfl := Option.some.inj (hflag.symm.trans hc)
    exact ⟨atJump, atEntry, hp, hbind, hbody⟩
  · exact absurd hshared (by decide)

end CertiLeanTest.Ownership.ResetSwitchRun
