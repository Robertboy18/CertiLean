/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureSharedReached
import CertiLean.Runtime.RefCount.ReleaseRun

/-!
# The source release of a shared root

`ClosureSharedReached.exists_free` (`EndToEnd/Closing/ClosureSharedReached.lean`) frees the head
root of a `ClosureSharedReached` at every source release of it to the empty worklist. This module
gives that release, for every program:

* `ClosureSharedReached.exists_release`: from every `ClosureSharedReached` whose roots start with
  an object, while `1 + increments < 2 ^ 31`, the release of the object, with the recursive release
  of every owned child that its count frees, runs to the empty worklist
  (`ReleaseReady.exists_release`), and the final state agrees with the start state at every
  address that the object does not reach.
-/

namespace CertiLean.EndToEnd

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

section Shared

variable {projectionIds : ProjectionHeaderClight.Identifiers} {program : CheckedProgram}
  {code : Name → Value} {closures : Bool} {increments : Nat} {allocation : BlockAllocation}
  {state : CertiLean.Runtime.State} {memory : Memory.State}

/-- **A shared root has a source release, framed.** From every `ClosureSharedReached` whose roots
start with the object at `address`, while `1 + increments < 2 ^ 31`, the release of the object runs
to the empty worklist (`ReleaseReady.exists_release` at the source state of the caller conditions
and the worklist of `ClosureSharedReached.argumentsReady`), and the final state agrees with the
start state at every address that the object does not reach. With
`ClosureSharedReached.exists_free` this release frees the root. -/
theorem ClosureSharedReached.exists_release {address : CertiLean.Runtime.Address}
    {rest : List CertiLean.Runtime.Value}
    (reached : ClosureSharedReached projectionIds program code closures increments allocation state
      memory (.heap address :: rest))
    (fits : 1 + increments < 2 ^ 31) :
    ∃ later, CertiLean.Runtime.SynchronousRelease [.heap address] state [] later ∧
      ∀ target, ¬ CertiLean.Runtime.Reaches state [.heap address] target →
        later.heap target = state.heap target := by
  obtain ⟨relation, -, -⟩ := reached.ready
  have head := (reached.argumentsReady fits).1.sub (worklist' := [.heap address]) fun value => by
    simp only [List.count_cons, List.count_nil]
    exact Nat.add_le_add_right (Nat.zero_le _) _
  exact CertiLean.Runtime.ReleaseReady.exists_release _ (Nat.le_refl _) relation.sourceWellFormed
    head fun _ member => by rw [List.mem_singleton.1 member]; trivial

end Shared

end CertiLean.EndToEnd
