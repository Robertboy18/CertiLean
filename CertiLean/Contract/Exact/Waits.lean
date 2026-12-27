/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Exact.Counts
public import CertiLean.Contract.WaitCall

/-!
# The contracts of the calls that wait for a task have one outcome

`lean_task_get_own`, `lean_io_wait`, `lean_io_wait_any` and `lean_option_get_or_block` have one result and one memory
from the moment when the value is there, for the calling thread alone (`WaitCall.det`): the walk through a list of
tasks stops at one value (`WaitCall.First.unique`), and the last reference to a task has one release
(`WaitCall.LastTask.not_decrement`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.WaitCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Runtime (SpecialTag)
open CertiLean.Runtime.RcModel (decRefCold)
open CertiLean.Source.Model (WaitOp)

variable {m out out' : Memory.State} {a t : Block} {r r' : Value}

/-- A task has one value. -/
theorem Finished.unique (left : Finished m t r) (right : Finished m t r') : r = r' :=
  Option.some.inj (left.value.symm.trans right.value)

/-- The walk through a list of tasks finds one value. -/
theorem First.unique {l : Value} (left : First m r l) (right : First m r' l) : r = r' := by
  induction left with
  | here head found =>
    cases right with
    | here head' found' =>
      cases Option.some.inj (head.symm.trans head')
      exact found.unique found'
    | later head' _ empty =>
      cases Option.some.inj (head.symm.trans head')
      exact absurd (Option.some.inj (found.value.symm.trans empty)) found.there
  | later head _ empty next _ ih =>
    cases right with
    | here head' found' =>
      cases Option.some.inj (head.symm.trans head')
      exact absurd (Option.some.inj (found'.value.symm.trans empty)) found'.there
    | later _ _ _ next' rest =>
      cases Option.some.inj (next.symm.trans next')
      exact ih rest

/-- An object that the loop of `lean_dec_ref_cold` frees is not a task. -/
private theorem other_tag {todo : List Block} (run : RefCountRuntimeLayer.Cascade m (t :: todo) out) :
    ∃ tag, tag ≠ SpecialTag.encode .task ∧ tag < UInt32.size ∧ TagAt m t tag := by
  have task : SpecialTag.encode .task = 252 := rfl
  have size : UInt32.size = 4294967296 := rfl
  cases run with
  | next release =>
    cases release with
    | @intro tag _ _ _ _ read fit =>
      have : CertiLean.RuntimeLimits.lean64.maxCtorTag = 243 := rfl
      exact ⟨tag, by omega, by omega, read⟩
  | mpz release => cases release with | intro read => exact ⟨SpecialTag.encode .mpz, by decide, by decide, read⟩
  | closure release =>
    cases release with | intro read => exact ⟨SpecialTag.encode .closure, by decide, by decide, read⟩
  | array release => cases release with | intro read => exact ⟨SpecialTag.encode .array, by decide, by decide, read⟩
  | scalar release =>
    obtain ⟨tag, kinds, read⟩ := release.tag
    exact ⟨tag, by omega, by omega, read⟩
  | cell release =>
    cases release with
    | @intro kind _ _ _ _ cell read =>
      cases kind <;> cases cell
      · exact ⟨SpecialTag.encode .thunk, by decide, by decide, read⟩
      · exact ⟨SpecialTag.encode .ref, by decide, by decide, read⟩

/-- The last reference to a task has one release. -/
theorem LastTask.functional (left : LastTask t r m out) (right : LastTask t r m out') : out = out' := by
  obtain ⟨_, _, -, -, -, -, dropped, freed⟩ := left
  obtain ⟨_, _, -, -, -, -, dropped', freed'⟩ := right
  cases dropped.functional dropped'
  exact Option.some.inj (freed.symm.trans freed')

/-- `DecrementWord` has no outcome for the last reference to a task. -/
theorem LastTask.not_decrement (last : LastTask t r m out) :
    ¬ DecrementWord m (.pointer t Offset.zero) out' := by
  obtain ⟨rc, _, count, one, full, -⟩ := last
  have cold : decRefCold rc = none := by
    rcases one with one | one
    · obtain rfl : rc = 1 := Int32.toInt_inj.mp (one.trans (by decide))
      decide
    · obtain rfl : rc = -1 := Int32.toInt_inj.mp (one.trans (by decide))
      decide
  rintro (⟨_, same, -⟩ | ⟨_, same, step⟩)
  · cases same
  cases same
  cases step with
  | decrement count' above =>
    cases DecRef.CountAt.unique count count'
    rw [Int32.le_iff_toInt_le, Int32.toInt_one] at above
    omega
  | persistent count' =>
    cases DecRef.CountAt.unique count count'
    rw [Int32.toInt_zero] at one
    omega
  | cold _ _ _ release =>
    cases release with
    | retained count' kept =>
      cases DecRef.CountAt.unique count count'
      rw [cold] at kept
      cases kept
    | counted count' kept =>
      cases DecRef.CountAt.unique count count'
      rw [cold] at kept
      cases kept
    | released _ _ run =>
      obtain ⟨_, other, small, read⟩ := other_tag run
      have tagRead := full.header.tagRead
      unfold TagAt Memory.dereference at read
      unfold Memory.dereference at tagRead
      exact other (RefCountRuntimeLayer.ofNat_inj_of_lt small (by decide)
        (Value.int.inj (Option.some.inj (read.symm.trans tagRead))))

/-- The new reference to the value and the release of the object that it leaves have one outcome. -/
theorem Leaves.functional (left : Leaves a r m out) (right : Leaves a r m out') : out = out' := by
  obtain ⟨_, raised, left⟩ := left
  obtain ⟨_, raised', right⟩ := right
  cases raised.functional raised'
  rcases left with left | left <;> rcases right with right | right
  · exact left.functional right
  · exact absurd left right.not_decrement
  · exact absurd right left.not_decrement
  · exact left.functional right

/-- **Each of the four functions has one outcome** from the moment when the value is there, for the calling thread
alone. -/
theorem det (op : WaitOp) (ghost : MpzGhost) : Det ((entry op).rule ghost) := by
  intro args m v v' out out' left right
  have get (left : Get args m v out) (right : Get args m v' out') : v = v' ∧ out = out' := by
    obtain ⟨_, rfl, found, left⟩ := left
    obtain ⟨_, eq, found', right⟩ := right
    cases eq
    cases found.unique found'
    exact ⟨rfl, left.functional right⟩
  cases op with
  | get => exact get left right
  | wait => exact get left right
  | any =>
    obtain ⟨_, rfl, found, left⟩ := left
    obtain ⟨_, eq, found', right⟩ := right
    cases eq
    cases found.unique found'
    exact ⟨rfl, left.functional right⟩
  | option =>
    obtain ⟨_, rfl, load, left⟩ := left
    obtain ⟨_, eq, load', right⟩ := right
    cases eq
    cases Option.some.inj (load.symm.trans load')
    exact ⟨rfl, left.functional right⟩

instance entry_exact {op : WaitOp} : (entry op).Exact :=
  .of_one fun first second => det op _ first second

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.WaitCall
