/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Exact.Counts
public import CertiLean.Contract.Panic
public import CertiLean.Contract.ThunkGet

/-!
# The contracts of panics and thunks have one outcome

`lean_panic_fn` and `lean_thunk_get_own`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

instance : panicEntry.Exact :=
  .of_one fun {_ args m out out' v v'} first second => by
    obtain ⟨message, text, middle, rfl, -, count, drop⟩ := first
    obtain ⟨message', text', middle', same, -, count', drop'⟩ := second
    obtain ⟨rfl, rfl⟩ : v = v' ∧ message = message' := by simpa using same
    obtain rfl := count.functional count'
    exact ⟨rfl, drop.functional drop'⟩

instance : thunkGetEntry.Exact :=
  .of_one fun first second => by
    obtain ⟨b, rfl, read, count⟩ := first
    obtain ⟨b', same, read', count'⟩ := second
    obtain rfl : b = b' := by simpa using same
    obtain rfl := Option.some.inj (read.symm.trans read')
    exact ⟨rfl, count.functional count'⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
