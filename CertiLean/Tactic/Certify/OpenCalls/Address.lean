/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.OpenCalls.Interface
public import CertiLean.Tactic.Certify.Address.Bindings

/-!
# An address read among the imports of a caller

The address operation uses the very same cast and placement model as
the standalone address proof. It is never treated as a pure function
of the object contents. Observations of new blocks remain outside the
domain of this read.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls

open Lean CertiLean CertiLean.EmitC
open CertiLean.Tactic.Header.Inline.ObjectBody (object size)

/-- The actual declaration of the borrowed LP64 pointer observation. -/
def address : Import :=
  ⟨``ptrAddrUnsafe, "lean_ptr_addr", [true, false], [object], size, some ``USize, false⟩

/-- Use the checked placement to interpret the cast at the original entry. -/
def observe (p : Address.Placement) (origin : BlockAllocation) : Implementation :=
  ⟨Address.Step p origin, (Address.entry p).rule, (Address.entry p).parts⟩

/-- No new runtime hypothesis is needed for the cast when other imports
occur in the file. Its domain is the one from the checked address call. -/
theorem observe_agrees (p : Address.Placement) (origin : BlockAllocation) :
    Agrees origin address (observe p origin) where
  effect _ _ _ _ h := by
    obtain rfl := Address.unchanged (p := p) (base := origin) h
    exact ⟨.refl _, CertiLean.Runtime.State.keepsConstructors_law.refl _⟩
  frame _ _ _ _ h := by
    obtain rfl := Address.unchanged (p := p) (base := origin) h
    exact fun _ => rfl
  typed := by
    rintro ty type _ _ _ _ ⟨_, x, _, _, _, rfl⟩
    change ty = .const ``USize [] at type
    subst ty
    exact .scalar (.usize x)
  refines h := by
    intro _ _ _ _ _ _ fixed
    exact Address.refines (p := p) fixed h

end CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls
