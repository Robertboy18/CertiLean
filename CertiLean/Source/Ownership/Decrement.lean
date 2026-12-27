/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Holds

/-!
# An accepted `dec` of a reference takes one of its tokens

`Source.Ownership.check` gives every variable its tokens and accepts a `dec x` of a variable that
holds references (kind `owned` or `borrowed`, `takesToken`) only when `x` holds a token, which the
`dec` takes. `checkCodeWithFuel_dec_takes` states this for every program: the checker's acceptance
of a `dec x`, at any count, check and persistent flags and object count, of a variable that
`takesToken`, gives a kind with one token less, which again `takesToken`, from which the checker
accepts the rest of the body.
`checkCodeWithFuel_decrement` (`Ownership/Holds.lean`) is the inversion for every kind; at a
variable that `takesToken` only its first case is possible.

`Holds.check_dec_takes` is the step a route needs at such a `dec x`, for every program: from
`Holds` before it and a counted decrement of the value of `x` that is not persistent, at every
known object count (not necessarily the one of the code), the checker
accepts the rest of the body from a state for which `Holds` holds after the decrement, so the
reference the `dec` drops is one of the tokens the checker state holds.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- A kind that holds references (`takesToken`) is not `persistent`. -/
theorem beq_persistent_of_takesToken {kind : Kind} (h : takesToken kind = true) :
    (kind == .persistent) = false := by
  cases kind <;> first | rfl | simp [takesToken] at h

/-- An accepted `dec x` of a variable whose kind holds references takes one of its tokens: the
rest of the body is accepted from the state where `x` has a kind with one token less, which again
holds references. -/
theorem checkCodeWithFuel_dec_takes {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {x : FVarId} {count : Nat} {check persistent : Bool} {objects : Option Nat}
    {next : Code .impure} {out : Out} {var : Var} (hget : state.get? x = some var)
    (htakes : takesToken var.kind = true)
    (h : checkCodeWithFuel (fuel + 1) ctx state
      (.dec x count check persistent objects next) = .ok out) :
    ∃ var', var'.kind.tokens + 1 = var.kind.tokens ∧ takesToken var'.kind = true ∧
      checkCodeWithFuel fuel ctx (state.set x var') next = .ok out := by
  simp only [checkCodeWithFuel, bind, Except.bind, require] at h
  split at h
  · cases h
  · rename_i hcount
    split at hcount
    · split at h
      · cases h
      · rename_i var0 hlookup
        obtain rfl : var0 = var := Option.some.inj ((get?_of_lookup hlookup).symm.trans hget)
        split at h
        · rename_i hkind
          simp [hkind, takesToken] at htakes
        · cases h
        · split at h
          · cases h
          · rename_i var1 hreference
            obtain rfl : var1 = var0 :=
              Option.some.inj ((get?_of_requireCounted hreference).symm.trans hget)
            split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · rename_i hpersistent
                  simp [beq_persistent_of_takesToken htakes] at hpersistent
                · split at h
                  · cases h
                  · rename_i hconsume
                    obtain ⟨var2, hget2, ⟨-, hfalse, -⟩ | ⟨var3, htokens, -, htakes3, rfl⟩⟩ :=
                      consume_eq_ok hconsume
                    · rw [hget] at hget2
                      cases hget2
                      simp [htakes] at hfalse
                    · rw [hget] at hget2
                      cases hget2
                      exact ⟨var3, htokens, htakes3, h⟩
    · cases hcount

/-- At a `dec x` that the checker accepts, of a variable whose kind holds references, a counted
decrement of the value of `x` that is not persistent, at every known object count, keeps
`Holds`: the checker accepts the rest of the body from a state for which `Holds` holds after the
decrement. -/
theorem Holds.check_dec_takes {fuel : Nat} {ctx : Ctx} {state : Ownership.State}
    {frame : List Runtime.Value} {logical counted counted' : Runtime.State}
    (h : Holds state frame [] logical counted) {x : FVarId} {count : Nat}
    {check persistent : Bool} {objects : Option Nat} {next : Code .impure} {out : Out}
    {value : Runtime.Value} {var : Var} (hget : state.get? x = some var)
    (htakes : takesToken var.kind = true)
    (haccept : checkCodeWithFuel (fuel + 1) ctx state
      (.dec x count check persistent objects next) = .ok out)
    (hread : logical.read x = some value) {knownObjects : Option Nat}
    (hdecrement : ReferenceDecrement value count check false knownObjects counted counted') :
    ∃ state', checkCodeWithFuel fuel ctx state' next = .ok out ∧
      Holds state' frame [] logical counted' :=
  let ⟨_, htokens, _, hnext⟩ := checkCodeWithFuel_dec_takes hget htakes haccept
  h.check_decrement hget htokens hnext hread hdecrement

end CertiLean.Source.Ownership.Invariant
