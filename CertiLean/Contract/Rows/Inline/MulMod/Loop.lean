/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.MulMod.Pass

/-! The portable multiplication loop terminates by halving the multiplier.
Both modular sums stay reduced, so at loop exit the accumulator agrees
with the invariant as an ordinary natural number. -/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.MulMod

open CertiLean.CompCert.V318 ClightSemantics Concrete
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline

variable {p : CheckedProgram} {rt : Runtime.Interface}
  {locals : LocalEnvironment (clightModel p rt)}
  {temps : TempEnvironment (clightModel p rt)} {mem : Memory.State}
  {f : Frame locals} {a b m r : UInt64}

/-- The final summand no longer matters once the multiplier reaches zero. -/
theorem Holds.loop (h : Holds f mem ⟨a, b, m, some r⟩) (ha : a < m) (hr : r < m) :
    ∃ last value, Writes f temps mem MulMod.loop ⟨last, 0, m, some value⟩ ∧
      value.toNat = pending a b r m := by
  generalize hb : b.toNat = n
  induction n using Nat.strongRecOn generalizing a b r mem with
  | ind n ih =>
    obtain ⟨_, eval, test⟩ := h.test (temps := temps)
    by_cases empty : b = 0
    · subst b
      refine ⟨a, r, ⟨mem, .loopBreak (.sequenceBreak (.ifThenElse eval test ?_)), h⟩,
        (finished a hr).symm⟩
      exact .break
    · have nz : b.toNat ≠ 0 := fun eq => empty (UInt64.toNat_inj.mp eq)
      obtain ⟨next, run, h'⟩ := h.pass (temps := temps)
      obtain ⟨last, value, ⟨final, rest, stored⟩, value_eq⟩ := ih (b.toNat / 2)
        (by omega) h' (double_lt ha) (accumulate_lt ha hr) (half b)
      refine ⟨last, value,
        ⟨final, .loopNext (.sequence (.ifThenElse eval test ?_) run)
          (Or.inl rfl) .skip rest, stored⟩,
        value_eq.trans (advance ha hr)⟩
      rw [decide_eq_true empty]
      exact .skip

/-- Reduce the initial summand and initialize the fourth slot before
the loop. This path is reached only for nonzero modulus. -/
theorem Holds.start (h : Holds f mem ⟨a, b, m, none⟩) (hm : m ≠ 0) :
    ∃ final, Runs (clightModel p rt) locals uint64Type MulMod.start temps mem
      (.returned (.long (a.mulMod b m)) final) := by
  have eval : EvalExpr (clightModel p rt) locals temps mem
      (.binary .mod Slot.a.read Slot.modulus.read uint64Type) (.long (a % m)) :=
    .binary (h.read .a rfl) (h.read .modulus rfl) (remainder a m hm mem)
  obtain ⟨next, reduce, h'⟩ :=
    h.store .a eval (UIntWidth.uint64.castedValue _ mem)
  have zero : EvalExpr (clightModel p rt) locals temps next ScalarClight.zero (.int 0) :=
    .constInt
  obtain ⟨_, init, h''⟩ := h'.store .result zero (zero_cast _)
  have pos : 0 < m.toNat := Nat.zero_lt_of_ne_zero (fun eq => hm (UInt64.toNat_inj.mp eq))
  have reduced : a % m < m := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_mod]
    exact Nat.mod_lt _ pos
  obtain ⟨_, v, ⟨final, run, stored⟩, value⟩ := Holds.loop (temps := temps) (b := b) (r := 0)
    h'' reduced (UInt64.lt_iff_toNat_lt.mpr pos)
  have answer : v = a.mulMod b m := UInt64.toNat_inj.mp (value.trans (initial a b hm))
  subst v
  exact ⟨final, .sequence reduce (.sequence init (.sequence run
    (.returnSome (stored.read .result rfl) (UIntWidth.uint64.castedValue _ final))))⟩

end CertiLean.Tactic.Header.Inline.MulMod
