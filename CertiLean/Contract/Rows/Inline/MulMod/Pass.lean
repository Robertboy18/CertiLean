/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.MulMod.Arithmetic
public import CertiLean.Contract.Rows.Inline.MulMod.Frame
public import CertiLean.Contract.Rows.Inline.MulMod.Operations

/-! A single pass of the loop, including the two possible stores of a
modular sum. They share the same inlined conditional and proof. -/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.MulMod

open CertiLean.CompCert.V318 ClightSemantics Concrete
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline

variable {p : CheckedProgram} {rt : Runtime.Interface}
  {locals : LocalEnvironment (clightModel p rt)}
  {temps : TempEnvironment (clightModel p rt)} {mem : Memory.State}
  {f : Frame locals} {w : Words} {a b m r : UInt64}

/-- A statement runs to completion with the indicated final words. -/
def Writes (f : Frame locals) (temps : TempEnvironment (clightModel p rt)) (mem : Memory.State)
    (s : Clight.Statement) (after : Words) : Prop :=
  ∃ next, Runs (clightModel p rt) locals uint64Type s temps mem (.normal temps next) ∧
    Holds f next after

theorem Holds.add (h : Holds f mem w) (x : Slot) {v : UInt64} (known : w.get x = some v) :
    Writes f temps mem (addInto x) (w.set x (addMod v w.a w.modulus)) := by
  obtain ⟨c, test, chosen⟩ := ge (p := p) (rt := rt) v (w.modulus - w.a) mem
  have read := h.read (temps := temps) x known
  have arg := h.read (temps := temps) .a (v := w.a) rfl
  have diff : EvalExpr (clightModel p rt) locals temps mem gap (.long (w.modulus - w.a)) :=
    .binary (h.read .modulus rfl) arg (minus _ _ _)
  have guard : EvalExpr (clightModel p rt) locals temps mem
      (.binary .greaterEqual x.read gap signedIntType) c := .binary read diff test
  unfold addMod
  split
  · rename_i yes
    have eval : EvalExpr (clightModel p rt) locals temps mem
        (.binary .sub x.read gap uint64Type) (.long (v - (w.modulus - w.a))) :=
      .binary read diff (minus _ _ _)
    obtain ⟨next, run, after⟩ := h.store x eval (UIntWidth.uint64.castedValue _ mem)
    refine ⟨next, .ifThenElse guard chosen ?_, after⟩
    rw [decide_eq_true yes]
    exact run
  · rename_i no
    have eval : EvalExpr (clightModel p rt) locals temps mem
        (.binary .add x.read Slot.a.read uint64Type) (.long (v + w.a)) :=
      .binary read arg (plus _ _ _)
    obtain ⟨next, run, after⟩ := h.store x eval (UIntWidth.uint64.castedValue _ mem)
    refine ⟨next, .ifThenElse guard chosen ?_, after⟩
    rw [decide_eq_false no]
    exact run

theorem Holds.test (h : Holds f mem w) :
    ∃ v, EvalExpr (clightModel p rt) locals temps mem nonzero v ∧
      (clightModel p rt).boolValue v signedIntType mem = some (decide (w.b ≠ 0)) := by
  obtain ⟨v, eval, choice⟩ := neZero (p := p) (rt := rt) w.b mem
  exact ⟨v, .binary (h.read .b rfl) .constInt eval, choice⟩

theorem Holds.accumulate (h : Holds f mem ⟨a, b, m, some r⟩) :
    Writes f temps mem (.ifThenElse low (addInto .result) .skip)
      ⟨a, b, m, some (MulMod.accumulate a b r m)⟩ := by
  have eval : EvalExpr (clightModel p rt) locals temps mem low (.long (b &&& 1)) :=
    .binary (h.read .b rfl) .constInt (bit _ _)
  have test := truth (p := p) (rt := rt) (b &&& 1) mem
  unfold MulMod.accumulate
  split
  · rename_i zero
    refine ⟨mem, .ifThenElse eval test ?_, h⟩
    rw [decide_eq_false (fun h : b &&& 1 ≠ 0 => h zero)]
    exact .skip
  · rename_i ne
    obtain ⟨next, run, after⟩ := h.add (temps := temps) .result (v := r) rfl
    refine ⟨next, .ifThenElse eval test ?_, after⟩
    rw [decide_eq_true ne]
    exact run

theorem Holds.shift (h : Holds f mem w) :
    Writes f temps mem MulMod.shift (w.set .b (w.b >>> 1)) := by
  have eval : EvalExpr (clightModel p rt) locals temps mem
      (.binary .shiftRight Slot.b.read one uint64Type) (.long (w.b >>> 1)) :=
    .binary (h.read .b rfl) .constInt (shr _ _)
  exact h.store .b eval (UIntWidth.uint64.castedValue _ mem)

theorem Holds.double (h : Holds f mem ⟨a, b >>> 1, m, some r⟩) :
    Writes f temps mem (.ifThenElse nonzero (addInto .a) .skip)
      ⟨MulMod.double a b m, b >>> 1, m, some r⟩ := by
  obtain ⟨c, eval, test⟩ := h.test (temps := temps)
  unfold MulMod.double
  split
  · rename_i zero
    refine ⟨mem, .ifThenElse eval test ?_, h⟩
    rw [decide_eq_false (fun h : b >>> 1 ≠ 0 => h zero)]
    exact .skip
  · rename_i ne
    obtain ⟨next, run, after⟩ := h.add (temps := temps) .a (v := a) rfl
    refine ⟨next, .ifThenElse eval test ?_, after⟩
    rw [decide_eq_true ne]
    exact run

theorem Holds.pass (h : Holds f mem ⟨a, b, m, some r⟩) :
    Writes f temps mem MulMod.pass
      ⟨MulMod.double a b m, b >>> 1, m, some (MulMod.accumulate a b r m)⟩ := by
  obtain ⟨_, add, h₁⟩ := h.accumulate (temps := temps)
  obtain ⟨_, shift, h₂⟩ := h₁.shift (temps := temps)
  obtain ⟨final, double, h₃⟩ := Holds.double (temps := temps) (a := a) (b := b)
    (m := m) (r := MulMod.accumulate a b r m) h₂
  exact ⟨final, .sequence add (.sequence shift double), h₃⟩

end CertiLean.Tactic.Header.Inline.MulMod
