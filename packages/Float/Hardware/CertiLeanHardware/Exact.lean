/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import FloatLibHardware.Architectures
import FloatLib.Floats.Formats.BinaryInterchange.Status.Proof
public import X86Float.Theory.Policy

/-!
# Exact x86 binary arithmetic, including NaNs

FloatLib proves agreement with SSE on the status flags and on every non-NaN word.
The x86 class tables determine the remaining words. We use the first NaN in operand
order, quieted, or the x86 indefinite NaN if the operation itself is invalid.
-/

@[expose] public section

namespace CertiLean.IEEE.SSE

open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.HardwareFloat
open X86Float

variable {fmt : FloatFormat}

/-- The numerical result with the x86 choice of a NaN payload. -/
def binary (x y z : Model fmt) : IEEEFloat.Bits (hardwareFormat fmt) :=
  if x.isNaN then NaN.quiet (toHardware x)
  else if y.isNaN then NaN.quiet (toHardware y)
  else if z.isNaN then NaN.default (hardwareFormat fmt)
  else toHardware z

/-- Upgrade an agreement on numbers and value classes to equality at every bit. -/
private theorem exact_word (h : fmt.isIEEE = true)
    {x y : Model fmt} {r : IEEEFloat.Bits (hardwareFormat fmt) × IEEEFloat.Flags}
    {op : Model.IEEERoundingMode → Model.IEEEOutcome fmt} {m : Model.IEEERoundingMode}
    (a : Agrees .afterRounding m r op)
    (left : (toHardware x).isNaN = true → r.1 = NaN.quiet (toHardware x))
    (right : (toHardware x).isNaN = false → (toHardware y).isNaN = true →
      r.1 = NaN.quiet (toHardware y))
    (invalid : (toHardware x).isNaN = false → (toHardware y).isNaN = false →
      r.1.isNaN = true → r.1 = NaN.default (hardwareFormat fmt)) :
    r.1 = binary x y (op m).value := by
  rw [binary, ← isNaN_toHardware h x, ← isNaN_toHardware h y]
  cases hx : (toHardware x).isNaN with
  | true => exact left hx
  | false =>
    cases hy : (toHardware y).isNaN with
    | true => exact right hx hy
    | false =>
      cases hz : (op m).value.isNaN with
      | true => exact invalid hx hy (a.isNaN.trans hz)
      | false => exact a.word hz

variable (hf : fmt.isIEEE = true) (hp : 2 ≤ fmt.fracWidth)
  {m : Model.IEEERoundingMode} {rm : IEEEFloat.RoundingMode} (hm : hardwareMode? m = some rm)

include hf hp hm

/-- The exact sum under any rounding mode shared by FloatLib and x86. -/
theorem add (x y : Model fmt) :
    (Spec.add (hardwareFormat fmt) rm (toHardware x) (toHardware y)).1 =
      binary x y (Model.add x y m) := by
  rw [← Model.value_add]
  exact exact_word hf ((x86_agrees hf hp hm).add x y)
    (fun h => congrArg Prod.fst (Spec.add_nan_left _ h))
    (fun h k => congrArg Prod.fst (Spec.add_nan_right h k))
    (Spec.add_eq_default (wf_hardwareFormat hp) rm)

/-- The exact difference under any rounding mode shared by FloatLib and x86. -/
theorem sub (x y : Model fmt) :
    (Spec.sub (hardwareFormat fmt) rm (toHardware x) (toHardware y)).1 =
      binary x y (Model.sub x y m) := by
  rw [← Model.value_sub]
  exact exact_word hf ((x86_agrees hf hp hm).sub x y)
    (fun h => congrArg Prod.fst (Spec.sub_nan_left _ h))
    (fun h k => congrArg Prod.fst (Spec.sub_nan_right h k))
    (Spec.sub_eq_default (wf_hardwareFormat hp) rm)

/-- The exact product under any rounding mode shared by FloatLib and x86. -/
theorem mul (x y : Model fmt) :
    (Spec.mul (hardwareFormat fmt) rm (toHardware x) (toHardware y)).1 =
      binary x y (Model.mul x y m) := by
  rw [← Model.value_mul]
  exact exact_word hf ((x86_agrees hf hp hm).mul x y)
    (fun h => congrArg Prod.fst (Spec.mul_nan_left _ h))
    (fun h k => congrArg Prod.fst (Spec.mul_nan_right h k))
    (Spec.mul_eq_default (wf_hardwareFormat hp) rm)

/-- The exact quotient under any rounding mode shared by FloatLib and x86. -/
theorem div (x y : Model fmt) :
    (Spec.div (hardwareFormat fmt) rm (toHardware x) (toHardware y)).1 =
      binary x y (Model.div x y m) := by
  rw [← Model.value_div]
  exact exact_word hf ((x86_agrees hf hp hm).div x y)
    (fun h => congrArg Prod.fst (Spec.div_nan_left _ h))
    (fun h k => congrArg Prod.fst (Spec.div_nan_right h k))
    (Spec.div_eq_default (wf_hardwareFormat hp) rm)

/-- Square root uses the single operand's payload. A negative number gives the default NaN. -/
theorem sqrt (x : Model fmt) :
    (Spec.sqrt (hardwareFormat fmt) rm (toHardware x)).1 =
      binary x x (Model.sqrt x m) := by
  rw [← Model.value_sqrt]
  exact exact_word hf ((x86_agrees hf hp hm).sqrt x)
    (fun h => congrArg Prod.fst (Spec.sqrt_nan h))
    (fun _ k => congrArg Prod.fst (Spec.sqrt_nan k))
    (fun h _ => Spec.sqrt_eq_default (wf_hardwareFormat hp) rm h)

/-- The multiply-add instruction chooses a NaN in multiplicand, multiplier, addend order. -/
def ternary (x y z w : Model fmt) : IEEEFloat.Bits (hardwareFormat fmt) :=
  if x.isNaN then NaN.quiet (toHardware x) else binary y z w

/-- Exact fused multiply-add. The flag for zero times infinity plus a quiet NaN may differ
between x86 and FloatLib. The value proof uses only the result word in that case. -/
theorem fma (x y z : Model fmt) :
    (Spec.fma (hardwareFormat fmt) rm (toHardware x) (toHardware y) (toHardware z)).1 =
      ternary x y z (Model.fma x y z m) := by
  rw [ternary, ← isNaN_toHardware hf x]
  cases hx : (toHardware x).isNaN with
  | true => simp [Spec.fma_table, hx]
  | false =>
    have a := (x86_agrees hf hp hm).fma x y z
    have word : ∃ flags, Agrees .afterRounding m
        ((Spec.fma (hardwareFormat fmt) rm (toHardware x) (toHardware y) (toHardware z)).1, flags)
        (fun mode => Model.fma x y z mode true) := by
      unfold FmaAgrees at a
      split at a
      · exact ⟨_, a.2⟩
      · exact ⟨_, a⟩
    obtain ⟨flags, agree⟩ := word
    rw [← Model.value_fma]
    refine exact_word (r :=
      ((Spec.fma (hardwareFormat fmt) rm (toHardware x) (toHardware y) (toHardware z)).1, flags))
      hf agree ?_ ?_ (Spec.fma_eq_default (wf_hardwareFormat hp) rm hx)
    · intro hy
      simp [Spec.fma_table, hx, hy]
    · intro hy hz
      simp [Spec.fma_table, hx, hy, hz]

end CertiLean.IEEE.SSE
