/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Get.Dispatch

/-!
# Clight executions of both character readers

The ordinary reader accepts all tagged byte indices and returns
`default` on the two failure paths. The panicking variant is claimed
at exactly the character starts strictly before the end.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Get.Mode

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Claim (stringObjectRep)
open Utf8Position
open ObjectBody (t5)

def allowed : Mode → _root_.String → Nat → Prop
  | .get, _, _ => True
  | .bang, s, n | .probe, s, n => n < s.utf8ByteSize ∧ (⟨n⟩ : _root_.String.Pos.Raw).IsValid s

variable {p : CheckedProgram} {rt : Runtime.Interface} {m : Memory.State}
    {t : TempEnvironment (clightModel p rt)} {v : Reader}
    {block : Block} {s : _root_.String} {n : Nat}

theorem before_end (mode : Mode) (buf : AtByte m block s n t)
    (safe : mode.allowed s n) :
    BodyUpdates p rt mode.code.function m (.int (String.Pos.Raw.get s ⟨n⟩).val)
      mode.tests [] m v t := by
  by_cases valid : (⟨n⟩ : _root_.String.Pos.Raw).IsValid s
  · exact buf.success (at_valid buf.inside valid)
  cases mode with
  | bang | probe => exact absurd safe.2 valid
  | get =>
    rw [get_default (fun h => valid h.1)]
    exact buf.invalid valid

/-- The two Clight readers have the same result on their common domain. -/
theorem run (mode : Mode) (within : mode.code.In p) (live : m.validBlock block)
    (holds : stringObjectRep.holds m s (.pointer block Offset.zero))
    (small : n < Source.Model.bound) (safe : mode.allowed s n) :
    Reads p rt m mode.code.function (args block n) (.int (String.Pos.Raw.get s ⟨n⟩).val) := by
  have endFits : s.utf8ByteSize < 2 ^ 64 := by have := (ObjectBody.size_load holds).2; omega
  refine reads within live holds small (fun t idx sizeWord addr => ?_)
  refine .ifThenElse (decide (s.utf8ByteSize ≤ n)) (.binary (.temporary idx)
    (length_value within live holds) (ObjectBody.atLeast_words (Nat.lt_trans small (by decide)) endFits))
    (fun _ => by cases decide (s.utf8ByteSize ≤ n) <;> rfl) ?_
  by_cases past : s.utf8ByteSize ≤ n
  · rw [decide_eq_true past, get_default (fun h => Nat.not_lt_of_ge past h.2)]
    cases mode with
    | bang | probe => exact absurd safe.1 (Nat.not_lt_of_ge past)
    | get => exact .return (.int _ _) (fun _ => rfl)
  have before : n < s.toByteArray.size := Nat.lt_of_not_ge past
  rw [decide_eq_false past]
  refine .sequence <| .setTemp (.cast (v := .int s.toByteArray[n].toUInt32)
    (byte_value (addr rfl) idx live holds before) (fun _ => rfl)) <| .next ?_
  exact mode.before_end ⟨live, holds, before, idx, sizeWord, addr rfl, rfl⟩ safe

end CertiLean.Tactic.Header.Inline.Utf8Get.Mode
