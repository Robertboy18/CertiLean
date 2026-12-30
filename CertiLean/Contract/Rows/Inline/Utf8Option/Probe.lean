/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Option.Source
public import CertiLean.Contract.Rows.Inline.Utf8Get.Run

/-!
# A register for the result of the UTF-8 core

The C++ core reports a flag and writes a character to a reference
on success. The internal Clight helper returns a single register.
The caller only inspects a character after excluding the sentinel.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Option

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Claim (stringObjectRep)
open Utf8Position Utf8Get Utf8Get.Mode
open ObjectBody (t5)

def register : Option Char → UInt32
  | none => 0xffffffff
  | some c => c.val

theorem probe_run {p : CheckedProgram} {rt : Runtime.Interface} {m : Memory.State}
    {block : Block} {s : _root_.String} {n : Nat}
    (within : probe.code.In p) (live : m.validBlock block)
    (holds : stringObjectRep.holds m s (.pointer block Offset.zero))
    (small : n < Source.Model.bound) :
    Reads p rt m probe.code.function (args block n) (.int (register (String.Pos.Raw.get? s ⟨n⟩))) := by
  by_cases good : (⟨n⟩ : _root_.String.Pos.Raw).IsValid s ∧ n < s.utf8ByteSize
  · rw [spec.1 good]
    exact probe.run within live holds small ⟨good.2, good.1⟩
  rw [spec.2 good]
  have endFits : s.utf8ByteSize < 2 ^ 64 := by have := (ObjectBody.size_load holds).2; omega
  refine reads within live holds small (fun t idx sizeWord addr => ?_)
  refine .ifThenElse (decide (s.utf8ByteSize ≤ n)) (.binary (.temporary idx)
    (length_value within live holds) (ObjectBody.atLeast_words (Nat.lt_trans small (by decide)) endFits))
    (fun _ => by cases decide (s.utf8ByteSize ≤ n) <;> rfl) ?_
  by_cases past : s.utf8ByteSize ≤ n
  · rw [decide_eq_true past]
    exact .return (.int _ _) (fun _ => rfl)
  have before : n < s.toByteArray.size := Nat.lt_of_not_ge past
  rw [decide_eq_false past]
  refine .sequence <| .setTemp (.cast (v := .int s.toByteArray[n].toUInt32)
    (byte_value (addr rfl) idx live holds before) (fun _ => rfl)) <| .next ?_
  exact AtByte.invalid_of ⟨live, holds, before, idx, sizeWord, addr rfl, rfl⟩
    (fun h => good ⟨h, before⟩) (.return (.int _ _) (fun _ => rfl))

end CertiLean.Tactic.Header.Inline.Utf8Option
