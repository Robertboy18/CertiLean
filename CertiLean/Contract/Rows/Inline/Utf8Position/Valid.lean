/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Inline.Utf8Position.Claim
public import CertiLean.Contract.Rows.Inline.Utf8Position.Claim

/-!
# Validity of a raw byte position

The release body of `lean_string_is_valid_pos` in runtime/object.cpp
lines 2493–2508. The position equals the byte count at the end. In
particular an empty string has exactly one valid position. The byte
access occurs only for indices below that byte count.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Position

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr Statement)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Claim (stringObjectRep)
open ObjectBody (size t2 t3 t4 t5)

def past : Expr := .binary .greater current stop signedIntType

theorem past_value {p : CheckedProgram} {rt : Runtime.Interface} {m : Memory.State}
    {v : Reader} {t : TempEnvironment (clightModel p rt)} {n len : Nat}
    (idx : t t2 = some (.long (UInt64.ofNat n)))
    (sizeWord : t t3 = some (.long (UInt64.ofNat len)))
    (small : n < Source.Model.bound) (fits : len < 2 ^ 64) :
    HasValue p rt m v t past (Scalar.valueOfBool (decide (len < n))) :=
  .binary (.temporary idx) (.temporary sizeWord)
    (ObjectBody.less_words fits (Nat.lt_trans small (by decide)))

namespace Valid

def atEnd : Expr := .binary .equal current stop signedIntType

def answer (b : Bool) : Statement :=
  .return (some (.constInt b.toUInt8.toUInt32 signedIntType))

def check : Statement :=
  .ifThenElse past (answer false) <|
    .ifThenElse atEnd (answer true) <|
      .sequence (.setTemp t4 base) <|
      .sequence (.setTemp t5 byteAt) <|
      Input.byte.select (fun _ => answer true) (answer false)

def code : Code := make .byte "lean_string_is_valid_pos" (answer false) check

variable {p : CheckedProgram} {rt : Runtime.Interface} {m : Memory.State}
    {t : TempEnvironment (clightModel p rt)} {block : Block} {n len : Nat}
    {s : _root_.String} {v : Reader}

theorem atEnd_value (idx : t t2 = some (.long (UInt64.ofNat n)))
    (sizeWord : t t3 = some (.long (UInt64.ofNat len)))
    (small : n < Source.Model.bound) (fits : len < 2 ^ 64) :
    HasValue p rt m v t atEnd (Scalar.valueOfBool (decide (n = len))) := by
  have same : UInt64.ofNat n = UInt64.ofNat len ↔ n = len := by
    rw [← UInt64.toNat_inj, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans small (by decide)),
      UInt64.toNat_ofNat_of_lt' fits]
  rw [← decide_eq_decide.mpr same]
  exact .binary (.temporary idx) (.temporary sizeWord) (ObjectBody.equal_words _ _)

theorem result (b : Bool) :
    BodyUpdates p rt code.function m (.int b.toUInt8.toUInt32) (answer b) [] m v t :=
  .return (.int _ _) (fun _ => by cases b <;> rfl)

theorem outside (h : s.utf8ByteSize ≤ n) :
    String.Pos.Raw.isValid s ⟨n⟩ = decide (n = s.utf8ByteSize) := by
  simp [String.Pos.Raw.isValid, String.Pos.Raw.lt_iff, String.Pos.Raw.ext_iff,
    Nat.not_lt.mpr h]

/-- All tagged indices, valid or invalid. In the two end cases no
byte of the payload is needed. -/
theorem run (within : code.In p) (live : m.validBlock block)
    (holds : stringObjectRep.holds m s (.pointer block Offset.zero)) (small : n < Source.Model.bound) :
    Reads p rt m code.function (args block n)
      (.int (String.Pos.Raw.isValid s ⟨n⟩).toUInt8.toUInt32) := by
  have fits : s.utf8ByteSize < 2 ^ 64 := by have := (ObjectBody.size_load holds).2; omega
  refine reads within live holds small (fun t idx sizeWord _ => ?_)
  refine .ifThenElse (decide (s.utf8ByteSize < n)) (past_value idx sizeWord small fits)
    (fun _ => by cases decide (s.utf8ByteSize < n) <;> rfl) ?_
  by_cases beyond : s.utf8ByteSize < n
  · rw [decide_eq_true beyond, outside (Nat.le_of_lt beyond), decide_eq_false (Nat.ne_of_gt beyond)]
    exact result false
  rw [decide_eq_false beyond]
  refine .ifThenElse (decide (n = s.utf8ByteSize)) (atEnd_value idx sizeWord small fits)
    (fun _ => by cases decide (n = s.utf8ByteSize) <;> rfl) ?_
  by_cases last : n = s.utf8ByteSize
  · rw [decide_eq_true last, outside (Nat.le_of_eq last.symm), decide_eq_true last]
    exact result true
  have before : n < s.utf8ByteSize := by omega
  have here : String.Pos.Raw.isValid s ⟨n⟩ = (width s.toByteArray[n]).isSome := by
    rw [recognized, String.Pos.Raw.isValid, dite_eq_left (show (⟨n⟩ : _root_.String.Pos.Raw) <
      s.rawEndPos from before)]
    rfl
  rw [decide_eq_false last, here]
  refine .sequence <| .setTemp (base_value within) <| .next <|
    .sequence <| .setTemp (byte_value
      (t := t.set t4 (.pointer block (Offset.ofInt 32))) rfl idx live holds before) <| .next <|
    Input.byte.select_runs (b := s.toByteArray[n]) rfl ?_ ?_
  · intro k found
    rw [found]
    exact result true
  · intro missing
    rw [missing]
    exact result false

def step : Step := onString (fun _ _ => True)
  (fun s n => Word.source (String.Pos.Raw.isValid s ⟨n⟩))

theorem within : step.Within (.calls String.Pos.Raw.isValid) := by
  rintro _ _ _ _ _ ⟨s, _, n, rfl, rep, _, _, rfl, rfl⟩
  exact ⟨s, _, _, rfl, rep, ⟨n⟩, _, [], rfl, Or.inl rfl, rfl, rfl⟩

/-- The actual UTF-8 first-byte check for every tagged raw index. -/
@[inline_row _root_.String.Pos.Raw.isValid]
theorem refines : Refines (.of (.calls String.Pos.Raw.isValid) step within) Objects code := by
  refine onString_refines
    (answer := fun s n => .int (String.Pos.Raw.isValid s ⟨n⟩).toUInt8.toUInt32)
    ⟨by decide +kernel, by decide +kernel, by simp [code, make]⟩ rfl trivial (by passes)
    (fun h live holds small _ => run h live holds small) ?_
  intro w s n _ _
  change w.ValueRelation (Word.source _) _
  cases String.Pos.Raw.isValid s ⟨n⟩ <;> exact ⟨.uint8 _, trivial⟩

end Valid

end CertiLean.Tactic.Header.Inline.Utf8Position
