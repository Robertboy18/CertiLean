/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8

/-!
# The four UTF-8 byte tests of runtime/object.cpp

The release runtime uses the same short-circuit tests in
`lean_string_utf8_next` and `is_utf8_first_byte`. The former tests an
unsigned integer, the latter an unsigned character after promotion.
The Clight expressions retain those different types.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Position

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr CType Statement)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open ObjectBody (t5)

/-- The number of bytes selected by a leading byte. A continuation
byte fails all four tests. -/
def width (b : UInt8) : Option Nat :=
  if b &&& 0x80 = 0 then some 1 else
  if b &&& 0xe0 = 0xc0 then some 2 else
  if b &&& 0xf0 = 0xe0 then some 3 else
  if b &&& 0xf8 = 0xf0 then some 4 else none

theorem recognized (b : UInt8) :
    (width b).isSome = decide b.IsUTF8FirstByte := by
  unfold width UInt8.IsUTF8FirstByte
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

/-- For a decoded character, the tests recognize exactly its byte count. -/
theorem width_of_decoded {bytes : ByteArray} {i : Nat} {c : Char}
    (decoded : bytes.utf8DecodeChar? i = some c) (before : i < bytes.size) :
    (width bytes[i]).getD 1 = c.utf8Size := by
  rw [Contract.size_of_first decoded before]
  unfold width Contract.sizeFromFirst
  repeat' split
  all_goals first | rfl | contradiction

inductive Input
  | byte
  | unsigned

namespace Input

def type : Input → CType
  | .byte => uint8Type
  | .unsigned => uint32Type

def promoted : Input → CType
  | .byte => signedIntType
  | .unsigned => uint32Type

def test (k : Input) (mask pattern : UInt8) : Expr :=
  let and := Expr.binary .and (.tempVariable t5 k.type)
    (.constInt mask.toUInt32 signedIntType) k.promoted
  .binary .equal and (.constInt pattern.toUInt32 signedIntType) signedIntType

def select (k : Input) (hit : Nat → Statement) (miss : Statement) : Statement :=
  .ifThenElse (k.test 0x80 0) (hit 1) <|
  .ifThenElse (k.test 0xe0 0xc0) (hit 2) <|
  .ifThenElse (k.test 0xf0 0xe0) (hit 3) <|
  .ifThenElse (k.test 0xf8 0xf0) (hit 4) miss

variable {p : CheckedProgram} {rt : Runtime.Interface} {mem : Memory.State}
  {v : Reader} {temps : TempEnvironment (clightModel p rt)} {b : UInt8}
  {f : Clight.Function} {result : Value}

theorem test_value (k : Input) (mask pattern : UInt8)
    (read : temps t5 = some (.int b.toUInt32)) :
    HasValue p rt mem v temps (k.test mask pattern)
      (Scalar.valueOfBool (decide (b &&& mask = pattern))) := by
  have same : decide (b.toUInt32 &&& mask.toUInt32 = pattern.toUInt32) =
      decide (b &&& mask = pattern) := by
    apply decide_eq_decide.mpr
    rw [← UInt32.toNat_inj, ← UInt8.toNat_inj, UInt32.toNat_and, UInt8.toNat_and]
    simp
  rw [← same]
  refine .binary (a := .int (b.toUInt32 &&& mask.toUInt32))
    (.binary (.temporary read) (.int _ _) (fun _ => by cases k <;> rfl))
    (.int _ _) (fun _ => ?_)
  cases k <;>
    exact congrArg (fun x => some (Scalar.valueOfBool x))
      (ObjectBody.equal_decide UInt32.toBitVec_inj.mp _ _)

theorem branch (k : Input) (mask pattern : UInt8)
    (read : temps t5 = some (.int b.toUInt32)) {yes no : Statement}
    (hit : b &&& mask = pattern → BodyUpdates p rt f mem result yes [] mem v temps)
    (miss : b &&& mask ≠ pattern → BodyUpdates p rt f mem result no [] mem v temps) :
    BodyUpdates p rt f mem result (.ifThenElse (k.test mask pattern) yes no) [] mem v temps := by
  refine .ifThenElse (decide (b &&& mask = pattern)) (test_value k _ _ read)
    (fun _ => by cases decide (b &&& mask = pattern) <;> rfl) ?_
  by_cases h : b &&& mask = pattern
  · rw [decide_eq_true h]
    exact hit h
  · rw [decide_eq_false h]
    exact miss h

/-- Select the first matching pattern. The continuation can be a
function return or a transition of a loop. -/
theorem select_cases (k : Input) {P : Statement → Prop} {hit : Nat → Statement}
    {miss : Statement} (testCase : ∀ mask pattern yes no,
      (b &&& mask = pattern → P yes) → (b &&& mask ≠ pattern → P no) →
      P (.ifThenElse (k.test mask pattern) yes no))
    (yes : ∀ n, width b = some n → P (hit n)) (no : width b = none → P miss) :
    P (k.select hit miss) := by
  refine testCase _ _ _ _ (fun one => yes 1 (by simp [width, one])) (fun h₁ => ?_)
  refine testCase _ _ _ _ (fun two => yes 2 (by simp [width, h₁, two])) (fun h₂ => ?_)
  refine testCase _ _ _ _ (fun three => yes 3 (by simp [width, h₁, h₂, three])) (fun h₃ => ?_)
  exact testCase _ _ _ _ (fun four => yes 4 (by simp [width, h₁, h₂, h₃, four]))
    (fun h₄ => no (by simp [width, h₁, h₂, h₃, h₄]))

/-- Execute the short-circuit classification, including the fall-back
when the byte has no leading-byte pattern. -/
theorem select_runs (k : Input) {hit : Nat → Statement} {miss : Statement}
    (read : temps t5 = some (.int b.toUInt32))
    (yes : ∀ n, width b = some n → BodyUpdates p rt f mem result (hit n) [] mem v temps)
    (no : width b = none → BodyUpdates p rt f mem result miss [] mem v temps) :
    BodyUpdates p rt f mem result (k.select hit miss) [] mem v temps :=
  k.select_cases (P := fun st => BodyUpdates p rt f mem result st [] mem v temps)
    (fun mask pattern _ _ => k.branch mask pattern read) yes no

end Input

end CertiLean.Tactic.Header.Inline.Utf8Position
