/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.NatWord.ShiftBody
public import CertiLean.Contract.Rows.Inline.Utf8Position.Claim
public import CertiLean.Contract.Rows.Inline.Utf8Position.Source

/-!
# Advancing a raw UTF-8 position

Runtime/object.cpp lines 2466–2483 and lean.h lines 1708–1713.
Both the non-scalar entry path and the allocation path for a large
successor are present in the Clight body. Neither call is reached
when the resulting index is representable as a tagged natural.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Position

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr Statement CType)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Claim (stringObjectRep)
open ObjectBody (object size t1 t2 t3 t4 t5)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- A return through a call on a branch outside the proven domain. -/
def returnCall (name : _root_.String) (types : List CType) (actual : List Expr) : Statement :=
  .sequence (.call (some t1)
    (.variable (cName name) (.function types object Clight.defaultCallingConvention)) actual)
    (.return (some (.tempVariable t1 object)))

variable {p : CheckedProgram} {rt : Runtime.Interface} {m : Memory.State}
    {t : TempEnvironment (clightModel p rt)} {v : Reader} {block : Block}
    {n : Nat} {s : _root_.String}

/-- Inline `lean_box` at a known small result. -/
theorem boxed_value {e : Expr} (ty : e.typeOf = size) (small : n < Source.Model.bound)
    (read : HasValue p rt m v t e (.long (UInt64.ofNat n))) :
    HasValue p rt m v t (NatWord.boxed e) (.long (taggedWord n)) := by
  have shift : HasValue p rt m v t (.binary .shiftLeft (.cast e size) one size)
      (.long (boxShiftedWord (UInt64.ofNat n))) :=
    .binary (.cast read (fun _ => by rw [ty]; rfl)) (.int 1 _) (fun _ => rfl)
  have same := Clight1Literal.boxTaggedWord_eq_taggedWord (UInt64.ofNat n)
  rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans small (by decide))] at same
  rw [← same]
  exact .cast (u := Value.long (boxTaggedWord (UInt64.ofNat n)))
    (.binary shift (.int 1 _) (fun _ => rfl)) (fun _ => rfl)

namespace Advance

def amount (k : Nat) : Expr :=
  .binary .add current (.constInt (UInt32.ofNat k) signedIntType) size

def done (k : Nat) : Statement := .return (some (NatWord.boxed (amount k)))

def successor : Statement :=
  .ifThenElse (.binary .lessEqual (amount 1) NatWord.Shift.limit signedIntType)
    (done 1) (returnCall "lean_big_usize_to_nat" [size] [amount 1])

def advance : Statement :=
  .ifThenElse (.binary .greaterEqual current stop signedIntType) successor <|
    .sequence (.setTemp t5 (.cast byteAt uint32Type)) <|
      Input.unsigned.select done (done 1)

def code : Code :=
  make .unsigned "lean_string_utf8_next"
    (returnCall "lean_nat_add" [object, object] [position, NatWord.boxed one]) advance

theorem add {k : Nat} (idx : t t2 = some (.long (UInt64.ofNat n))) (low : 1 ≤ k) (high : k ≤ 4) :
    HasValue p rt m v t (amount k) (.long (UInt64.ofNat (n + k))) := by
  rw [UInt64.ofNat_add]
  have cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;>
    exact .binary (.temporary idx) (.int _ _) (fun _ => rfl)

theorem finish {k : Nat} (idx : t t2 = some (.long (UInt64.ofNat n)))
    (fits : n + k < Source.Model.bound) (low : 1 ≤ k) (high : k ≤ 4) :
    BodyUpdates p rt code.function m (.long (taggedWord (n + k))) (done k) [] m v t :=
  .return (boxed_value rfl fits (add idx low high)) (fun _ => rfl)

theorem successor_runs (idx : t t2 = some (.long (UInt64.ofNat n)))
    (fits : n + 1 < Source.Model.bound) :
    BodyUpdates p rt code.function m (.long (taggedWord (n + 1))) successor [] m v t := by
  have limit : HasValue p rt m v t NatWord.Shift.limit (.long Contract.NatArith.maxSmall) :=
    .binary (.long _ _) (.int _ _) (Clight1Literal.sizeMaximum_shiftRight p rt)
  refine .ifThenElse true (.binary (v := .int 1) (add idx (k := 1) (by decide) (by decide))
    limit ?_) (fun _ => rfl) (finish idx fits (by decide) (by decide))
  intro mem
  change some (Scalar.valueOfBool (decide ((UInt64.ofNat (n + 1)).toNat ≤
    Contract.NatArith.maxSmall.toNat))) = _
  rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans fits (by decide)),
    decide_eq_true (show n + 1 ≤ Contract.NatArith.maxSmall.toNat by
      change n + 1 ≤ 2 ^ 63 - 1
      change n + 1 < 2 ^ 63 at fits
      omega)]
  rfl

theorem bounds {b : UInt8} {k : Nat} (hit : width b = some k) : 1 ≤ k ∧ k ≤ 4 := by
  unfold width at hit
  repeat' split at hit
  all_goals cases hit <;> decide

/-- Every tagged next index, including continuation bytes and the
one-byte advance at or beyond the end. -/
theorem run (within : code.In p) (live : m.validBlock block)
    (holds : stringObjectRep.holds m s (.pointer block Offset.zero))
    (fits : (String.Pos.Raw.next s ⟨n⟩).byteIdx < Source.Model.bound) :
    Reads p rt m code.function (args block n)
      (.long (taggedWord (String.Pos.Raw.next s ⟨n⟩).byteIdx)) := by
  have small := Contract.StringPosition.lt_of_next fits
  have range : s.utf8ByteSize < 2 ^ 64 := by have := (ObjectBody.size_load holds).2; omega
  refine reads within live holds small (fun t idx sizeWord baseAddr => ?_)
  refine .ifThenElse (decide (s.utf8ByteSize ≤ n)) (.binary (.temporary idx)
    (.temporary sizeWord) (ObjectBody.atLeast_words (Nat.lt_trans small (by decide)) range))
    (fun _ => by cases decide (s.utf8ByteSize ≤ n) <;> rfl) ?_
  by_cases past : s.utf8ByteSize ≤ n
  · rw [decide_eq_true past]
    rw [next_past past] at fits ⊢
    exact successor_runs idx fits
  have inside : n < s.toByteArray.size := Nat.lt_of_not_ge past
  rw [decide_eq_false past]
  rw [next_before inside] at fits ⊢
  refine .sequence <| .setTemp (.cast (v := .int s.toByteArray[n].toUInt32)
    (byte_value (baseAddr rfl) idx live holds inside) (fun _ => rfl)) <| .next <|
    Input.unsigned.select_runs (b := s.toByteArray[n]) rfl ?_ ?_
  · intro k hit
    rw [hit] at fits ⊢
    exact finish (t := t.set t5 (.int s.toByteArray[n].toUInt32))
      idx fits (bounds hit).1 (bounds hit).2
  · intro miss
    rw [miss] at fits ⊢
    exact finish (t := t.set t5 (.int s.toByteArray[n].toUInt32))
      idx fits (by decide) (by decide)

end Advance

end CertiLean.Tactic.Header.Inline.Utf8Position
