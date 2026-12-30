/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.StringPush.Bits
public import CertiLean.CompCert.V318.Concrete.Memory.ByteStore
public import CertiLean.Contract.Rows.Inline.ObjectUpdates
public import CertiLean.Contract.Scalar.Append

/-!
# Executing the byte stores
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.StringPush

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (CType Expr Statement noAttr)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline ObjectBody

local notation "cName" => LP64ClightContext.sourceIdentifier

variable {p : CheckedProgram} {rt : Runtime.Interface} {m out : Memory.State}
  {vars : Reader} {temps : TempEnvironment (clightModel p rt)} {c : UInt32} {b : Block}

/-- Both a literal subscript and the final unsigned width index bytes. -/
theorem destination {base : Offset} {i : Nat} {e : Expr} {sg : Clight.Signedness}
    (start : temps t4 = some (.pointer b base)) (small : i < 2 ^ 31)
    (fits : base.toNat + i < 2 ^ 64)
    (index : HasValue p rt m vars temps e (.int i.toUInt32))
    (ty : e.typeOf = .int .i32 sg noAttr) :
    HasPlace p rt m vars temps (dest e) (b, UInt64.ofNat (base.toNat + i), .full) := by
  have wide : Word32.toLong sg i.toUInt32 = UInt64.ofNat i := by
    cases sg with
    | signed => exact Word32.toLong_signed_ofNat small
    | unsigned =>
      apply UInt64.toNat_inj.mp
      have narrow : i < 2 ^ 32 := by omega
      simp [Word32.toLong, Nat.mod_eq_of_lt narrow, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
  have atIndex : FixedWord.add base (Scalar.scaledOffset 1 (Scalar.offsetOfWord32 sg i.toUInt32)) =
      UInt64.ofNat (base.toNat + i) := by
    rw [Scalar.offsetOfWord32, wide]
    have exactIndex : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt' (show i < 2 ^ 64 by omega)
    apply UInt64.toNat_inj.mp
    refine (HasValue.toNat_add_scaledOffset (start := base) (index := UInt64.ofNat i)
      (width := 1) (by decide) (by rw [exactIndex, Nat.one_mul]; exact fits)).trans ?_
    rw [exactIndex, Nat.one_mul, UInt64.toNat_ofNat_of_lt' fits]
  apply HasPlace.pointed
  refine .binary (.temporary start) index fun mem => ?_
  rw [ty, ← atIndex]
  cases sg <;> rfl

/-- The byte cast on an already narrowed unsigned char is idempotent. -/
theorem byteCast (x : UInt8) (mem : Memory.State) :
    (clightModel p rt).cast (.int x.toUInt32) uint8Type uint8Type mem = some (.int x.toUInt32) :=
  congrArg (fun z => some (Value.int z)) (Contract.cast_uint8 x)

/-- Every list of bounded byte expressions writes exactly the byte range.
The induction carries the byte position and the width assigned on exit. -/
theorem write_updates {f : Clight.Function} {after : Memory.State} {v : Value}
    {todo : List Statement} {base : Offset} {i : Nat} {xs : List Part}
    (arg : vars (cName "c") uint32Type = some (.int c))
    (ptr : temps t4 = some (.pointer b base)) (live : m.validBlock b)
    (small : i + xs.length < 2 ^ 31)
    (fits : base.toNat + (i + xs.length) < 2 ^ 64) (safe : xs.all Part.valid)
    (stores : m.storeBytes b (base.toNat + i : Nat)
      (Memory.injectBytes (xs.map fun x => (x.word c).toUInt8)) = some out)
    (rest : BodyUpdates p rt f after v .skip todo out vars
      (temps.set t5 (.int (i + xs.length).toUInt32))) :
    BodyUpdates p rt f after v (write i xs) todo m vars temps := by
  induction xs generalizing i m with
  | nil =>
    cases Memory.State.eq_of_storeBytes_nil stores
    exact .setTemp (.int _ _) rest
  | cons x xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at safe
    rw [List.length_cons] at small fits rest
    obtain ⟨next, stored, more⟩ := Memory.State.storeBytes_cons stores
    refine .sequence <| .store
      (destination (sg := .signed) (i := i) ptr (by omega) (by omega) (.int _ _) rfl)
      live rfl (Part.byte (.named arg) safe.1) (byteCast _)
      (Memory.assignLocation_of_store (chunk := .int8Unsigned) rfl
        (UInt64.toNat_ofNat_of_lt' (show base.toNat + i < 2 ^ 64 by omega)) stored) <| .next ?_
    rw [show i + (xs.length + 1) = i + 1 + xs.length by omega] at rest
    apply ih (i := i + 1) (valid_of_store stored live) (by omega) (by omega) safe.2 _ rest
    rw [show ((base.toNat + (i + 1) : Nat) : Int) = (base.toNat + i : Nat) + (1 : Int) by omega]
    exact more

/-- Execute the selected UTF-8 arm. Only the selected arm needs a store. -/
theorem emit_updates {f : Clight.Function} {after : Memory.State} {v : Value}
    {todo : List Statement} {base : Offset} {bs : List Branch}
    (arg : vars (cName "c") uint32Type = some (.int c))
    (ptr : temps t4 = some (.pointer b base)) (live : m.validBlock b)
    (small : (select c bs).length < 2 ^ 31)
    (fits : base.toNat + (select c bs).length < 2 ^ 64) (safe : (select c bs).all Part.valid)
    (stores : m.storeBytes b base.toNat
      (Memory.injectBytes ((select c bs).map fun x => (x.word c).toUInt8)) = some out)
    (rest : BodyUpdates p rt f after v .skip todo out vars
      (temps.set t5 (.int (select c bs).length.toUInt32))) :
    BodyUpdates p rt f after v (emit bs) todo m vars temps := by
  have arm (xs : List Part) (bound : xs.length < 2 ^ 31)
      (room : base.toNat + xs.length < 2 ^ 64) (ok : xs.all Part.valid)
      (put : m.storeBytes b base.toNat
        (Memory.injectBytes (xs.map fun x => (x.word c).toUInt8)) = some out)
      (done : BodyUpdates p rt f after v .skip todo out vars
        (temps.set t5 (.int xs.length.toUInt32))) :
      BodyUpdates p rt f after v (write 0 xs) todo m vars temps := by
    exact write_updates (xs := xs) arg ptr live (by simpa) (by simpa)
      ok put (by simpa)
  induction bs with
  | nil => exact arm _ small fits safe stores rest
  | cons br bs ih =>
    obtain ⟨limit, xs⟩ := br
    refine .ifThenElse (decide (c < limit))
      (.binary (v := Scalar.valueOfBool (decide (c < limit)))
        (.named arg) (.int limit _) (fun _ => rfl))
      (fun _ => by cases decide (c < limit) <;> rfl) ?_
    by_cases lt : c < limit
    · simp only [select, lt, ↓reduceIte, decide_true] at small fits safe stores rest ⊢
      exact arm _ small fits safe stores rest
    · simp only [select, lt, ↓reduceIte, decide_false, Bool.false_eq_true] at small fits safe stores rest ⊢
      exact ih small fits safe stores rest

/-- A selected sequence is short and every shift count is defined. -/
theorem safe_parts (c : UInt32) : (parts c).length ≤ 4 ∧ (parts c).all Part.valid := by
  unfold parts thresholds
  simp only [select]
  repeat' split
  all_goals decide

end CertiLean.Tactic.Header.Inline.StringPush
