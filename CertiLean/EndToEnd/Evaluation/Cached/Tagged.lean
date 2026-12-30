/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.Cached.View

/-!
# Reading tagged, native-size and packed scalar fields

The same word can be observed through a static object or after running an
initializer. Decode the entire payload. A narrowing conversion or an invalid
Unicode scalar must fail if converting back changes the value.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Cached

/-- Interpret the payload as a value only when the round trip is exact. -/
def convert {A : Type} (ofNat : Nat → A) (toNat : A → Nat)
    (read : Path → Decoder Nat) (path : Path) : Decoder A := do
  let n ← read path
  let a := ofNat n
  if toNat a = n then pure a else reject

/-- A tagged word has one scalar payload. -/
def immediate {A : Type} (ofNat : Nat → A) (toNat : A → Nat) : Path → Decoder A :=
  convert ofNat toNat nat

/-- Read one native-size word after the object fields. -/
def nativeWord (objects i : Nat) (p : Path) : Decoder Nat := do
  let .scalar n ← get p (.word objects i) | reject
  pure n

/-- Read the exact number of packed bytes after the object and native-size
fields. The least significant byte has the smallest offset. A missing byte
rejects the whole read, including the most significant byte of a zero value. -/
def packed (words offset : Nat) : Nat → Path → Decoder Nat
  | 0, _ => pure 0
  | width + 1, p => do
    let .scalar b ← get p (.byte words offset) | reject
    if b < 256 then pure (b + 256 * (← packed words (offset + 1) width p))
    else reject

/-- For the range shared by both Lean platforms, avoid reducing the opaque
platform size in the kernel. Larger payloads still need the exact round trip. -/
def usize (read : Path → Decoder Nat) (p : Path) : Decoder USize := do
  let n ← read p
  if n < 2 ^ 32 ∨ (USize.ofNat n).toNat = n then pure (USize.ofNat n) else reject

/-- The fast range check accepts exactly the native-size payloads
accepted by the full conversion, at either platform width. -/
theorem usize_run (read : Path → Decoder Nat) (p : Path) (v : View) :
    (usize read p).run v = (convert USize.ofNat USize.toNat read p).run v := by
  change ((read p).run v).bind _ = ((read p).run v).bind _
  congr 1
  funext n
  by_cases h : n < 2 ^ 32
  · simp [h, USize.toNat_ofNat_of_lt_32 h]
  · simp [h]

/-- A Boolean scalar must encode exactly zero or one. -/
def bit (n : Nat) : Bool := n != 0

/-- A payload accepted by a partial conversion must round-trip in both
directions. This also describes encodings that cover only part of a type,
such as the immediate representation of signed integers. -/
theorem convert_eq {A : Type} (ofNat : Nat → A) (toNat : A → Nat)
    (read : Path → Decoder Nat) (view : View) (path : Path) (a : A) :
    (convert ofNat toNat read path).run view = some a ↔
      (read path).run view = some (toNat a) ∧ ofNat (toNat a) = a := by
  change ((read path).run view).bind (fun n =>
      (if toNat (ofNat n) = n then pure (ofNat n) else reject : Decoder A).run view) =
    some a ↔ _
  constructor
  · intro read
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp read
    split at h
    · rename_i roundtrip
      obtain rfl := Option.some.inj (show some (ofNat n) = some a from h)
      rw [roundtrip]
      exact ⟨hn, rfl⟩
    · contradiction
  · rintro ⟨h, inverse⟩
    rw [h, Option.bind_some, inverse, ite_eq_left rfl]
    rfl

/-- If decoding inverts the encoding, the reader accepts exactly the
payloads of represented values. This includes every value of the type. -/
theorem immediate_iff {A : Type} {ofNat : Nat → A} {toNat : A → Nat}
    (inverse : Function.LeftInverse ofNat toNat) (view : View) (path : Path) (a : A) :
    (immediate ofNat toNat path).run view = some a ↔
      (nat path).run view = some (toNat a) := by
  rw [immediate, convert_eq, and_iff_left (inverse a)]

end CertiLean.EndToEnd.Cached
