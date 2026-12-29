/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.Cached.View

/-!
# Reading a scalar from an immediate object

The same word can be observed through a static object or after running an
initializer. Decode the entire payload. A narrowing conversion or an invalid
Unicode scalar must fail if converting back changes the value.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Cached

/-- Interpret the payload as a value only when the round trip is exact. -/
def immediate {A : Type} (ofNat : Nat → A) (toNat : A → Nat) (path : Path) : Decoder A := do
  let n ← nat path
  let a := ofNat n
  if toNat a = n then pure a else reject

/-- If decoding inverts the encoding, the reader accepts exactly the
payloads of represented values. This includes every value of the type. -/
theorem immediate_iff {A : Type} {ofNat : Nat → A} {toNat : A → Nat}
    (inverse : Function.LeftInverse ofNat toNat) (view : View) (path : Path) (a : A) :
    (immediate ofNat toNat path).run view = some a ↔
      (nat path).run view = some (toNat a) := by
  change ((nat path).run view).bind (fun n =>
      (if toNat (ofNat n) = n then pure (ofNat n) else reject : Decoder A).run view) =
    some a ↔ _
  constructor
  · intro read
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp read
    split at h
    · rename_i roundtrip
      obtain rfl := Option.some.inj (show some (ofNat n) = some a from h)
      rw [roundtrip]
      exact hn
    · contradiction
  · intro h
    rw [h, Option.bind_some, inverse a, ite_eq_left rfl]
    rfl

end CertiLean.EndToEnd.Cached
