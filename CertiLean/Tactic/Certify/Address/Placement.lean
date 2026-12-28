/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Runtime.Concrete.Value

/-!
# Placing LP64 object addresses

An emitted extern declaration does not turn a Clight block identifier
into a machine address. The host supplies locations for the objects it
can observe. They need only be disjoint while live. Object headers occupy
eight bytes and contain a four-byte integer (Lean 4.37.0, lean.h:179–184).
A scalar has the odd word defined at lines 366–367.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Address

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete

/-- A non-null contiguous region containing at least the object's header. -/
structure Region where
  start : Nat
  bytes : Nat
  nonzero : 0 < start
  aligned : start % 4 = 0
  header : 8 ≤ bytes
  fits : start + bytes ≤ 2 ^ 64

/-- The address of an interior byte includes its unsigned block offset. -/
def Region.word (r : Region) (ofs : Offset) : UInt64 :=
  UInt64.ofNat (r.start + ofs.toNat)

/-- There is no modular wrap inside the region. -/
theorem Region.word_toNat {r : Region} {ofs : Offset} (inside : ofs.toNat < r.bytes) :
    (r.word ofs).toNat = r.start + ofs.toNat := by
  apply UInt64.toNat_ofNat_of_lt'
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside _) r.fits

/-- A partial assignment for any set of simultaneously live blocks.
Unobserved blocks need no locations. -/
structure Placement where
  region : Block → Option Region
  separate : ∀ ⦃b c r s⦄, region b = some r → region c = some s → b ≠ c →
    r.start + r.bytes ≤ s.start ∨ s.start + s.bytes ≤ r.start

namespace Placement

variable {p : Placement} {b c : Block} {i j : Offset} {x y : UInt64}

/-- Only interior offsets have a numeric address in this placement. -/
def atOffset (p : Placement) (b : Block) (i : Offset) : Option UInt64 := do
  let r ← p.region b
  if i.toNat < r.bytes then some (r.word i) else none

/-- Recover the range and the exact addressed byte. -/
theorem placed (hit : p.atOffset b i = some x) :
    ∃ r, p.region b = some r ∧ i.toNat < r.bytes ∧ x.toNat = r.start + i.toNat := by
  unfold atOffset at hit
  cases h : p.region b with
  | none => simp [h] at hit
  | some r =>
    rw [h] at hit
    change (if i.toNat < r.bytes then some (r.word i) else none) = some x at hit
    split at hit
    · rename_i inside
      cases hit
      exact ⟨r, rfl, inside, Region.word_toNat inside⟩
    · cases hit

/-- Each observed base has a nonzero even address. -/
theorem even (hit : p.atOffset b .zero = some x) : 0 < x.toNat ∧ x % 2 = 0 := by
  obtain ⟨r, _, _, h⟩ := placed hit
  have positive := r.nonzero
  have aligned := r.aligned
  simp [Offset.zero] at h
  refine ⟨by omega, UInt64.toNat_inj.mp ?_⟩
  simp only [UInt64.toNat_mod]
  change x.toNat % 2 = 0
  omega

/-- Equal numeric addresses identify the very same block and byte.
This applies to aliases and makes no ordering assumption on blocks. -/
theorem equal_iff (left : p.atOffset b i = some x) (right : p.atOffset c j = some y) :
    x = y ↔ b = c ∧ i = j := by
  constructor
  · intro eq
    subst y
    obtain ⟨r, rb, ri, xi⟩ := placed left
    obtain ⟨s, sc, sj, xj⟩ := placed right
    by_cases same : b = c
    · subst c
      obtain rfl := Option.some.inj (rb.symm.trans sc)
      exact ⟨rfl, UInt64.toNat_inj.mp (by omega)⟩
    · rcases p.separate rb sc same with sep | sep <;> omega
  · rintro ⟨rfl, rfl⟩
    exact Option.some.inj (left.symm.trans right)

/-- The ABI interprets pointer tokens with their placements. Already
tagged words are unchanged. -/
def word (p : Placement) : Value → Option UInt64
  | .pointer block offset => p.atOffset block offset
  | .long v => if v % 2 = 1 then some v else none
  | _ => none

/-- All immediates have their exact LP64 bit pattern. -/
theorem tagged (p : Placement) (n : Nat) : p.word (.long (taggedWord n)) = some (taggedWord n) :=
  ite_eq_left (taggedWord_mod_two n)

/-- One concrete placement assigns equal-size slots to a finite prefix
of the blocks. This is a witness, never a requirement on the host. -/
def slots (size : Nat) (header : 8 ≤ size) (aligned : size % 4 = 0) : Placement where
  region b := if h : b.toNat * size + size ≤ 2 ^ 64 then
    some ⟨b.toNat * size, size, Nat.mul_pos b.toNat_pos (by omega),
      by rw [Nat.mul_mod, aligned]; simp, header, h⟩
    else none
  separate := by
    intro b c r s left right ne
    split at left <;> cases left
    split at right <;> cases right
    rcases Nat.lt_or_gt_of_ne (fun h : b.toNat = c.toNat => ne (Clight.Positive.toNat_injective h)) with lt | lt
    · left
      exact Nat.le_trans (Nat.le_of_eq (Nat.succ_mul b.toNat size).symm) (Nat.mul_le_mul_right size lt)
    · right
      exact Nat.le_trans (Nat.le_of_eq (Nat.succ_mul c.toNat size).symm) (Nat.mul_le_mul_right size lt)

/-- Every offset of every full slot can be observed. -/
theorem slots_read {size : Nat} (header : 8 ≤ size) (aligned : size % 4 = 0)
    (fits : b.toNat * size + size ≤ 2 ^ 64) (inside : i.toNat < size) :
    (slots size header aligned).atOffset b i = some (UInt64.ofNat (b.toNat * size + i.toNat)) := by
  simp [slots, atOffset, fits, inside, Region.word]

end Placement

end CertiLean.CompCert.V318.Concrete.Runtime.Address
