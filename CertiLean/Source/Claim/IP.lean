/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.ArrayCall
public import Std.Net.Addr

/-!
# Network address values in the Lean runtime

The single field of an address is a vector. Its runtime value is the
underlying object array, with four tagged octets or eight tagged segments.
The libuv wrappers exchange octets in network order. Their parsers and
printers remain external operations.
-/

@[expose] public section

namespace CertiLean.Source.Model

open Lean CertiLean.Runtime

/-- Address families supported by the pure conversion helpers. -/
inductive IP where
  | v4
  | v6
  deriving DecidableEq

namespace IP

/-- The Lean address type selected by the helper. -/
abbrev Addr : IP → Type
  | .v4 => Std.Net.IPv4Addr
  | .v6 => Std.Net.IPv6Addr

/-- Four octets or eight 16-bit segments. -/
def size : IP → Nat
  | .v4 => 4
  | .v6 => 8

/-- Values unboxed by the runtime when it reads the address array. -/
def words : (p : IP) → p.Addr → List Nat
  | .v4, a => a.octets.toList.map UInt8.toNat
  | .v6, a => a.segments.toList.map UInt16.toNat

/-- Both representations have a fixed number of fields. -/
@[simp] theorem length_words (p : IP) (a : p.Addr) : (p.words a).length = p.size := by
  cases p <;> simp [words, size]

/-- Every field is a tagged natural on LP64. -/
theorem small (p : IP) (a : p.Addr) : ∀ n ∈ p.words a, n < 2 ^ 16 := by
  cases p <;> intro n h <;> obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
  · exact Nat.lt_trans (UInt8.toNat_lt x) (by decide)
  · exact UInt16.toNat_lt x

/-- The fields determine the address of either family uniquely. -/
theorem words_inj {p : IP} {a b : p.Addr} (eq : p.words a = p.words b) : a = b := by
  cases p with
  | v4 =>
    obtain ⟨x⟩ := a
    obtain ⟨y⟩ := b
    have h := congrArg (List.map UInt8.ofNat) eq
    simp [words, List.map_map, Function.comp_def] at h
    exact congrArg Std.Net.IPv4Addr.mk (Vector.toList_inj.mp h)
  | v6 =>
    obtain ⟨x⟩ := a
    obtain ⟨y⟩ := b
    have h := congrArg (List.map UInt16.ofNat) eq
    simp [words, List.map_map, Function.comp_def] at h
    exact congrArg Std.Net.IPv6Addr.mk (Vector.toList_inj.mp h)

/-- The two bytes stored by the IPv6 output loop, high byte first. -/
def split (x : UInt16) : UInt8 × UInt8 := ((x >>> 8).toUInt8, x.toUInt8)

/-- The IPv6 input loop rejoins a pair of network-order bytes. -/
def join (hi lo : UInt8) : UInt16 := (hi.toUInt16 <<< 8) ||| lo.toUInt16

/-- The shifted octet and the low octet occupy disjoint bits. -/
private theorem join_toNat (hi lo : UInt8) :
    (join hi lo).toNat = hi.toNat * 256 + lo.toNat := by
  rw [join, UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16]
  change (hi.toNat <<< 8) % 65536 ||| lo.toNat = _
  have fit : hi.toNat <<< 8 < 65536 := by
    rw [Nat.shiftLeft_eq]
    have : hi.toNat < 256 := hi.toNat_lt
    omega
  rw [Nat.mod_eq_of_lt fit, ← Nat.shiftLeft_add_eq_or_of_lt (i := 8) lo.toNat_lt,
    Nat.shiftLeft_eq]

/-- The conversion to network order loses no bits of any segment. -/
theorem join_split (x : UInt16) : join (split x).1 (split x).2 = x := by
  apply UInt16.toNat_inj.mp
  have : x.toNat < 65536 := x.toNat_lt
  simp [split, join_toNat, Nat.shiftRight_eq_div_pow]
  omega

/-- Every pair of received bytes is returned in the original order. -/
theorem split_join (hi lo : UInt8) : split (join hi lo) = (hi, lo) := by
  have h : hi.toNat < 256 := hi.toNat_lt
  have l : lo.toNat < 256 := lo.toNat_lt
  apply Prod.ext <;> apply UInt8.toNat_inj.mp <;>
    simp [split, join_toNat, Nat.shiftRight_eq_div_pow] <;> omega

/-- Data as read back through the input loop from the output loop. -/
def fromNetwork : (p : IP) → p.Addr → List Nat
  | .v4, a => a.octets.toList.map UInt8.toNat
  | .v6, a => a.segments.toList.map fun x => (join (split x).1 (split x).2).toNat

/-- The loops implement the same address representation, independently of host byte order. -/
theorem network_words (p : IP) (a : p.Addr) : p.fromNetwork a = p.words a := by
  cases p <;> simp [fromNetwork, words, join_split]

/-- Reject embedded NUL bytes before calling libuv. IPv6 also rejects the
zone separator because the Lean address carries no scope identifier. -/
def rejects (p : IP) (s : String) : Bool :=
  let bytes := s.toByteArray.data.toList
  bytes.contains 0 || (p == .v6 && bytes.contains 37)

/-- The opaque address parser selected by the wrapper. -/
def parse : (p : IP) → String → Option p.Addr
  | .v4 => Std.Net.IPv4Addr.ofString
  | .v6 => Std.Net.IPv6Addr.ofString

/-- A rejected input returns none without invoking the external parser. -/
def read (p : IP) (s : String) : Option p.Addr :=
  if p.rejects s then none else p.parse s

/-- The parser sees the entire input on the accepted branch. -/
theorem read_eq {p : IP} {s : String} (h : p.rejects s = false) : p.read s = p.parse s := by
  simp [read, h]

/-- The opaque printer selected by the wrapper. -/
def render : (p : IP) → p.Addr → String
  | .v4 => Std.Net.IPv4Addr.toString
  | .v6 => Std.Net.IPv6Addr.toString

end IP

end CertiLean.Source.Model
