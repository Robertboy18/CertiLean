/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Array.Replicate
public import CertiLean.Contract.Scalar.Array
public import CertiLean.Contract.String.Byte
public import CertiLean.Source.Claim.IPCall

/-!
# Reading an address or a text buffer from memory

The address helpers in `src/runtime/uv/net_addr.cpp` read four or eight
tagged words. An IPv6 segment occupies one full object slot. The size
in the header is checked separately from the slot loads.
-/

@[expose] public section

namespace CertiLean.Source.Model.IP

/-- Narrow the unboxed words to the element type of the address vector. -/
def fromWords : (p : IP) → (ns : List Nat) → ns.length = p.size → p.Addr
  | .v4, ns, h => ⟨⟨(ns.map UInt8.ofNat).toArray, by simpa [size] using h⟩⟩
  | .v6, ns, h => ⟨⟨(ns.map UInt16.ofNat).toArray, by simpa [size] using h⟩⟩

/-- Narrowing the fields of a represented address recovers the input. -/
theorem fromWords_words (p : IP) (a : p.Addr) :
    p.fromWords (p.words a) (p.length_words a) = a := by
  apply words_inj
  cases p <;> simp [fromWords, words, List.map_map, Function.comp_def]

end CertiLean.Source.Model.IP

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.IP

open CertiLean.Source.Model CertiLean.Source.Claim

/-- The boxed fields shared by `lean_array_set_core` and `array_uget`. -/
def tags (xs : List Nat) : List Value := xs.map (fun x => .long (taggedWord x))

/-- Each address has a fixed size word and one immediate object per field. -/
def VectorAt (p : IP) (a : p.Addr) (m : Memory.State) (b : Block) : Prop :=
  m.load .int64 b 8 = some (.long (UInt64.ofNat p.size)) ∧
    ArraySlots m b (tags (p.words a))

/-- A freshly initialized address array satisfies the read contract. -/
theorem VectorAt.of_rep {p : IP} {a : p.Addr} {m : Memory.State} {b : Block}
    (rep : (arrayRep valueRep).holds m (tags (p.words a)) (.pointer b Offset.zero)) :
    VectorAt p a m b := by
  obtain ⟨_, _, xs, eq, fields, len, slots, held⟩ := rep
  cases eq
  obtain rfl : xs = tags (p.words a) := List.ext_getElem len fun i hx hy => held i hy hx
  exact ⟨by simpa [tags] using fields.2.1, slots⟩

/-- Reading an address needs only its own block. -/
theorem VectorAt.agrees {p : IP} {a : p.Addr} {m n : Memory.State} {b : Block}
    (atM : VectorAt p a m b) (same : m.AgreesAt n b) : VectorAt p a n b := by
  refine ⟨?_, fun i h => ?_⟩
  · rw [← same.load]; exact atM.1
  · rw [← same.load]; exact atM.2 i h

/-- The runtime reads one slot at the layout's object stride. -/
def load (m : Memory.State) (b : Block) (i : Nat) : Nat :=
  unboxedWord ((m.load .int64 b ((arrayDataOffset + 8 * i : Nat) : Int)).getD .undefined)

/-- Reading every slot and stripping the tag recovers the elements in order. -/
theorem VectorAt.loaded {p : IP} {a : p.Addr} {m : Memory.State} {b : Block}
    (atM : VectorAt p a m b) : (List.range p.size).map (load m b) = p.words a := by
  refine List.ext_getElem (by simp) fun i hi hj => ?_
  have fits : (p.words a)[i] < Source.Model.bound :=
    Nat.lt_trans (p.small a _ (List.getElem_mem hj)) (by decide)
  have slot := atM.2 i (by simpa [tags] using hj)
  simp only [tags, List.getElem_map] at slot
  simp only [List.getElem_map, List.getElem_range, load, slot, Option.getD_some, unboxedWord,
    MpzGhost.taggedWord_toNat fits]
  omega

/-- Inputs are borrowed objects, at offset zero. -/
def Holds : (op : IPOp) → op.Input → Memory.State → Value → Prop
  | .parse _, text, m, v => stringRep.holds m text v
  | .render p, a, m, v => ∃ b, v = .pointer b Offset.zero ∧ VectorAt p a m b

/-- Read the argument according to the ABI of the selected wrapper. -/
def input : (op : IPOp) → Memory.State → Value → Option op.Input
  | .parse _, m, .pointer b _ => stringTextModel m b
  | .render p, m, .pointer b _ => do
      let .long n ← m.load .int64 b 8 | none
      guard (n == UInt64.ofNat p.size)
      return p.fromWords ((List.range p.size).map (load m b)) (by simp)
  | _, _, _ => none

/-- The concrete input model reads the exact source argument in both directions. -/
theorem input_eq {op : IPOp} {x : op.Input} {m : Memory.State} {v : Value}
    (holds : Holds op x m v) : input op m v = some x := by
  cases op with
  | parse p =>
    obtain ⟨b, rfl, _⟩ := show stringRep.holds m x v from holds
    exact stringTextModel_of_holds (stringRep_object holds)
  | render p =>
    obtain ⟨b, rfl, atM⟩ := holds
    simp [input, atM.1, atM.loaded, IP.fromWords_words, guard]

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.IP
