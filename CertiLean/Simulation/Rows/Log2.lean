/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.Loop
public import CertiLean.Simulation.Rows.Unsigned

import all Init.Data.Fin.Log2
import all Init.Data.UInt.Log2

/-!
# `lean_uintN_log2` computes `UIntN.log2`

`computes_log2` states, at every width `t` (`UIntType`), that the Clight body
`UIntHeaderClight.log2 t.width first result` of `lean_uintN_log2` (`Runtime.Header.Inline.Log2`),
run by the concrete model on the word `a`, returns `t.log2 a` (`UInt8.log2`, …, `USize.log2`),
assuming `System.Platform.numBits = 64` at `size_t` (`UIntType.Platform`) and that the parameter
`first` and the variable `result` are distinct. The proof runs the loop by `Runs`
(`Runtime.Header.Inline.Loop`, `computes_of_runs`):

* `toNat`, `word`, `size`, `log2`: the `Nat` of a word, the word of a `Nat`, the number of words
  and the logarithm at the width, with `toNat_lt`, `toNat_inj`, `toNat_add_one`, `toNat_div_two`,
  `toNat_word_zero` and `toNat_log2`;
* `probe_ge`, `probe_add`, `probe_div`, `probe_zero`, `probe_casted`: the values of the
  expressions `a >= 2`, `res + 1`, `a / 2` and `0` of the body and the casts of the assignments,
  at a fixed width (`probe_*_fixed`) and at `size_t` through `UInt64`
  (`usize_toUInt64_add_one`, `usize_toUInt64_div_two`);
* `runs_log2Loop`: the loop from `a = x` and `res = r` completes with `r + Nat.log2 x` in `res`, by
  induction on `x`.
-/

@[expose] public section

/- `simp` closes `x == x` with `BEq.rfl`, whose `ReflBEq` instance for a decidable equality Lean finds through
`EquivBEq.toReflBEq` and `Std.LawfulBEqOrd.equivBEq` first, and so names `Std.TransCmp`, `Std.LawfulOrderOrd` and
four more Std order classes. In this module the local instances below find it through `LawfulBEq.toReflBEq` and
the decidable equality's `instLawfulBEq` instead. -/
attribute [local instance high] LawfulBEq.toReflBEq instLawfulBEq instEquivBEqOfLawfulBEq

namespace CertiLean.Tactic.Header.UIntType

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.CompCert.V318.Concrete.Laws

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- The `Nat` of a word. -/
abbrev toNat : (t : UIntType) → t.Carrier → Nat
  | .uint8 => UInt8.toNat | .uint16 => UInt16.toNat | .uint32 => UInt32.toNat
  | .uint64 => UInt64.toNat | .usize => USize.toNat

/-- The word of `n`, modulo the size of the width. -/
abbrev word : (t : UIntType) → Nat → t.Carrier
  | .uint8 => UInt8.ofNat | .uint16 => UInt16.ofNat | .uint32 => UInt32.ofNat
  | .uint64 => UInt64.ofNat | .usize => USize.ofNat

/-- The number of words of the width. -/
abbrev size : UIntType → Nat
  | .uint8 => UInt8.size | .uint16 => UInt16.size | .uint32 => UInt32.size
  | .uint64 => UInt64.size | .usize => USize.size

/-- `UInt8.log2`, …, `USize.log2`. -/
abbrev log2 : (t : UIntType) → t.Carrier → t.Carrier
  | .uint8 => UInt8.log2 | .uint16 => UInt16.log2 | .uint32 => UInt32.log2
  | .uint64 => UInt64.log2 | .usize => USize.log2

/-- The `Nat` of a word is below the number of words. -/
theorem toNat_lt (t : UIntType) (x : t.Carrier) : t.toNat x < t.size := by
  cases t
  · exact x.toFin.isLt
  · exact x.toFin.isLt
  · exact x.toFin.isLt
  · exact x.toFin.isLt
  · exact x.toFin.isLt

/-- Two words with the same `Nat` are equal. -/
theorem toNat_inj (t : UIntType) {x y : t.Carrier} (h : t.toNat x = t.toNat y) : x = y := by
  cases t
  · exact UInt8.toNat_inj.mp h
  · exact UInt16.toNat_inj.mp h
  · exact UInt32.toNat_inj.mp h
  · exact UInt64.toNat_inj.mp h
  · exact USize.toNat_inj.mp h

/-- `r + 1` does not wrap when `r + 1` is below the number of words. -/
theorem toNat_add_one (t : UIntType) (r : t.Carrier) (h : t.toNat r + 1 < t.size) :
    t.toNat (t.add r (t.word 1)) = t.toNat r + 1 := by
  cases t
  · have h' : r.toNat + 1 < 256 := h
    show ((r + 1 : UInt8)).toNat = r.toNat + 1
    rw [UInt8.toNat_add, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by decide))]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq h' UInt8.two_pow_8_eq.symm)
  · have h' : r.toNat + 1 < 65536 := h
    show ((r + 1 : UInt16)).toNat = r.toNat + 1
    rw [UInt16.toNat_add, UInt16.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by decide))]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq h' UInt16.two_pow_16_eq.symm)
  -- At 32 and 64 bits the cases unfold `UIntType` only by `rfl` facts over variables and reach the literal
  -- only through `two_pow_32_eq` and `two_pow_64_eq`, so no conversion step computes with it.
  · have ht : ∀ x : UInt32, UIntType.toNat .uint32 x = x.toNat := fun _ => rfl
    have ha : ∀ a c : UInt32, UIntType.add .uint32 a c = a + c := fun _ _ => rfl
    have hw : ∀ n : Nat, UIntType.word .uint32 n = UInt32.ofNat n := fun _ => rfl
    have hs : UInt32.size = UIntType.size .uint32 := rfl
    have hp : UInt32.size = 2 ^ 32 :=
      (rfl : (4294967296 : Nat) = UInt32.size).symm.trans UIntWidth.two_pow_32_eq.symm
    rw [ht, ← hs] at h
    rw [ha, hw, ht, ht, UInt32.toNat_add, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by decide))]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq h hp)
  · have ht : ∀ x : UInt64, UIntType.toNat .uint64 x = x.toNat := fun _ => rfl
    have ha : ∀ a c : UInt64, UIntType.add .uint64 a c = a + c := fun _ _ => rfl
    have hw : ∀ n : Nat, UIntType.word .uint64 n = UInt64.ofNat n := fun _ => rfl
    have hs : UInt64.size = UIntType.size .uint64 := rfl
    have hp : UInt64.size = 2 ^ 64 :=
      (rfl : (18446744073709551616 : Nat) = UInt64.size).symm.trans UInt64.two_pow_64_eq.symm
    rw [ht, ← hs] at h
    rw [ha, hw, ht, ht, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by decide))]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq h hp)
  · have h' : r.toNat + 1 < 2 ^ System.Platform.numBits := h
    show ((r + 1 : USize)).toNat = r.toNat + 1
    rw [USize.toNat_add, USize.toNat_ofNat, Nat.mod_eq_of_lt USize.one_lt_two_pow_numBits]
    exact Nat.mod_eq_of_lt h'

/-- The `Nat` of `x / 2` is that of `x` divided by `2`. -/
theorem toNat_div_two (t : UIntType) (x : t.Carrier) :
    t.toNat (t.div x (t.word 2)) = t.toNat x / 2 := by
  cases t
  · show ((x / 2 : UInt8)).toNat = x.toNat / 2
    rw [UInt8.toNat_div]
    rfl
  · show ((x / 2 : UInt16)).toNat = x.toNat / 2
    rw [UInt16.toNat_div]
    rfl
  · show ((x / 2 : UInt32)).toNat = x.toNat / 2
    rw [UInt32.toNat_div]
    rfl
  · show ((x / 2 : UInt64)).toNat = x.toNat / 2
    rw [UInt64.toNat_div]
    rfl
  · show ((x / 2 : USize)).toNat = x.toNat / 2
    rw [USize.toNat_div, USize.toNat_ofNat_of_lt USize.two_lt_size]

/-- The `Nat` of the word `0` is `0`. -/
theorem toNat_word_zero (t : UIntType) : t.toNat (t.word 0) = 0 := by
  cases t <;> simp

/-- The `Nat` of `t.log2 x` is `Nat.log2` of that of `x`. -/
theorem toNat_log2 (t : UIntType) (x : t.Carrier) : t.toNat (t.log2 x) = Nat.log2 (t.toNat x) := by
  cases t <;> rfl

/-- The `int` constant `1`, sign-extended to 64 bits. -/
theorem toLong_one : Word32.toLong .signed 1 = 1 := by decide

/-- The `int` constant `2`, sign-extended to 64 bits. -/
theorem toLong_two : Word32.toLong .signed 2 = 2 := by decide

/-- The `uint8_t` and `uint16_t` constant `1` widened to `uint32_t`, through `toNat`.
`probe_add_fixed` rewrites with them, so that its proof does not leave the conversions
`UInt8.toUInt32 1 ≟ 1` and `UInt16.toUInt32 1 ≟ 1` to the kernel. -/
theorem widen_one : (1 : UInt8).toUInt32 = 1 ∧ (1 : UInt16).toUInt32 = 1 :=
  ⟨UInt32.toNat_inj.mp (by rw [UInt8.toNat_toUInt32, UInt8.toNat_one, UInt32.toNat_one]),
    UInt32.toNat_inj.mp (by rw [UInt16.toNat_toUInt32, UInt16.toNat_one, UInt32.toNat_one])⟩

/-- The `uint8_t` and `uint16_t` constant `2` widened to `uint32_t`, and their bits widened to 32
bits, through `toNat` and `mod_two_pow_of_lt`. `probe_div_fixed` rewrites `2#32` with the last two,
so that the division lemmas `UInt8.signedDiv?_setWidth` and `UInt16.signedDiv?_setWidth` apply
without the conversion `setWidth 32 (2 : UInt8).toBitVec ≟ 2#32` (or at `UInt16`) in the kernel,
and the quotient with the first two, without `UInt8.toUInt32 2 ≟ 2` (or at `UInt16`). -/
theorem widen_two : (2 : UInt8).toUInt32 = 2 ∧ (2 : UInt16).toUInt32 = 2 ∧
    BitVec.setWidth 32 (2 : UInt8).toBitVec = 2#32 ∧
    BitVec.setWidth 32 (2 : UInt16).toBitVec = 2#32 :=
  ⟨UInt32.toNat_inj.mp ((UInt8.toNat_toUInt32 _).trans
      ((UInt8.toNat_ofNat.trans
          (mod_two_pow_of_lt (n := 2) (k := 2) (w := 8) (by decide) (by decide))).trans
        (UInt32.toNat_ofNat.trans
          (mod_two_pow_of_lt (n := 2) (k := 2) (w := 32) (by decide) (by decide))).symm)),
    UInt32.toNat_inj.mp ((UInt16.toNat_toUInt32 _).trans
      ((UInt16.toNat_ofNat.trans
          (mod_two_pow_of_lt (n := 2) (k := 2) (w := 16) (by decide) (by decide))).trans
        (UInt32.toNat_ofNat.trans
          (mod_two_pow_of_lt (n := 2) (k := 2) (w := 32) (by decide) (by decide))).symm)),
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
        UInt8.toNat_ofNat.trans
          (mod_two_pow_of_lt (n := 2) (k := 2) (w := 8) (by decide) (by decide)),
        BitVec.toNat_ofNat]),
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth, UInt16.toNat_toBitVec,
        UInt16.toNat_ofNat.trans
          (mod_two_pow_of_lt (n := 2) (k := 2) (w := 16) (by decide) (by decide)),
        BitVec.toNat_ofNat])⟩

/-- `a >= 2` is the Boolean of `2 ≤ a`, at a width other than `size_t`. -/
theorem probe_ge_fixed (t : UIntType) (fixed : t ≠ .usize) (x : t.Carrier) (m : Memory.State) :
    ∃ c, (clightModel program runtime).binary .greaterEqual (t.value x) t.width.type
        (Value.int 2) UIntHeaderClight.intType m = some c ∧
      (clightModel program runtime).boolValue c UIntHeaderClight.intType m =
        some (decide (2 ≤ t.toNat x)) := by
  cases t
  · have h' : FixedWord.signedLessEqual 2 x.toUInt32 = decide (2 ≤ x.toNat) := by
      simpa [UInt8.le_iff_toNat_le] using UInt8.signedLessEqual_toUInt32 2 x
    by_cases h : 2 ≤ x.toNat <;> simp [header_simp, h', h]
  · have h' : FixedWord.signedLessEqual 2 x.toUInt32 = decide (2 ≤ x.toNat) := by
      simpa [UInt16.le_iff_toNat_le] using UInt16.signedLessEqual_toUInt32 2 x
    by_cases h : 2 ≤ x.toNat <;> simp [header_simp, h', h]
  · by_cases h : 2 ≤ x.toNat <;> simp [header_simp, BitVec.ule, h]
  · by_cases h : 2 ≤ x.toNat <;> simp [header_simp, toLong_two, BitVec.ule, h]
  · exact absurd rfl fixed

/-- `res + 1`, cast to the width, is `r + 1`, at a width other than `size_t`. -/
theorem probe_add_fixed (t : UIntType) (fixed : t ≠ .usize) (r : t.Carrier) (m : Memory.State) :
    ∃ s, (clightModel program runtime).binary .add (t.value r) t.width.type
        (Value.int 1) UIntHeaderClight.intType m = some s ∧
      (clightModel program runtime).cast s t.width.operationType t.width.type m =
        some (t.value (t.add r (t.word 1))) := by
  cases t
  · simp [header_simp]
    rw [← widen_one.1]
    exact UInt8.add_toUInt32 r 1
  · simp [header_simp]
    rw [← widen_one.2]
    exact UInt16.add_toUInt32 r 1
  · simp [header_simp]
    rfl
  · simp [header_simp, toLong_one]
    rfl
  · exact absurd rfl fixed

/-- `a / 2`, cast to the width, is `x / 2`, at a width other than `size_t`. -/
theorem probe_div_fixed (t : UIntType) (fixed : t ≠ .usize) (x : t.Carrier) (m : Memory.State) :
    ∃ s, (clightModel program runtime).binary .div (t.value x) t.width.type
        (Value.int 2) UIntHeaderClight.intType m = some s ∧
      (clightModel program runtime).cast s t.width.operationType t.width.type m =
        some (t.value (t.div x (t.word 2))) := by
  cases t
  · simp [header_simp]
    rw [← widen_two.2.2.1]
    refine ⟨_, ⟨_, UInt8.signedDiv?_setWidth x 2 (by decide), rfl⟩, ?_⟩
    simp only [UInt32.ofBitVec_toBitVec]
    rw [UInt8.div_toUInt32_mod, widen_two.1]
  · simp [header_simp]
    rw [← widen_two.2.2.2]
    refine ⟨_, ⟨_, UInt16.signedDiv?_setWidth x 2 (by decide), rfl⟩, ?_⟩
    simp only [UInt32.ofBitVec_toBitVec]
    rw [UInt16.div_toUInt32_mod, widen_two.2.1]
  · simp [header_simp]
  · simp [header_simp, toLong_two]
  · exact absurd rfl fixed

/-- `res = 0` at a width other than `size_t`. -/
theorem probe_zero_fixed (t : UIntType) (fixed : t ≠ .usize) (m : Memory.State) :
    (clightModel program runtime).cast (Value.int 0) UIntHeaderClight.intType t.width.type m =
      some (t.value (t.word 0)) := by
  cases t <;> first | exact absurd rfl fixed | simp [header_simp]

/-- `(r + 1).toUInt64` of a `USize` `r` is `r.toUInt64 + 1` on 64-bit targets. -/
theorem usize_toUInt64_add_one (numBits : System.Platform.numBits = 64) (r : USize) :
    (USize.add r (USize.ofNat 1)).toUInt64 = UInt64.add r.toUInt64 (UInt64.ofNat 1) := by
  show (r + 1 : USize).toUInt64 = r.toUInt64 + 1
  apply UInt64.toNat_inj.1
  rw [USize.toNat_toUInt64, USize.toNat_add, UInt64.toNat_add, USize.toNat_toUInt64,
    USize.toNat_ofNat, Nat.mod_eq_of_lt USize.one_lt_two_pow_numBits, UInt64.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by decide)), numBits]

/-- `(x / 2).toUInt64` of a `USize` `x` is `x.toUInt64 / 2`. -/
theorem usize_toUInt64_div_two (x : USize) :
    (USize.div x (USize.ofNat 2)).toUInt64 = UInt64.div x.toUInt64 (UInt64.ofNat 2) := by
  rw [USize.toUInt64_div, USize.toUInt64_ofNat' USize.two_lt_size]

/-- `a >= 2` at every width; a `size_t` is the `long` of its `UInt64` (`UIntType.value`). -/
theorem probe_ge (t : UIntType) (x : t.Carrier) (m : Memory.State) :
    ∃ c, (clightModel program runtime).binary .greaterEqual (t.value x) t.width.type
        (Value.int 2) UIntHeaderClight.intType m = some c ∧
      (clightModel program runtime).boolValue c UIntHeaderClight.intType m =
        some (decide (2 ≤ t.toNat x)) := by
  cases t
  · exact probe_ge_fixed .uint8 (by decide) x m
  · exact probe_ge_fixed .uint16 (by decide) x m
  · exact probe_ge_fixed .uint32 (by decide) x m
  · exact probe_ge_fixed .uint64 (by decide) x m
  · exact probe_ge_fixed .uint64 (by decide) x.toUInt64 m

/-- `res++` at every width, assuming `System.Platform.numBits = 64` at `size_t`
(`UIntType.Platform`). -/
theorem probe_add (t : UIntType) (platform : t.Platform) (r : t.Carrier) (m : Memory.State) :
    ∃ s, (clightModel program runtime).binary .add (t.value r) t.width.type
        (Value.int 1) UIntHeaderClight.intType m = some s ∧
      (clightModel program runtime).cast s t.width.operationType t.width.type m =
        some (t.value (t.add r (t.word 1))) := by
  cases t
  · exact probe_add_fixed .uint8 (by decide) r m
  · exact probe_add_fixed .uint16 (by decide) r m
  · exact probe_add_fixed .uint32 (by decide) r m
  · exact probe_add_fixed .uint64 (by decide) r m
  · obtain ⟨s, binary, cast⟩ :=
      probe_add_fixed (program := program) (runtime := runtime) .uint64 (by decide) r.toUInt64 m
    exact ⟨s, binary, cast.trans
      (congrArg (fun w => some (Value.long w)) (usize_toUInt64_add_one platform r).symm)⟩

/-- `a /= 2` at every width. -/
theorem probe_div (t : UIntType) (x : t.Carrier) (m : Memory.State) :
    ∃ s, (clightModel program runtime).binary .div (t.value x) t.width.type
        (Value.int 2) UIntHeaderClight.intType m = some s ∧
      (clightModel program runtime).cast s t.width.operationType t.width.type m =
        some (t.value (t.div x (t.word 2))) := by
  cases t
  · exact probe_div_fixed .uint8 (by decide) x m
  · exact probe_div_fixed .uint16 (by decide) x m
  · exact probe_div_fixed .uint32 (by decide) x m
  · exact probe_div_fixed .uint64 (by decide) x m
  · obtain ⟨s, binary, cast⟩ :=
      probe_div_fixed (program := program) (runtime := runtime) .uint64 (by decide) x.toUInt64 m
    exact ⟨s, binary, cast.trans
      (congrArg (fun w => some (Value.long w)) (usize_toUInt64_div_two x).symm)⟩

/-- `res = 0` at every width. -/
theorem probe_zero (t : UIntType) (m : Memory.State) :
    (clightModel program runtime).cast (Value.int 0) UIntHeaderClight.intType t.width.type m =
      some (t.value (t.word 0)) := by
  cases t
  · exact probe_zero_fixed .uint8 (by decide) m
  · exact probe_zero_fixed .uint16 (by decide) m
  · exact probe_zero_fixed .uint32 (by decide) m
  · exact probe_zero_fixed .uint64 (by decide) m
  · exact (probe_zero_fixed .uint64 (by decide) m).trans
      (congrArg (fun w => some (Value.long w)) usize_toUInt64_zero.symm)

/-- A word of the width is a value of its C type (`CastedValue`). -/
theorem probe_casted (t : UIntType) (x : t.Carrier) :
    CastedValue (clightModel program runtime) t.width.type (t.value x) := by
  cases t
  · exact UIntWidth.uint8.castedValue x
  · exact UIntWidth.uint16.castedValue x
  · exact UIntWidth.uint32.castedValue x
  · exact UIntWidth.uint64.castedValue x
  · exact UIntWidth.uint64.castedValue x.toUInt64

/-- The C type of a width is a by-value type. -/
theorem byValueType (t : UIntType) : ByValueType t.width.type := by
  cases t <;> constructor

/-- The loop of `lean_uintN_log2` from `a = x` and `res = r`. -/
theorem runs_log2Loop (t : UIntType) (platform : t.Platform)
    {locals : LocalEnvironment (clightModel program runtime)} {returnType : Clight.CType}
    {temps : TempEnvironment (clightModel program runtime)}
    {first result : Clight.Ident} {firstBlock resultBlock : Block}
    (firstLookup : locals first = some (firstBlock, t.width.type))
    (resultLookup : locals result = some (resultBlock, t.width.type))
    (blocks : firstBlock ≠ resultBlock) :
    ∀ (n : Nat) (x r : t.Carrier) (memory : Memory.State), t.toNat x = n →
      t.toNat r + Nat.log2 n < t.size →
      Memory.LocalAllocationInvariant program.composites locals memory →
      (clightModel program runtime).dereference t.width.type memory firstBlock
        (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield
        (t.value x) →
      (clightModel program runtime).dereference t.width.type memory resultBlock
        (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield
        (t.value r) →
      ∃ memory' r', Runs (clightModel program runtime) locals returnType
          (UIntHeaderClight.log2Loop t.width first result) temps memory
          (.normal temps memory') ∧
        Memory.LocalAllocationInvariant program.composites locals memory' ∧
        (clightModel program runtime).dereference t.width.type memory' resultBlock
          (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield
          (t.value r') ∧ t.toNat r' = t.toNat r + Nat.log2 n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro x r memory hx bound invariant derefFirst derefResult
  obtain ⟨c, hc, hb⟩ := probe_ge (program := program) (runtime := runtime) t x memory
  have condition : EvalExpr (clightModel program runtime) locals temps memory
      (.binary .greaterEqual (.variable first t.width.type)
        (.constInt 2 UIntHeaderClight.intType) UIntHeaderClight.intType) c :=
    .binary (.lvalue (EvalLValue.local firstLookup) derefFirst) .constInt hc
  rw [hx] at hb
  by_cases two : 2 ≤ n
  · have hlog : Nat.log2 n = Nat.log2 (n / 2) + 1 := by
      rw [Nat.log2_def]
      simp [two]
    have bound₁ : t.toNat r + 1 < t.size := by omega
    obtain ⟨s, hs, hcs⟩ := probe_add (program := program) (runtime := runtime) t platform r memory
    obtain ⟨memory₁, assign₁⟩ := invariant.toStoresAvailable.scalar (byValueType t) resultLookup
      (value := t.value (t.add r (t.word 1)))
    have derefResult₁ := (byValueAssignment program runtime).byValueReadback (byValueType t)
      ((byValueAssignment program runtime).castedAfterCast hcs) assign₁
    have derefFirst₁ := (assignmentSeparation program runtime).preservesOtherDereference
      (Ne.symm blocks) assign₁ derefFirst
    have invariant₁ := invariant.assign assign₁
    obtain ⟨d, hd, hcd⟩ := probe_div (program := program) (runtime := runtime) t x memory₁
    obtain ⟨memory₂, assign₂⟩ := invariant₁.toStoresAvailable.scalar (byValueType t) firstLookup
      (value := t.value (t.div x (t.word 2)))
    have derefFirst₂ := (byValueAssignment program runtime).byValueReadback (byValueType t)
      ((byValueAssignment program runtime).castedAfterCast hcd) assign₂
    have derefResult₂ := (assignmentSeparation program runtime).preservesOtherDereference
      blocks assign₂ derefResult₁
    have invariant₂ := invariant₁.assign assign₂
    have half : t.toNat (t.div x (t.word 2)) = n / 2 := by rw [toNat_div_two t, hx]
    have bound₂ : t.toNat (t.add r (t.word 1)) + Nat.log2 (n / 2) < t.size := by
      rw [toNat_add_one t r bound₁]
      omega
    obtain ⟨memory₃, r', rest, invariant₃, derefResult₃, hr'⟩ :=
      ih (n / 2) (by omega) _ _ memory₂ half bound₂ invariant₂ derefFirst₂ derefResult₂
    refine ⟨memory₃, r', ?_, invariant₃, derefResult₃, ?_⟩
    · refine Runs.loopNext (Runs.sequence (Runs.ifThenElse condition hb ?_)
        (Runs.sequence
          (Runs.assign resultLookup
            (.binary (.lvalue (EvalLValue.local resultLookup) derefResult) .constInt hs) hcs
            assign₁)
          (Runs.assign firstLookup
            (.binary (.lvalue (EvalLValue.local firstLookup) derefFirst₁) .constInt hd) hcd
            assign₂)))
        (Or.inl rfl) Runs.skip rest
      rw [decide_eq_true two]
      exact Runs.skip
    · rw [hr', toNat_add_one t r bound₁, hlog]
      omega
  · have hlog : Nat.log2 n = 0 := by
      rw [Nat.log2_def]
      simp [two]
    refine ⟨memory, r, Runs.loopBreak (Runs.sequenceBreak (Runs.ifThenElse condition hb ?_)),
      invariant, derefResult, by rw [hlog, Nat.add_zero]⟩
    rw [decide_eq_false two]
    exact Runs.break

/-- `lean_uintN_log2` on `a` returns `t.log2 a`, at every width, assuming
`System.Platform.numBits = 64` at `size_t` (`UIntType.Platform`). -/
theorem computes_log2 (t : UIntType) (platform : t.Platform) {first result : Clight.Ident}
    (distinct : first ≠ result) (a : t.Carrier) :
    Computes program runtime (UIntHeaderClight.log2 t.width first result) [t.value a]
      (t.value (t.log2 a)) := by
  refine computes_of_runs ?_ ?_ rfl ?_
  · simp [UIntHeaderClight.log2, distinct]
  · intro parameter member
    simp only [UIntHeaderClight.log2, List.mem_singleton] at member
    subst member
    exact byValueType t
  · intro initialMemory locals temps bodyMemory entry
    obtain ⟨firstBlock, firstLookup, derefFirst⟩ :=
      entry.parameterDereference (assignmentSeparation program runtime)
        ((functionEntryLocalBlocksInjective program runtime) entry)
        (ParameterValueMember.head _ _)
        ((byValueAssignment program runtime).byValueReadback (byValueType t) (probe_casted t a))
    obtain ⟨resultBlock, resultLookup⟩ :=
      entry.variableLookup (List.mem_singleton_self (result, t.width.type))
    have blocks : firstBlock ≠ resultBlock := fun h =>
      distinct ((functionEntryLocalBlocksInjective program runtime) entry firstLookup
        resultLookup h)
    have invariant := Memory.functionEntry_localAllocationInvariant program runtime entry
    have zero := probe_zero (program := program) (runtime := runtime) t bodyMemory
    obtain ⟨memory₀, assign₀⟩ := invariant.toStoresAvailable.scalar (byValueType t) resultLookup
      (value := t.value (t.word 0))
    have derefResult₀ := (byValueAssignment program runtime).byValueReadback (byValueType t)
      ((byValueAssignment program runtime).castedAfterCast zero) assign₀
    have derefFirst₀ := (assignmentSeparation program runtime).preservesOtherDereference
      (Ne.symm blocks) assign₀ derefFirst
    have bound : t.toNat (t.word 0) + Nat.log2 (t.toNat a) < t.size := by
      have := Nat.log2_le_self (t.toNat a)
      have := t.toNat_lt a
      rw [toNat_word_zero]
      omega
    obtain ⟨memory₁, r, loop, -, derefResult₁, hr⟩ :=
      runs_log2Loop (returnType := t.width.type) (temps := temps) t platform firstLookup
        resultLookup blocks _ a (t.word 0) memory₀ rfl bound (invariant.assign assign₀)
        derefFirst₀ derefResult₀
    have hr' : r = t.log2 a := t.toNat_inj (by rw [hr, toNat_word_zero, toNat_log2, Nat.zero_add])
    subst hr'
    exact ⟨memory₁, .sequence (.assign resultLookup .constInt zero assign₀)
      (.sequence loop (.returnSome (.lvalue (EvalLValue.local resultLookup) derefResult₁)
        (probe_casted t _ memory₁)))⟩

end CertiLean.Tactic.Header.UIntType
