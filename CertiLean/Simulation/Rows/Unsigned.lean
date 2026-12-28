/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Simulation.Rows.Row

public import CertiLean.Simulation.Rows.Word

/-!
# The unsigned-integer functions of `lean.h`, once over the width

`lean.h` implements the operations of `UInt8`, `UInt16`, `UInt32`, `UInt64` and `USize` by
`static inline` functions with the same C body at each width (`Runtime.Header.Inline.UInt`).
This module states their header theorems once, over the Lean type `t : UIntType`: for every
program, runtime, distinct parameter identifiers and arguments `a` and `b` of the Lean type
`t.Carrier`, the transcribed body at the C types `t.width`, run by the concrete model
`Concrete.clightModel program runtime` on the values `t.value a` and `t.value b`, returns the value
of the Lean operation (`Computes`):

* `computes_add`, `computes_sub`, `computes_mul`, `computes_div`, `computes_mod`: `t.add`, …,
  `t.mod` (`UInt8.add`, …), the zero divisor included;
* `computes_land`, `computes_lor`, `computes_xor`, `computes_shiftLeft`, `computes_shiftRight`,
  `computes_complement`, `computes_neg`: the bitwise operations, the shifts (the shift amount
  reduced modulo the width), the complement and the negation;
* `computes_decEq`, `computes_decLt`, `computes_decLe`: the Boolean of the decision as a
  `uint8_t`;
* `computes_conversion`: the conversion `t.convert s` of `s` to `t`.

The rows of `size_t` that wrap around (`add`, `sub`, `complement`, `neg`, and the conversion of
`uint64_t` to `size_t`) assume `System.Platform.numBits = 64` (`UIntType.Platform`,
`UIntType.ConversionPlatform`); the bodies of `mul` and of the shifts at
`UIntHeaderClight.Width.usize` are not those of `lean.h` (`return a1*a2;`,
`b % (sizeof(size_t) * 8)`), and these theorems exclude `USize`. `computes_sizeMul` states
`lean_usize_mul`, the body `return a1*a2;` (`UIntHeaderClight.sizeMul`), under the same
premise, and `UIntType.computes_sizeShiftLeft` and `computes_sizeShiftRight`
(`Tactic.Header.SizeShift`) state the shifts `lean_usize_shift_left` and `lean_usize_shift_right`
(`UIntHeaderClight.sizeShiftLeft`, `sizeShiftRight`). Every proof here is `cases` on the width and
`header_computes` at the simp set `header_simp` (`Simulation.Rows.Word`), with the distinctness of
the parameters and the case hypotheses only (`computes_add`, `computes_sub`, `computes_mul`,
`computes_div`, `computes_mod`, `computes_complement` and `computes_neg` with `bindSome` for
`Option.bind_some`, `computes_mul` with `uint32_toUInt64_one`, `computes_div` and `computes_mod` with
`usize_toUInt64_zero`, and `computes_decEq`, `computes_decLt` and `computes_decLe` with
`false_toUInt8_toUInt32`), but the 8-, 16- and 32-bit cases of `computes_mul` and the fixed
widths of `computes_shiftLeft` and `computes_shiftRight`, which run the body one step at a time
(`mul_exec_uint8`, `mul_exec_uint16`, `mul_exec_uint32`, `shift_exec_uint8`, …, `shift_exec_uint64`).
The header rows of
`Tactic.Header.UInt8`, …, `Tactic.Header.USize` are their instances.
-/

@[expose] public section

/- `simp` closes `a ≤ a` with `Std.le_refl`, whose `Std.Refl` instance Lean finds through the type's
`Std.LinearOrderPackage` (`Std.instReflLeOfIsPreorder`, at `Int` and the fixed-width integers), and so names
`Std.LawfulOrderOrd`, `Std.LawfulOrderBEq` and four more Std order classes. This module's `simp` calls close it
with the type's own `le_refl` (`Int.le_refl`, `UInt32.le_refl`, ..., also `@[simp]`) instead. -/
attribute [-simp] Std.le_refl

/- `simp` closes `x == x` with `BEq.rfl`, whose `ReflBEq` instance for a decidable equality Lean finds through
`EquivBEq.toReflBEq` and `Std.LawfulBEqOrd.equivBEq` first, and so names `Std.TransCmp`, `Std.LawfulOrderOrd` and
four more Std order classes. In this module the local instances below find it through `LawfulBEq.toReflBEq` and
the decidable equality's `instLawfulBEq` instead. -/
attribute [local instance high] LawfulBEq.toReflBEq instLawfulBEq instEquivBEqOfLawfulBEq

namespace CertiLean.Tactic.Header

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC

/-- The unsigned integer types of Lean whose operations `lean.h` implements by the bodies of
`Runtime.Header.Inline.UInt`: the five kinds `EmitC.OfNatClight.Kind` of the words of `lean.h`,
`.uint8` (`UInt8`, `uint8_t`), `.uint16` (`UInt16`, `uint16_t`), `.uint32` (`UInt32`, `uint32_t`),
`.uint64` (`UInt64`, `uint64_t`) and `.usize` (`USize`, `size_t` on the LP64 targets). -/
abbrev UIntType := CertiLean.EmitC.OfNatClight.Kind

open Lean Meta Simp in
/-- The `simp` step from `(some a).bind f` to `f a` with the proof `Option.bind_some a f`.
`Option.bind_some` is a `rfl` theorem, which `simp` applies by reducing the `bind` in place, with no
step in the proof: the reduction leaves junctions `Option.bind ≟ Option.map` in the proof at which
a kernel check of the theorem computes the words. With `Option.bind_some` out of the simp
set, this step names it at the variables `a` and `f` instead. `UIntType.computes_add`,
`computes_sub`, `computes_mul`, `computes_div`, `computes_mod`, `computes_complement`,
`computes_neg`, `computes_decEq`, `computes_decLt` and `computes_decLe` use it, and so do
`header_signed_compare` (`Simulation.Rows.SignedCompare`), `header_signed_division` and the
evaluation steps of `Simulation.Rows.SignedArithmetic`, and `header_signed_shift`
(`Simulation.Rows.SignedShift`). -/
simproc_decl bindSome (Option.bind (some _) _) := fun e => do
  let_expr Option.bind α β x f ← e | return .continue
  let_expr Option.some _ a ← (← whnfR x) | return .continue
  let .const _ levels := e.getAppFn | return .continue
  return .visit { expr := f.beta #[a],
                  proof? := some (mkAppN (mkConst ``Option.bind_some levels) #[α, β, a, f]) }

namespace UIntType

/-- The Lean type. -/
abbrev Carrier : UIntType → Type
  | .uint8 => UInt8
  | .uint16 => UInt16
  | .uint32 => UInt32
  | .uint64 => UInt64
  | .usize => USize

/-- The C types of the width (`UIntHeaderClight.Width`). -/
abbrev width : UIntType → UIntHeaderClight.Width
  | .uint8 => .uint8
  | .uint16 => .uint16
  | .uint32 => .uint32
  | .uint64 => .uint64
  | .usize => .usize

/-- The value of the concrete model of a Lean word: a `uint8_t` or `uint16_t` is the zero-extended
`int`, a `uint32_t` the `int`, a `uint64_t` the `long` and a `size_t` the `long` of its
`UInt64`. -/
abbrev value : (t : UIntType) → t.Carrier → Concrete.Value
  | .uint8, a => .int (UInt8.toUInt32 a)
  | .uint16, a => .int (UInt16.toUInt32 a)
  | .uint32, a => .int a
  | .uint64, a => .long a
  | .usize, a => .long (USize.toUInt64 a)

/-- The assumption of the wrapping `size_t` operations: `System.Platform.numBits = 64` for
`USize`, none for the other types. -/
abbrev Platform : UIntType → Prop
  | .usize => System.Platform.numBits = 64
  | _ => True

/-- The assumption of a conversion of `s` to `t`: `System.Platform.numBits = 64` for
`UInt64.toUSize`, none for the other conversions. -/
abbrev ConversionPlatform : UIntType → UIntType → Prop
  | .uint64, .usize => System.Platform.numBits = 64
  | _, _ => True

/-- `UInt8.add`, …, `USize.add`. -/
abbrev add : (t : UIntType) → t.Carrier → t.Carrier → t.Carrier
  | .uint8 => UInt8.add | .uint16 => UInt16.add | .uint32 => UInt32.add
  | .uint64 => UInt64.add | .usize => USize.add

/-- `UInt8.sub`, …, `USize.sub`. -/
abbrev sub : (t : UIntType) → t.Carrier → t.Carrier → t.Carrier
  | .uint8 => UInt8.sub | .uint16 => UInt16.sub | .uint32 => UInt32.sub
  | .uint64 => UInt64.sub | .usize => USize.sub

/-- `UInt8.mul`, …, `USize.mul`. -/
abbrev mul : (t : UIntType) → t.Carrier → t.Carrier → t.Carrier
  | .uint8 => UInt8.mul | .uint16 => UInt16.mul | .uint32 => UInt32.mul
  | .uint64 => UInt64.mul | .usize => USize.mul

/-- `UInt8.div`, …, `USize.div`. -/
abbrev div : (t : UIntType) → t.Carrier → t.Carrier → t.Carrier
  | .uint8 => UInt8.div | .uint16 => UInt16.div | .uint32 => UInt32.div
  | .uint64 => UInt64.div | .usize => USize.div

/-- `UInt8.mod`, …, `USize.mod`. -/
abbrev mod : (t : UIntType) → t.Carrier → t.Carrier → t.Carrier
  | .uint8 => UInt8.mod | .uint16 => UInt16.mod | .uint32 => UInt32.mod
  | .uint64 => UInt64.mod | .usize => USize.mod

/-- `UInt8.land`, …, `USize.land`. -/
abbrev land : (t : UIntType) → t.Carrier → t.Carrier → t.Carrier
  | .uint8 => UInt8.land | .uint16 => UInt16.land | .uint32 => UInt32.land
  | .uint64 => UInt64.land | .usize => USize.land

/-- `UInt8.lor`, …, `USize.lor`. -/
abbrev lor : (t : UIntType) → t.Carrier → t.Carrier → t.Carrier
  | .uint8 => UInt8.lor | .uint16 => UInt16.lor | .uint32 => UInt32.lor
  | .uint64 => UInt64.lor | .usize => USize.lor

/-- `UInt8.xor`, …, `USize.xor`. -/
abbrev xor : (t : UIntType) → t.Carrier → t.Carrier → t.Carrier
  | .uint8 => UInt8.xor | .uint16 => UInt16.xor | .uint32 => UInt32.xor
  | .uint64 => UInt64.xor | .usize => USize.xor

/-- `UInt8.shiftLeft`, …, `USize.shiftLeft`. -/
abbrev shiftLeft : (t : UIntType) → t.Carrier → t.Carrier → t.Carrier
  | .uint8 => UInt8.shiftLeft | .uint16 => UInt16.shiftLeft | .uint32 => UInt32.shiftLeft
  | .uint64 => UInt64.shiftLeft | .usize => USize.shiftLeft

/-- `UInt8.shiftRight`, …, `USize.shiftRight`. -/
abbrev shiftRight : (t : UIntType) → t.Carrier → t.Carrier → t.Carrier
  | .uint8 => UInt8.shiftRight | .uint16 => UInt16.shiftRight | .uint32 => UInt32.shiftRight
  | .uint64 => UInt64.shiftRight | .usize => USize.shiftRight

/-- `UInt8.complement`, …, `USize.complement`. -/
abbrev complement : (t : UIntType) → t.Carrier → t.Carrier
  | .uint8 => UInt8.complement | .uint16 => UInt16.complement | .uint32 => UInt32.complement
  | .uint64 => UInt64.complement | .usize => USize.complement

/-- `UInt8.neg`, …, `USize.neg`. -/
abbrev neg : (t : UIntType) → t.Carrier → t.Carrier
  | .uint8 => UInt8.neg | .uint16 => UInt16.neg | .uint32 => UInt32.neg
  | .uint64 => UInt64.neg | .usize => USize.neg

/-- `UInt8.decEq`, …, `USize.decEq`. -/
abbrev decEq : (t : UIntType) → DecidableEq t.Carrier
  | .uint8 => UInt8.decEq | .uint16 => UInt16.decEq | .uint32 => UInt32.decEq
  | .uint64 => UInt64.decEq | .usize => USize.decEq

/-- The order `<` of the Lean type. -/
abbrev lt : (t : UIntType) → t.Carrier → t.Carrier → Prop
  | .uint8 => fun a b => a < b | .uint16 => fun a b => a < b | .uint32 => fun a b => a < b
  | .uint64 => fun a b => a < b | .usize => fun a b => a < b

/-- The order `≤` of the Lean type. -/
abbrev le : (t : UIntType) → t.Carrier → t.Carrier → Prop
  | .uint8 => fun a b => a ≤ b | .uint16 => fun a b => a ≤ b | .uint32 => fun a b => a ≤ b
  | .uint64 => fun a b => a ≤ b | .usize => fun a b => a ≤ b

/-- `UInt8.decLt`, …, `USize.decLt`. -/
abbrev decLt : (t : UIntType) → (a b : t.Carrier) → Decidable (t.lt a b)
  | .uint8 => UInt8.decLt | .uint16 => UInt16.decLt | .uint32 => UInt32.decLt
  | .uint64 => UInt64.decLt | .usize => USize.decLt

/-- `UInt8.decLe`, …, `USize.decLe`. -/
abbrev decLe : (t : UIntType) → (a b : t.Carrier) → Decidable (t.le a b)
  | .uint8 => UInt8.decLe | .uint16 => UInt16.decLe | .uint32 => UInt32.decLe
  | .uint64 => UInt64.decLe | .usize => USize.decLe

/-- The conversion `t.convert s a` of a word `a` of `s` to `t`: `UInt8.toUInt16`, …,
`USize.toUInt64`, and the identity from a type to itself. -/
abbrev convert : (s t : UIntType) → s.Carrier → t.Carrier
  | .uint8, .uint8 => id | .uint8, .uint16 => UInt8.toUInt16 | .uint8, .uint32 => UInt8.toUInt32
  | .uint8, .uint64 => UInt8.toUInt64 | .uint8, .usize => UInt8.toUSize
  | .uint16, .uint8 => UInt16.toUInt8 | .uint16, .uint16 => id
  | .uint16, .uint32 => UInt16.toUInt32 | .uint16, .uint64 => UInt16.toUInt64
  | .uint16, .usize => UInt16.toUSize
  | .uint32, .uint8 => UInt32.toUInt8 | .uint32, .uint16 => UInt32.toUInt16
  | .uint32, .uint32 => id | .uint32, .uint64 => UInt32.toUInt64
  | .uint32, .usize => UInt32.toUSize
  | .uint64, .uint8 => UInt64.toUInt8 | .uint64, .uint16 => UInt64.toUInt16
  | .uint64, .uint32 => UInt64.toUInt32 | .uint64, .uint64 => id
  | .uint64, .usize => UInt64.toUSize
  | .usize, .uint8 => USize.toUInt8 | .usize, .uint16 => USize.toUInt16
  | .usize, .uint32 => USize.toUInt32 | .usize, .uint64 => USize.toUInt64 | .usize, .usize => id

attribute [header_simp] Carrier width value add sub mul div mod land lor xor shiftLeft shiftRight
  complement neg decEq lt le decLt decLe convert

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {first second : Clight.Ident}

/-- `n % 2 ^ w = n` from `n < 2 ^ k` and `k ≤ w`, without evaluating `2 ^ w`. -/
theorem mod_two_pow_of_lt {n k w : Nat} (h : n < 2 ^ k) (hk : k ≤ w) : n % 2 ^ w = n :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hk))

/-- The `toNat` of the numbers of bits `8#32`, `16#32`, `32#32` and `64#64` (`BitVec.toNat_ofNat`)
and of a `uint8_t` or `uint16_t` shift amount widened to 32 bits (`BitVec.toNat_setWidth`), by
`mod_two_pow_of_lt`, without evaluating `2 ^ 32` or `2 ^ 64`. `toNat_toBitVec_bits` states the
first four through `toNat`. -/
theorem shift_mod_two_pow :
    8 % 2 ^ 32 = 8 ∧ 16 % 2 ^ 32 = 16 ∧ 32 % 2 ^ 32 = 32 ∧ 64 % 2 ^ 64 = 64 ∧
      (∀ b : UInt8, b.toNat % 2 ^ 32 = b.toNat) ∧ ∀ b : UInt16, b.toNat % 2 ^ 32 = b.toNat :=
  ⟨mod_two_pow_of_lt (k := 4) (by decide) (by decide),
    mod_two_pow_of_lt (k := 5) (by decide) (by decide),
    mod_two_pow_of_lt (k := 6) (by decide) (by decide),
    mod_two_pow_of_lt (k := 7) (by decide) (by decide),
    fun b => mod_two_pow_of_lt b.toNat_lt (by decide),
    fun b => mod_two_pow_of_lt b.toNat_lt (by decide)⟩

/-- The constant `1U` of `lean_uint64_mul` widened to `unsigned long`, through `toNat`.
`computes_mul` rewrites with it in place of `UInt32.toUInt64_ofNat`, which is out of its simp set:
`simp` would close that lemma's premise `1 < 4294967296` by `decide`. -/
theorem uint32_toUInt64_one : (1 : UInt32).toUInt64 = 1 :=
  UInt64.toNat_inj.mp (by rw [UInt32.toNat_toUInt64, UInt32.toNat_one, UInt64.toNat_one])

/-- The value of the `size_t` word `0`, through `toNat`. `computes_div` and `computes_mod` rewrite
with it at `b = 0`, with `USize.toUInt64_ofNat` out of the simp set (that lemma's proof names
`UInt32.size_le_usizeSize`). -/
theorem usize_toUInt64_zero : (0 : USize).toUInt64 = 0 :=
  UInt64.toNat_inj.mp (by rw [USize.toNat_toUInt64, USize.toNat_zero, UInt64.toNat_zero])

attribute [-simp] Option.bind_some in
/-- `lean_uintN_add` on `a` and `b` returns `t.add a b`. -/
theorem computes_add (t : UIntType) (platform : t.Platform) (distinct : first ≠ second)
    (a b : t.Carrier) :
    Computes program runtime (UIntHeaderClight.add t.width first second) [t.value a, t.value b]
      (t.value (t.add a b)) := by
  cases t <;> header_computes [distinct, Ne.symm distinct, platform, bindSome]

attribute [-simp] Option.bind_some in
/-- `lean_uintN_sub` on `a` and `b` returns `t.sub a b`. -/
theorem computes_sub (t : UIntType) (platform : t.Platform) (distinct : first ≠ second)
    (a b : t.Carrier) :
    Computes program runtime (UIntHeaderClight.sub t.width first second) [t.value a, t.value b]
      (t.value (t.sub a b)) := by
  cases t <;> header_computes [distinct, Ne.symm distinct, platform, bindSome]

/-- The read of the first of the two parameters `first` and `second` of a type `τ` that
`scalarTypeBEq` accepts. -/
theorem parameterValue?_first {V : Type} (τ : Clight.CType) (hτ : scalarTypeBEq τ τ = true)
    (x y : V) : parameterValue? [(first, τ), (second, τ)] [x, y] first τ = some x := by
  simp [parameterValue?, hτ]

/-- The read of the second of the two distinct parameters `first` and `second` of a type `τ` that
`scalarTypeBEq` accepts. -/
theorem parameterValue?_second {V : Type} (distinct : first ≠ second) (τ : Clight.CType)
    (hτ : scalarTypeBEq τ τ = true) (x y : V) :
    parameterValue? [(first, τ), (second, τ)] [x, y] second τ = some y := by
  simp [parameterValue?, hτ, Ne.symm distinct]

/-- The product `x*y` in the concrete model of an `unsigned int` `x` and a `uint8_t`, `uint16_t`
or `unsigned int` `y`: both at `unsigned int`, the word `FixedWord.mul x y`. -/
theorem binary_mul_uint32Type (τ : Clight.CType)
    (hτ : τ = ScalarClight.uint8Type ∨ τ = ScalarClight.uint16Type ∨ τ = ScalarClight.uint32Type)
    (x y : UInt32) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .mul (Value.int x) ScalarClight.uint32Type (Value.int y) τ
      memory = (some (Value.int (FixedWord.mul x y)) : Option (clightModel program runtime).Value) := by
  rcases hτ with rfl | rfl | rfl <;> simp [header_simp]

/-- The cast in the concrete model of an `unsigned int` or an `int` to the unsigned integer type of
the size `size`, `_Bool` excluded: the word `Word32.cast size .unsigned`. -/
theorem cast_word32_unsigned (τ : Clight.CType)
    (hτ : τ = ScalarClight.uint32Type ∨ τ = UIntHeaderClight.intType) (size : Clight.IntSize)
    (hsize : size ≠ .ibool) (x : UInt32) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).cast (Value.int x) τ (.int size .unsigned Clight.noAttr) memory =
      (some (Value.int (Word32.cast size .unsigned x)) :
        Option (clightModel program runtime).Value) := by
  rcases hτ with rfl | rfl <;> cases size <;> first | exact absurd rfl hsize | rfl

/-- The product `1U*x` of 32-bit words is `x`. -/
theorem word32_one_mul (x : Word32.Word) : FixedWord.mul 1 x = x := by
  simp only [FixedWord.mul, FixedWord.toBits, FixedWord.ofBits, Word32.ofBits, FixedWidth.mul,
      UInt32.toBitVec_one, BitVec.one_mul]

/-- The run of the body `return 1U*a1*a2;` of `lean_uint8_mul` (`UIntHeaderClight.mul`) on `a` and
`b`, one step at a time: the parameter reads (`parameterValue?_first`, `parameterValue?_second`),
the two products (`binary_mul_uint32Type`), `Option.bind_some`, `word32_one_mul`, the return cast
(`cast_word32_unsigned`) and the word equation. `computes_mul` uses it in place of a `simp` run
of the whole body by `header_exec`. -/
theorem mul_exec_uint8 (distinct : first ≠ second) (a b : UInt8) :
    ∀ memory temps, execStmt? (clightModel program runtime)
      (parameterValue? (UIntHeaderClight.mul (UIntType.width .uint8) first second).parameters
        [UIntType.value .uint8 a, UIntType.value .uint8 b])
      (UIntHeaderClight.mul (UIntType.width .uint8) first second).returnType memory
      (UIntHeaderClight.mul (UIntType.width .uint8) first second).body temps =
        some (.returned (UIntType.value .uint8 (UIntType.mul .uint8 a b))) := by
  intro memory temps
  simp only [UIntHeaderClight.mul, UIntHeaderClight.binaryFunction, UIntType.width, UIntType.value,
    UIntType.mul, UIntHeaderClight.Width.uint8, execStmt?, evalExpr?, Clight.Expr.typeOf]
  rw [parameterValue?_first (V := (clightModel program runtime).Value) _ rfl
      (Value.int a.toUInt32) (Value.int b.toUInt32),
    parameterValue?_second (V := (clightModel program runtime).Value) distinct _ rfl
      (Value.int a.toUInt32) (Value.int b.toUInt32),
    show (clightModel program runtime).intValue 1 = Value.int 1 from rfl]
  simp only [binary_mul_uint32Type _ (.inl rfl)]
  rw [Option.bind_some (α := (clightModel program runtime).Value)
      (Value.int (FixedWord.mul (FixedWord.mul 1 a.toUInt32) b.toUInt32)), word32_one_mul,
    show ScalarClight.uint8Type = .int .i8 .unsigned Clight.noAttr from rfl,
    cast_word32_unsigned _ (.inl rfl) .i8 nofun _ memory]
  simp only [FixedWord.mul, FixedWord.toBits, FixedWord.ofBits, Word32.ofBits, FixedWidth.mul,
      UInt8.toBitVec_toUInt32, UInt32.ofBitVec_mul,
    UInt32.ofBitVec_uInt8ToBitVec, UInt32.cast_i8_unsigned, UInt32.toUInt32_toUInt8, UInt8.mul_toUInt32]
  rfl

/-- The run of the body `return 1U*a1*a2;` of `lean_uint16_mul` (`UIntHeaderClight.mul`) on `a` and
`b`, one step at a time, as `mul_exec_uint8`. -/
theorem mul_exec_uint16 (distinct : first ≠ second) (a b : UInt16) :
    ∀ memory temps, execStmt? (clightModel program runtime)
      (parameterValue? (UIntHeaderClight.mul (UIntType.width .uint16) first second).parameters
        [UIntType.value .uint16 a, UIntType.value .uint16 b])
      (UIntHeaderClight.mul (UIntType.width .uint16) first second).returnType memory
      (UIntHeaderClight.mul (UIntType.width .uint16) first second).body temps =
        some (.returned (UIntType.value .uint16 (UIntType.mul .uint16 a b))) := by
  intro memory temps
  simp only [UIntHeaderClight.mul, UIntHeaderClight.binaryFunction, UIntType.width, UIntType.value,
    UIntType.mul, UIntHeaderClight.Width.uint16, execStmt?, evalExpr?, Clight.Expr.typeOf]
  rw [parameterValue?_first (V := (clightModel program runtime).Value) _ rfl
      (Value.int a.toUInt32) (Value.int b.toUInt32),
    parameterValue?_second (V := (clightModel program runtime).Value) distinct _ rfl
      (Value.int a.toUInt32) (Value.int b.toUInt32),
    show (clightModel program runtime).intValue 1 = Value.int 1 from rfl]
  simp only [binary_mul_uint32Type _ (.inr (.inl rfl))]
  rw [Option.bind_some (α := (clightModel program runtime).Value)
      (Value.int (FixedWord.mul (FixedWord.mul 1 a.toUInt32) b.toUInt32)), word32_one_mul,
    show ScalarClight.uint16Type = .int .i16 .unsigned Clight.noAttr from rfl,
    cast_word32_unsigned _ (.inl rfl) .i16 nofun _ memory]
  simp only [FixedWord.mul, FixedWord.toBits, FixedWord.ofBits, Word32.ofBits, FixedWidth.mul,
      UInt16.toBitVec_toUInt32, UInt32.ofBitVec_mul,
    UInt32.ofBitVec_uInt16ToBitVec, UInt32.cast_i16_unsigned, UInt32.toUInt32_toUInt16,
    UInt16.mul_toUInt32]
  rfl

/-- The run of the body `return 1U*a1*a2;` of `lean_uint32_mul` (`UIntHeaderClight.mul`) on `a` and
`b`, one step at a time, as `mul_exec_uint8` (the return cast is the identity). -/
theorem mul_exec_uint32 (distinct : first ≠ second) (a b : UInt32) :
    ∀ memory temps, execStmt? (clightModel program runtime)
      (parameterValue? (UIntHeaderClight.mul (UIntType.width .uint32) first second).parameters
        [UIntType.value .uint32 a, UIntType.value .uint32 b])
      (UIntHeaderClight.mul (UIntType.width .uint32) first second).returnType memory
      (UIntHeaderClight.mul (UIntType.width .uint32) first second).body temps =
        some (.returned (UIntType.value .uint32 (UIntType.mul .uint32 a b))) := by
  intro memory temps
  simp only [UIntHeaderClight.mul, UIntHeaderClight.binaryFunction, UIntType.width, UIntType.value,
    UIntType.mul, UIntHeaderClight.Width.uint32, execStmt?, evalExpr?, Clight.Expr.typeOf]
  rw [parameterValue?_first (V := (clightModel program runtime).Value) _ rfl (Value.int a) (Value.int b),
    parameterValue?_second (V := (clightModel program runtime).Value) distinct _ rfl
      (Value.int a) (Value.int b),
    show (clightModel program runtime).intValue 1 = Value.int 1 from rfl]
  simp only [binary_mul_uint32Type _ (.inr (.inr rfl))]
  rw [Option.bind_some (α := (clightModel program runtime).Value) (Value.int (FixedWord.mul (FixedWord.mul 1 a) b)),
    word32_one_mul]
  rfl

attribute [-simp] Option.bind_some UInt32.toUInt64_ofNat in
/-- `lean_uintN_mul` on `a` and `b` returns `t.mul a b`, for the fixed widths. -/
theorem computes_mul (t : UIntType) (fixed : t ≠ .usize) (distinct : first ≠ second)
    (a b : t.Carrier) :
    Computes program runtime (UIntHeaderClight.mul t.width first second) [t.value a, t.value b]
      (t.value (t.mul a b)) := by
  cases t
  case uint64 => header_computes [distinct, Ne.symm distinct, bindSome, uint32_toUInt64_one]
  case usize => exact absurd rfl fixed
  all_goals
    refine computes_of_execStmt? (by simp [header_simp, distinct]) (byValueType_of_all rfl) rfl ?_ ?_
  all_goals first
    | exact mul_exec_uint8 distinct a b
    | exact mul_exec_uint16 distinct a b
    | exact mul_exec_uint32 distinct a b
    | (simp only [ParametersCasted, header_simp]
       and_intros <;> first
         | trivial
         | exact UIntWidth.uint8.castedValue _
         | exact UIntWidth.uint16.castedValue _
         | exact UIntWidth.uint32.castedValue _)

/-- The LP64 multiplication body takes and returns full words. This law can
be applied to target data before interpreting the values at Lean's `USize`. -/
theorem computes_sizeMul_words (distinct : first ≠ second) (a b : UInt64) :
    Computes program runtime (UIntHeaderClight.sizeMul first second)
      [Value.long a, Value.long b] (Value.long (a * b)) := by
  header_computes [distinct, Ne.symm distinct]

/-- `lean_usize_mul` on `a` and `b` returns `USize.mul a b`, when `System.Platform.numBits = 64`:
the body `return a1*a2;` of `size_t` (`UIntHeaderClight.sizeMul`). -/
theorem computes_sizeMul (numBits : System.Platform.numBits = 64) (distinct : first ≠ second)
    (a b : USize) :
    Computes program runtime (UIntHeaderClight.sizeMul first second)
      [UIntType.value .usize a, UIntType.value .usize b] (UIntType.value .usize (USize.mul a b)) := by
  change Computes _ _ _ _ (Value.long (USize.mul a b).toUInt64)
  rw [USize.toUInt64_mul numBits]
  exact computes_sizeMul_words distinct a.toUInt64 b.toUInt64

attribute [-simp] Option.bind_some USize.toUInt64_ofNat in
/-- `lean_uintN_div` on `a` and `b` returns `t.div a b`, which is `0` when `b = 0`. -/
theorem computes_div (t : UIntType) (distinct : first ≠ second) (temporary : Clight.Ident)
    (a b : t.Carrier) :
    Computes program runtime (UIntHeaderClight.div t.width first second temporary)
      [t.value a, t.value b] (t.value (t.div a b)) := by
  cases t <;> by_cases h : b = 0 <;>
    header_computes [distinct, Ne.symm distinct, h, bindSome, usize_toUInt64_zero]

attribute [-simp] Option.bind_some USize.toUInt64_ofNat in
/-- `lean_uintN_mod` on `a` and `b` returns `t.mod a b`, which is `a` when `b = 0`. -/
theorem computes_mod (t : UIntType) (distinct : first ≠ second) (temporary : Clight.Ident)
    (a b : t.Carrier) :
    Computes program runtime (UIntHeaderClight.mod t.width first second temporary)
      [t.value a, t.value b] (t.value (t.mod a b)) := by
  cases t <;> by_cases h : b = 0 <;>
    header_computes [distinct, Ne.symm distinct, h, bindSome, usize_toUInt64_zero]

/-- `lean_uintN_land` on `a` and `b` returns `t.land a b`. -/
theorem computes_land (t : UIntType) (distinct : first ≠ second) (a b : t.Carrier) :
    Computes program runtime (UIntHeaderClight.land t.width first second) [t.value a, t.value b]
      (t.value (t.land a b)) := by
  cases t <;> header_computes [distinct, Ne.symm distinct]

/-- `lean_uintN_lor` on `a` and `b` returns `t.lor a b`. -/
theorem computes_lor (t : UIntType) (distinct : first ≠ second) (a b : t.Carrier) :
    Computes program runtime (UIntHeaderClight.lor t.width first second) [t.value a, t.value b]
      (t.value (t.lor a b)) := by
  cases t <;> header_computes [distinct, Ne.symm distinct]

/-- `lean_uintN_xor` on `a` and `b` returns `t.xor a b`. -/
theorem computes_xor (t : UIntType) (distinct : first ≠ second) (a b : t.Carrier) :
    Computes program runtime (UIntHeaderClight.xor t.width first second) [t.value a, t.value b]
      (t.value (t.xor a b)) := by
  cases t <;> header_computes [distinct, Ne.symm distinct]

/-- The `toNat` of the numbers of bits `8`, `16` and `32` as `unsigned int` words and `64` as an
`unsigned long` word, by `shift_mod_two_pow`, without evaluating `2 ^ 32` or `2 ^ 64`. -/
theorem toNat_toBitVec_bits :
    (8 : UInt32).toBitVec.toNat = 8 ∧ (16 : UInt32).toBitVec.toNat = 16 ∧
      (32 : UInt32).toBitVec.toNat = 32 ∧ (64 : UInt64).toBitVec.toNat = 64 :=
  ⟨(BitVec.toNat_ofNat 8 32).trans shift_mod_two_pow.1,
    (BitVec.toNat_ofNat 16 32).trans shift_mod_two_pow.2.1,
    (BitVec.toNat_ofNat 32 32).trans shift_mod_two_pow.2.2.1,
    (BitVec.toNat_ofNat 64 64).trans shift_mod_two_pow.2.2.2.1⟩

/-- The divisors `32` and `64` of the shift amounts of `lean_uint32_shift_left`, …,
`lean_uint64_shift_right` are not `0`, through `toNat` (`toNat_toBitVec_bits`), where `simp`
would decide the equations of the words. -/
theorem toBitVec_bits_eq_zero :
    ((32 : UInt32).toBitVec = BitVec.ofInt 32 0) = False ∧
      ((64 : UInt64).toBitVec = BitVec.ofInt 64 0) = False :=
  ⟨eq_false fun h => Nat.succ_ne_zero 31 (toNat_toBitVec_bits.2.2.1.symm.trans
      ((congrArg BitVec.toNat h).trans ((BitVec.toNat_ofNat 0 32).trans (Nat.zero_mod _)))),
    eq_false fun h => Nat.succ_ne_zero 63 (toNat_toBitVec_bits.2.2.2.symm.trans
      ((congrArg BitVec.toNat h).trans ((BitVec.toNat_ofNat 0 64).trans (Nat.zero_mod _))))⟩

/-- A shift amount `y % 32` of `unsigned int` is below `32` (`UInt32.toNat_mod_32_lt`), through
`toNat`. -/
theorem toBitVec_mod_32_lt (y : UInt32) : ((y % 32).toBitVec.toNat < 32) = True :=
  eq_true ((BitVec.toNat_umod).trans (congrArg (y.toBitVec.toNat % ·) toNat_toBitVec_bits.2.2.1) ▸
    (UInt32.toNat_mod_32_lt y : y.toBitVec.toNat % 32 < 32))

/-- A shift amount `y % 64` of `unsigned long` is below `64` (`UInt64.toNat_mod_64_lt`), through
`toNat`. -/
theorem toBitVec_mod_64_lt (y : UInt64) : ((y % 64).toBitVec.toNat < 64) = True :=
  eq_true ((BitVec.toNat_umod).trans (congrArg (y.toBitVec.toNat % ·) toNat_toBitVec_bits.2.2.2) ▸
    (UInt64.toNat_mod_64_lt y : y.toBitVec.toNat % 64 < 64))

/-- The shift amount `b % 32` of an `unsigned int` in the concrete model: the word `b % 32`. -/
theorem binary_mod_uint32Type (b : UInt32) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .mod (Value.int b) ScalarClight.uint32Type (Value.int 32)
      UIntHeaderClight.intType memory =
      (some (Value.int (b % 32)) : Option (clightModel program runtime).Value) := by
  simp only [header_simp, reduceCtorEq, ite_false, Word32.cast_i32, toBitVec_bits_eq_zero.1,
    Option.map_some]
  rfl

/-- The shift `a << (b % 32)` of an `unsigned int` in the concrete model: the word `a <<< b`. -/
theorem binary_shiftLeft_uint32Type (a b : UInt32) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .shiftLeft (Value.int a) ScalarClight.uint32Type
      (Value.int (b % 32)) ScalarClight.uint32Type memory =
      (some (Value.int (a <<< b)) : Option (clightModel program runtime).Value) := by
  simp only [header_simp, toBitVec_mod_32_lt, ite_true, Option.map_some]
  rfl

/-- The shift `a >> (b % 32)` of an `unsigned int` in the concrete model: the word `a >>> b`. -/
theorem binary_shiftRight_uint32Type (a b : UInt32) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .shiftRight (Value.int a) ScalarClight.uint32Type
      (Value.int (b % 32)) ScalarClight.uint32Type memory =
      (some (Value.int (a >>> b)) : Option (clightModel program runtime).Value) := by
  simp only [header_simp, toBitVec_mod_32_lt, ite_true, Option.map_some]
  rfl

/-- The shift amount `b % 64` of an `unsigned long` in the concrete model, the `int` constant `64`
widened to `long`: the word `b % 64`. -/
theorem binary_mod_uint64Type (b : UInt64) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .mod (Value.long b) ScalarClight.uint64Type (Value.int 64)
      UIntHeaderClight.intType memory =
      (some (Value.long (b % 64)) : Option (clightModel program runtime).Value) := by
  simp only [header_simp, ite_false, toBitVec_bits_eq_zero.2, Option.map_some]
  rfl

/-- The shift `a << (b % 64)` of an `unsigned long` in the concrete model: the word `a <<< b`. -/
theorem binary_shiftLeft_uint64Type (a b : UInt64) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .shiftLeft (Value.long a) ScalarClight.uint64Type
      (Value.long (b % 64)) ScalarClight.uint64Type memory =
      (some (Value.long (a <<< b)) : Option (clightModel program runtime).Value) := by
  simp only [header_simp, toBitVec_mod_64_lt, ite_true, Option.map_some]
  rfl

/-- The shift `a >> (b % 64)` of an `unsigned long` in the concrete model: the word `a >>> b`. -/
theorem binary_shiftRight_uint64Type (a b : UInt64) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .shiftRight (Value.long a) ScalarClight.uint64Type
      (Value.long (b % 64)) ScalarClight.uint64Type memory =
      (some (Value.long (a >>> b)) : Option (clightModel program runtime).Value) := by
  simp only [header_simp, toBitVec_mod_64_lt, ite_true, Option.map_some]
  rfl

/-- The shift amounts `b % 8` of a `uint8_t` and `b % 16` of a `uint16_t` promoted to `int` in the
concrete model: the words `b.toUInt32 % 8` and `b.toUInt32 % 16` (`UInt8.signedRem?_bits`,
`UInt16.signedRem?_bits`). -/
theorem binary_mod_promoted :
    (∀ (b : UInt8) (memory : (clightModel program runtime).Memory),
      (clightModel program runtime).binary .mod (Value.int b.toUInt32) ScalarClight.uint8Type
        (Value.int 8) UIntHeaderClight.intType memory =
        (some (Value.int (b.toUInt32 % 8)) : Option (clightModel program runtime).Value)) ∧
      ∀ (b : UInt16) (memory : (clightModel program runtime).Memory),
        (clightModel program runtime).binary .mod (Value.int b.toUInt32) ScalarClight.uint16Type
          (Value.int 16) UIntHeaderClight.intType memory =
          (some (Value.int (b.toUInt32 % 16)) : Option (clightModel program runtime).Value) := by
  refine ⟨fun b memory => ?_, fun b memory => ?_⟩ <;>
    simp only [header_simp, reduceCtorEq, ite_false, Word32.cast_i32, UInt32.toBitVec_ofNat,
      UInt8.toBitVec_toUInt32, UInt16.toBitVec_toUInt32, Option.map_some, Word32.ofBits,
      UInt32.ofBitVec_toBitVec]

/-- The shift `a << (b % 8)` of a `uint8_t` promoted to `int` in the concrete model, the amount
through `toNat`: the word `a.toUInt32 <<< UInt32.ofNat (b.toNat % 8)` of
`UInt8.shiftLeft_toUInt32`. -/
theorem binary_shiftLeft_uint8Type (a b : UInt8) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .shiftLeft (Value.int a.toUInt32) ScalarClight.uint8Type
      (Value.int (b.toUInt32 % 8)) UIntHeaderClight.intType memory =
      (some (Value.int (a.toUInt32 <<< UInt32.ofNat (b.toNat % 8))) :
        Option (clightModel program runtime).Value) := by
  have amount : (b.toUInt32 % 8).toBitVec.toNat = b.toNat % 8 :=
    BitVec.toNat_umod.trans (congrArg (b.toNat % ·) toNat_toBitVec_bits.1)
  simp only [header_simp, amount, ite_true, Option.map_some, Word32.ofBits,
    UInt32.ofBitVec_shiftLeft _ _ (UInt8.toNat_mod_lt b), UInt32.ofBitVec_toBitVec]

/-- The shift `a >> (b % 8)` of a `uint8_t` promoted to `int` in the concrete model, CompCert's
arithmetic shift of `int`: the word of `UInt8.signedShiftRight_toUInt32`. -/
theorem binary_shiftRight_uint8Type (a b : UInt8) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .shiftRight (Value.int a.toUInt32) ScalarClight.uint8Type
      (Value.int (b.toUInt32 % 8)) UIntHeaderClight.intType memory =
      (some (Value.int (UInt32.ofBitVec (FixedWidth.signedShiftRight
        (BitVec.setWidth 32 a.toBitVec) (b.toNat % 8)))) :
        Option (clightModel program runtime).Value) := by
  have amount : (b.toUInt32 % 8).toBitVec.toNat = b.toNat % 8 :=
    BitVec.toNat_umod.trans (congrArg (b.toNat % ·) toNat_toBitVec_bits.1)
  simp only [header_simp, amount, ite_true, Option.map_some, Word32.ofBits, UInt8.toBitVec_toUInt32]

/-- The shift `a << (b % 16)` of a `uint16_t` promoted to `int` in the concrete model, as
`binary_shiftLeft_uint8Type`. -/
theorem binary_shiftLeft_uint16Type (a b : UInt16) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .shiftLeft (Value.int a.toUInt32) ScalarClight.uint16Type
      (Value.int (b.toUInt32 % 16)) UIntHeaderClight.intType memory =
      (some (Value.int (a.toUInt32 <<< UInt32.ofNat (b.toNat % 16))) :
        Option (clightModel program runtime).Value) := by
  have amount : (b.toUInt32 % 16).toBitVec.toNat = b.toNat % 16 :=
    BitVec.toNat_umod.trans (congrArg (b.toNat % ·) toNat_toBitVec_bits.2.1)
  simp only [header_simp, amount, ite_true, Option.map_some, Word32.ofBits,
    UInt32.ofBitVec_shiftLeft _ _ (UInt16.toNat_mod_lt b), UInt32.ofBitVec_toBitVec]

/-- The shift `a >> (b % 16)` of a `uint16_t` promoted to `int` in the concrete model, as
`binary_shiftRight_uint8Type`. -/
theorem binary_shiftRight_uint16Type (a b : UInt16) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .shiftRight (Value.int a.toUInt32) ScalarClight.uint16Type
      (Value.int (b.toUInt32 % 16)) UIntHeaderClight.intType memory =
      (some (Value.int (UInt32.ofBitVec (FixedWidth.signedShiftRight
        (BitVec.setWidth 32 a.toBitVec) (b.toNat % 16)))) :
        Option (clightModel program runtime).Value) := by
  have amount : (b.toUInt32 % 16).toBitVec.toNat = b.toNat % 16 :=
    BitVec.toNat_umod.trans (congrArg (b.toNat % ·) toNat_toBitVec_bits.2.1)
  simp only [header_simp, amount, ite_true, Option.map_some, Word32.ofBits, UInt16.toBitVec_toUInt32]

/-- The run of the body `return a1 op (a2 % 8);` of `lean_uint8_shift_left` and
`lean_uint8_shift_right` (`UIntHeaderClight.shift`) on `a` and `b`, one step at a time: the
parameter reads (`parameterValue?_first`, `parameterValue?_second`), the amount
(`binary_mod_promoted`), the shift `hv` to the `int` word `v`, `Option.bind_some`, the return cast
(`cast_word32_unsigned`) and `hw`, the word `v % 256` of the result `w`. `computes_shiftLeft` and
`computes_shiftRight` use it in place of a `simp` run of the whole body by `header_exec`. -/
theorem shift_exec_uint8 (distinct : first ≠ second) (operation : Clight.BinaryOperation)
    (a b w : UInt8) (v : UInt32)
    (hv : ∀ memory, (clightModel program runtime).binary operation (Value.int a.toUInt32)
      ScalarClight.uint8Type (Value.int (b.toUInt32 % 8)) UIntHeaderClight.intType memory =
        (some (Value.int v) : Option (clightModel program runtime).Value))
    (hw : v % 256 = w.toUInt32) :
    ∀ memory temps, execStmt? (clightModel program runtime)
      (parameterValue? (UIntHeaderClight.shift (UIntType.width .uint8) operation first second).parameters
        [UIntType.value .uint8 a, UIntType.value .uint8 b])
      (UIntHeaderClight.shift (UIntType.width .uint8) operation first second).returnType memory
      (UIntHeaderClight.shift (UIntType.width .uint8) operation first second).body temps =
        some (.returned (UIntType.value .uint8 w)) := by
  intro memory temps
  simp only [UIntHeaderClight.shift, UIntHeaderClight.binaryFunction, UIntType.width, UIntType.value,
    UIntHeaderClight.Width.uint8, execStmt?, evalExpr?, Clight.Expr.typeOf]
  rw [parameterValue?_first (V := (clightModel program runtime).Value) _ rfl
      (Value.int a.toUInt32) (Value.int b.toUInt32),
    parameterValue?_second (V := (clightModel program runtime).Value) distinct _ rfl
      (Value.int a.toUInt32) (Value.int b.toUInt32),
    show (clightModel program runtime).intValue 8 = Value.int 8 from rfl]
  simp only [binary_mod_promoted.1, hv]
  rw [Option.bind_some (α := (clightModel program runtime).Value) (Value.int v),
    show ScalarClight.uint8Type = .int .i8 .unsigned Clight.noAttr from rfl,
    cast_word32_unsigned _ (.inr rfl) .i8 nofun v memory]
  simp only [UInt32.cast_i8_unsigned, UInt32.toUInt32_toUInt8, hw]
  rfl

/-- The run of the body `return a1 op (a2 % 16);` of `lean_uint16_shift_left` and
`lean_uint16_shift_right` (`UIntHeaderClight.shift`) on `a` and `b`, one step at a time, as
`shift_exec_uint8`. -/
theorem shift_exec_uint16 (distinct : first ≠ second) (operation : Clight.BinaryOperation)
    (a b w : UInt16) (v : UInt32)
    (hv : ∀ memory, (clightModel program runtime).binary operation (Value.int a.toUInt32)
      ScalarClight.uint16Type (Value.int (b.toUInt32 % 16)) UIntHeaderClight.intType memory =
        (some (Value.int v) : Option (clightModel program runtime).Value))
    (hw : v % 65536 = w.toUInt32) :
    ∀ memory temps, execStmt? (clightModel program runtime)
      (parameterValue? (UIntHeaderClight.shift (UIntType.width .uint16) operation first second).parameters
        [UIntType.value .uint16 a, UIntType.value .uint16 b])
      (UIntHeaderClight.shift (UIntType.width .uint16) operation first second).returnType memory
      (UIntHeaderClight.shift (UIntType.width .uint16) operation first second).body temps =
        some (.returned (UIntType.value .uint16 w)) := by
  intro memory temps
  simp only [UIntHeaderClight.shift, UIntHeaderClight.binaryFunction, UIntType.width, UIntType.value,
    UIntHeaderClight.Width.uint16, execStmt?, evalExpr?, Clight.Expr.typeOf]
  rw [parameterValue?_first (V := (clightModel program runtime).Value) _ rfl
      (Value.int a.toUInt32) (Value.int b.toUInt32),
    parameterValue?_second (V := (clightModel program runtime).Value) distinct _ rfl
      (Value.int a.toUInt32) (Value.int b.toUInt32),
    show (clightModel program runtime).intValue 16 = Value.int 16 from rfl]
  simp only [binary_mod_promoted.2, hv]
  rw [Option.bind_some (α := (clightModel program runtime).Value) (Value.int v),
    show ScalarClight.uint16Type = .int .i16 .unsigned Clight.noAttr from rfl,
    cast_word32_unsigned _ (.inr rfl) .i16 nofun v memory]
  simp only [UInt32.cast_i16_unsigned, UInt32.toUInt32_toUInt16, hw]
  rfl

/-- The run of the body `return a1 op (a2 % 32);` of `lean_uint32_shift_left` and
`lean_uint32_shift_right` (`UIntHeaderClight.shift`) on `a` and `b`, one step at a time, as
`shift_exec_uint8` (the amount by `binary_mod_uint32Type`, the return cast is the identity). -/
theorem shift_exec_uint32 (distinct : first ≠ second) (operation : Clight.BinaryOperation)
    (a b v : UInt32)
    (hv : ∀ memory, (clightModel program runtime).binary operation (Value.int a)
      ScalarClight.uint32Type (Value.int (b % 32)) ScalarClight.uint32Type memory =
        (some (Value.int v) : Option (clightModel program runtime).Value)) :
    ∀ memory temps, execStmt? (clightModel program runtime)
      (parameterValue? (UIntHeaderClight.shift (UIntType.width .uint32) operation first second).parameters
        [UIntType.value .uint32 a, UIntType.value .uint32 b])
      (UIntHeaderClight.shift (UIntType.width .uint32) operation first second).returnType memory
      (UIntHeaderClight.shift (UIntType.width .uint32) operation first second).body temps =
        some (.returned (UIntType.value .uint32 v)) := by
  intro memory temps
  simp only [UIntHeaderClight.shift, UIntHeaderClight.binaryFunction, UIntType.width, UIntType.value,
    UIntHeaderClight.Width.uint32, execStmt?, evalExpr?, Clight.Expr.typeOf]
  rw [parameterValue?_first (V := (clightModel program runtime).Value) _ rfl (Value.int a) (Value.int b),
    parameterValue?_second (V := (clightModel program runtime).Value) distinct _ rfl
      (Value.int a) (Value.int b),
    show (clightModel program runtime).intValue 32 = Value.int 32 from rfl]
  simp only [binary_mod_uint32Type, hv]
  rw [Option.bind_some (α := (clightModel program runtime).Value) (Value.int v)]
  rfl

/-- The run of the body `return a1 op (a2 % 64);` of `lean_uint64_shift_left` and
`lean_uint64_shift_right` (`UIntHeaderClight.shift`) on `a` and `b`, one step at a time, as
`shift_exec_uint8` (the amount by `binary_mod_uint64Type`, the return cast is the identity). -/
theorem shift_exec_uint64 (distinct : first ≠ second) (operation : Clight.BinaryOperation)
    (a b v : UInt64)
    (hv : ∀ memory, (clightModel program runtime).binary operation (Value.long a)
      ScalarClight.uint64Type (Value.long (b % 64)) ScalarClight.uint64Type memory =
        (some (Value.long v) : Option (clightModel program runtime).Value)) :
    ∀ memory temps, execStmt? (clightModel program runtime)
      (parameterValue? (UIntHeaderClight.shift (UIntType.width .uint64) operation first second).parameters
        [UIntType.value .uint64 a, UIntType.value .uint64 b])
      (UIntHeaderClight.shift (UIntType.width .uint64) operation first second).returnType memory
      (UIntHeaderClight.shift (UIntType.width .uint64) operation first second).body temps =
        some (.returned (UIntType.value .uint64 v)) := by
  intro memory temps
  simp only [UIntHeaderClight.shift, UIntHeaderClight.binaryFunction, UIntType.width, UIntType.value,
    UIntHeaderClight.Width.uint64, execStmt?, evalExpr?, Clight.Expr.typeOf]
  rw [parameterValue?_first (V := (clightModel program runtime).Value) _ rfl (Value.long a) (Value.long b),
    parameterValue?_second (V := (clightModel program runtime).Value) distinct _ rfl
      (Value.long a) (Value.long b),
    show (clightModel program runtime).intValue 64 = Value.int 64 from rfl]
  simp only [binary_mod_uint64Type, hv]
  rw [Option.bind_some (α := (clightModel program runtime).Value) (Value.long v)]
  rfl

/-- `lean_uintN_shift_left` on `a` and `b` returns `t.shiftLeft a b`, the shift of `a` by `b`
modulo the width, for the fixed widths. -/
theorem computes_shiftLeft (t : UIntType) (fixed : t ≠ .usize) (distinct : first ≠ second)
    (a b : t.Carrier) :
    Computes program runtime (UIntHeaderClight.shiftLeft t.width first second)
      [t.value a, t.value b] (t.value (t.shiftLeft a b)) := by
  cases t
  case usize => exact absurd rfl fixed
  all_goals
    refine computes_of_execStmt? (by simp [header_simp, distinct]) (byValueType_of_all rfl) rfl ?_ ?_
  all_goals first
    | exact shift_exec_uint8 distinct .shiftLeft a b _ _ (binary_shiftLeft_uint8Type a b)
        (UInt8.shiftLeft_toUInt32 a b)
    | exact shift_exec_uint16 distinct .shiftLeft a b _ _ (binary_shiftLeft_uint16Type a b)
        (UInt16.shiftLeft_toUInt32 a b)
    | exact shift_exec_uint32 distinct .shiftLeft a b _ (binary_shiftLeft_uint32Type a b)
    | exact shift_exec_uint64 distinct .shiftLeft a b _ (binary_shiftLeft_uint64Type a b)
    | (simp only [ParametersCasted, header_simp]
       and_intros <;> first
         | trivial
         | exact UIntWidth.uint8.castedValue _
         | exact UIntWidth.uint16.castedValue _
         | exact UIntWidth.uint32.castedValue _
         | exact UIntWidth.uint64.castedValue _)

/-- `lean_uintN_shift_right` on `a` and `b` returns `t.shiftRight a b`, the logical shift of `a`
by `b` modulo the width, for the fixed widths. -/
theorem computes_shiftRight (t : UIntType) (fixed : t ≠ .usize) (distinct : first ≠ second)
    (a b : t.Carrier) :
    Computes program runtime (UIntHeaderClight.shiftRight t.width first second)
      [t.value a, t.value b] (t.value (t.shiftRight a b)) := by
  cases t
  case usize => exact absurd rfl fixed
  all_goals
    refine computes_of_execStmt? (by simp [header_simp, distinct]) (byValueType_of_all rfl) rfl ?_ ?_
  all_goals first
    | exact shift_exec_uint8 distinct .shiftRight a b _ _ (binary_shiftRight_uint8Type a b)
        (UInt8.signedShiftRight_toUInt32 a b)
    | exact shift_exec_uint16 distinct .shiftRight a b _ _ (binary_shiftRight_uint16Type a b)
        (UInt16.signedShiftRight_toUInt32 a b)
    | exact shift_exec_uint32 distinct .shiftRight a b _ (binary_shiftRight_uint32Type a b)
    | exact shift_exec_uint64 distinct .shiftRight a b _ (binary_shiftRight_uint64Type a b)
    | (simp only [ParametersCasted, header_simp]
       and_intros <;> first
         | trivial
         | exact UIntWidth.uint8.castedValue _
         | exact UIntWidth.uint16.castedValue _
         | exact UIntWidth.uint32.castedValue _
         | exact UIntWidth.uint64.castedValue _)

attribute [-simp] Option.bind_some in
/-- `lean_uintN_complement` on `a` returns `t.complement a`. -/
theorem computes_complement (t : UIntType) (platform : t.Platform) (a : t.Carrier) :
    Computes program runtime (UIntHeaderClight.complement t.width first) [t.value a]
      (t.value (t.complement a)) := by
  cases t <;> header_computes [platform, bindSome]

attribute [-simp] Option.bind_some in
/-- `lean_uintN_neg` on `a` returns `t.neg a`. -/
theorem computes_neg (t : UIntType) (platform : t.Platform) (a : t.Carrier) :
    Computes program runtime (UIntHeaderClight.neg t.width first) [t.value a]
      (t.value (t.neg a)) := by
  cases t <;> header_computes [platform, bindSome]

/-- `false` as a `uint8_t`, widened to `unsigned int`, is `0`, through `toNat`. `computes_decEq`,
`computes_decLt` and `computes_decLe` rewrite with it: without it `header_exec` closes their `false`
cases, `0 = false.toUInt8.toUInt32`, by `rfl`. `header_signed_compare`
(`Simulation.Rows.SignedCompare`) rewrites with it in its
`simp_all`. -/
theorem false_toUInt8_toUInt32 : false.toUInt8.toUInt32 = 0 :=
  UInt32.toNat_inj.mp (by simp [Bool.toUInt8])

attribute [-simp] Option.bind_some in
/-- `lean_uintN_dec_eq` on `a` and `b` returns the Boolean of `t.decEq a b` as a `uint8_t`. -/
theorem computes_decEq (t : UIntType) (distinct : first ≠ second) (a b : t.Carrier) :
    Computes program runtime (UIntHeaderClight.decEq t.width first second) [t.value a, t.value b]
      (.int (@decide (a = b) (t.decEq a b)).toUInt8.toUInt32) := by
  cases t <;> by_cases h : a = b <;>
    header_computes [distinct, Ne.symm distinct, h, bindSome, false_toUInt8_toUInt32]

attribute [-simp] Option.bind_some in
/-- `lean_uintN_dec_lt` on `a` and `b` returns the Boolean of `t.decLt a b` as a `uint8_t`. -/
theorem computes_decLt (t : UIntType) (distinct : first ≠ second) (a b : t.Carrier) :
    Computes program runtime (UIntHeaderClight.decLt t.width first second) [t.value a, t.value b]
      (.int (@decide (t.lt a b) (t.decLt a b)).toUInt8.toUInt32) := by
  cases t <;> by_cases h : UIntType.lt _ a b <;>
    header_computes [distinct, Ne.symm distinct, h, bindSome, false_toUInt8_toUInt32]

attribute [-simp] Option.bind_some in
/-- `lean_uintN_dec_le` on `a` and `b` returns the Boolean of `t.decLe a b` as a `uint8_t`. -/
theorem computes_decLe (t : UIntType) (distinct : first ≠ second) (a b : t.Carrier) :
    Computes program runtime (UIntHeaderClight.decLe t.width first second) [t.value a, t.value b]
      (.int (@decide (t.le a b) (t.decLe a b)).toUInt8.toUInt32) := by
  cases t <;> by_cases h : UIntType.le _ a b <;>
    header_computes [distinct, Ne.symm distinct, h, bindSome, false_toUInt8_toUInt32]

/- At the narrowing conversions of `uint64_t` and `size_t`, `simp` would state the narrowed word by
`UInt64.toUInt32_toUInt8`, `UInt64.toUInt32_toUInt16`, `USize.toUInt32_toUInt8`, `USize.toUInt32_toUInt16` and
`USize.toUInt32_toUInt64` (`n.toUInt8.toUInt32 = n.toUInt32 % 256`, ...), whose proofs hold Nat literals of at least
`2 ^ 32`. Without them it closes these cases with the `rfl` lemmas `USize.toUInt8_toUInt64` and
`USize.toUInt16_toUInt64`. -/
attribute [-simp] UInt64.toUInt32_toUInt8 UInt64.toUInt32_toUInt16 USize.toUInt32_toUInt8 USize.toUInt32_toUInt16
  USize.toUInt32_toUInt64 in
/-- The conversion `return ((target)a);` of `s.width` to `t.width` on `a` returns
`s.convert t a`. -/
theorem computes_conversion (s t : UIntType) (platform : ConversionPlatform s t) (a : s.Carrier) :
    Computes program runtime (UIntHeaderClight.conversion s.width t.width first) [s.value a]
      (t.value (s.convert t a)) := by
  cases s <;> cases t <;> header_computes [platform]

end UIntType

end CertiLean.Tactic.Header
