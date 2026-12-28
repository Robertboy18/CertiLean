/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Rows.SignedShift

/-!
# The shifts of `size_t` and `ptrdiff_t` in `lean.h`

`lean.h` reduces the shift amount of `USize` and `ISize` modulo `sizeof(T) * 8`
(`Runtime.Header.Inline.SizeShift`): `lean_usize_shift_left` and `lean_usize_shift_right` return
`a << (b % (sizeof(size_t) * 8))` and `a >> (b % (sizeof(size_t) * 8))`
(`UIntHeaderClight.sizeShiftLeft`, `sizeShiftRight`), and `lean_isize_shift_right` and
`lean_isize_shift_left` keep `sizeof(ptrdiff_t) * 8` in the temporary `size` and take the amount
`(((ptrdiff_t)a2 % size) + size) % size` (`SignedHeaderClight.sizeShiftRight`,
`sizeShiftLeft`). The header checker evaluates `sizeof(T)` to the size of `T` in the concrete
model (`evalExpr?`, `Concrete.sizeOf`): `8` at `long` and `unsigned long` (`sizeOf_long`), so
`sizeof(T) * 8` is `64` on the LP64 targets.

* `UIntType.computes_sizeShiftLeft`, `UIntType.computes_sizeShiftRight`: the bodies of `size_t`
  on the `size_t` words of `a b : USize` return the word of `USize.shiftLeft a b` (of
  `USize.shiftRight a b`), when `System.Platform.numBits = 64`. The Lean shifts reduce the
  amount modulo `System.Platform.numBits` (`USize.toUInt64_shiftLeft_of_numBits`,
  `USize.toUInt64_shiftRight_of_numBits`), the body modulo `64`; the whole-body run
  `sizeShift_exec` proves the body. The header rows
  `USize.computes_shiftLeft` and `computes_shiftRight` of `Tactic.Header.USize` are their
  instances, from the table of `Tactic.Header.Generate`.
* `ISize.computes_sizeShiftRight`, `ISize.computes_sizeShiftLeft`: the bodies of `ptrdiff_t` on
  the `uint64_t` words of `a b : Int64` return the word of `Int64.shiftRight a b` (of
  `Int64.shiftLeft a b`), for distinct parameters and temporaries (`header_size_shift` for the
  side conditions; the whole-body runs `sizeShiftRight_exec` and `sizeShiftLeft_exec` prove the
  bodies). On 64-bit targets `ISize.toInt64` commutes with the
  shifts (`ISize.toInt64_shiftRight`, `ISize.toInt64_shiftLeft`), so the header rows
  `ISize.computes_shiftRight` and `ISize.computes_shiftLeft` are these theorems at `a.toInt64`
  and `b.toInt64` (`ISize.computes_word_of_toInt64`), under the premise
  `System.Platform.numBits = 64`.

The 4 bodies are entries of the lowering table `UIntHeaderClight.definitions` and the 4 rows are
rows of `Source.Header.rowTable`: the `USize` rows from `Tactic.Header.Generate.operations`, the
`ISize` rows from `Tactic.Header.Generate.signedShiftRows`.

The proofs of the 4 bodies are split into lemmas. The lemmas are of four kinds, and not all of
them are steps of a body:
* word identities, which do not mention the model: `UIntType.sizeBits_toBitVec`,
  `ISize.shiftRight_word`, and `ISize.signedRem?_sizeBits`, `ISize.amount_toNat`,
  `ISize.toUInt64_shiftLeft` and `ISize.toUInt64_shiftRight` of `Simulation.Rows.SignedShift`;
* operations of the concrete model: one in each of `SizeShift.sizeOf_long` (`sizeof`),
  `UIntType.binary_mul_sizeBits`, `UIntType.binary_mod_sizeBits`, and `ISize.binary_shiftLeft_long`
  and `ISize.binary_shiftRight_long` of `SignedShift` (shared with the `Int64` rows), and five in
  `ISize.amount_steps` (three casts of `Checked.cast_steps`, an addition and a remainder);
* runs of statements of a body: one assignment (`ISize.lhs_exec`), two assignments
  (`ISize.amount_exec`), the reads of the temporaries they leave (`ISize.shiftRight_temps`) and the
  return statement of `lean_isize_shift_right` (`ISize.shiftRight_return_step` at any words,
  `ISize.shiftRight_return_exec` at those of the body);
* whole-body runs, which chain the lemmas above: `UIntType.sizeShift_exec`,
  `ISize.sizeShiftRight_exec` and `ISize.sizeShiftLeft_exec`.
-/

@[expose] public section

/- `simp` closes `a ≤ a` with `Std.le_refl`, whose `Std.Refl` instance Lean finds through the type's
`Std.LinearOrderPackage` (`Std.instReflLeOfIsPreorder`, at `Int` and the fixed-width integers), and so names
`Std.LawfulOrderOrd`, `Std.LawfulOrderBEq` and four more Std order classes. This module's `simp` calls close it
with the type's own `le_refl` (`Int.le_refl`, `UInt32.le_refl`, ..., also `@[simp]`) instead. -/
attribute [-simp] Std.le_refl

namespace CertiLean.Tactic.Header.SizeShift

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- `sizeof(long)` and `sizeof(unsigned long)` are the `size_t` `8` in the concrete model. -/
theorem sizeOf_long (environment : CompositeEnvironment) (signedness : Clight.Signedness)
    (attr : Clight.Attr) :
    integer64Value (Concrete.sizeOf environment (.long signedness attr)) = .long 8 :=
  rfl

end CertiLean.Tactic.Header.SizeShift

namespace CertiLean.Tactic.Header.USize

/-- On 64-bit targets the `UInt64` of `USize.shiftLeft a b` is the shift of the `UInt64`s,
modulo `64`. -/
theorem toUInt64_shiftLeft_of_numBits (numBits : System.Platform.numBits = 64) (a b : USize) :
    (USize.shiftLeft a b).toUInt64 = UInt64.shiftLeft a.toUInt64 b.toUInt64 := by
  have reduce (x : UInt64) : (x % 64).mod 64 = x.mod 64 :=
    UInt64.toNat_inj.1 (by
      show ((x % 64) % 64).toNat = (x % 64).toNat
      rw [UInt64.toNat_mod, UInt64.toNat_mod, Nat.mod_mod])
  have amount : (b % USize.ofNat System.Platform.numBits).toUInt64 = b.toUInt64 % 64 := by
    rw [_root_.USize.toUInt64_mod, _root_.USize.toUInt64_ofNat' Nat.lt_two_pow_self, numBits]; rfl
  have size : UInt64.ofNat USize.size = 0 := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_ofNat', _root_.USize.size_eq_two_pow, numBits, Nat.mod_self, UInt64.toNat_zero])
  apply UInt64.toBitVec_inj.1
  have h := USize.toUInt64_shiftLeft a b
  simp only [HShiftLeft.hShiftLeft, ShiftLeft.shiftLeft] at h
  rw [h, size, UInt64.mod_zero, amount]
  show a.toUInt64.toBitVec <<< ((b.toUInt64 % 64).mod 64).toBitVec =
    a.toUInt64.toBitVec <<< (b.toUInt64.mod 64).toBitVec
  rw [reduce]

/-- On 64-bit targets the `UInt64` of `USize.shiftRight a b` is the logical shift of the
`UInt64`s, modulo `64`. -/
theorem toUInt64_shiftRight_of_numBits (numBits : System.Platform.numBits = 64) (a b : USize) :
    (USize.shiftRight a b).toUInt64 = UInt64.shiftRight a.toUInt64 b.toUInt64 := by
  have reduce (x : UInt64) : (x % 64).mod 64 = x.mod 64 :=
    UInt64.toNat_inj.1 (by simp [UInt64.mod])
  have h := USize.toUInt64_shiftRight a b
  simp only [HShiftRight.hShiftRight, ShiftRight.shiftRight] at h
  rw [h, numBits]
  simp [UInt64.shiftRight, reduce]

end CertiLean.Tactic.Header.USize

namespace CertiLean.Tactic.Header.ISize

/-- On 64-bit targets `ISize.toInt64` commutes with the arithmetic shift (the core library states
the shifts of `ISize` on `ISize.toBitVec64`). -/
theorem toInt64_shiftRight (numBits : System.Platform.numBits = 64) (a b : _root_.ISize) :
    (ISize.shiftRight a b).toInt64 = Int64.shiftRight a.toInt64 b.toInt64 := by
  show (a >>> b).toInt64 = a.toInt64 >>> b.toInt64
  apply Int64.toBitVec_inj.1
  rw [ISize.toBitVec64_toInt64 _ numBits, ISize.toBitVec64_shiftRight _ _ numBits,
    Int64.toBitVec_shiftRight, ISize.toBitVec64_toInt64 _ numBits,
    ISize.toBitVec64_toInt64 _ numBits]
  simp

/-- On 64-bit targets `ISize.toInt64` commutes with the shift. The last step is
`BitVec.signExtend_eq` only: a plain `simp` also rewrites `x <<< y` to `x <<< y.toNat`
(`BitVec.shiftLeft_eq'`), a conversion between the two `HShiftLeft` instances. -/
theorem toInt64_shiftLeft (numBits : System.Platform.numBits = 64) (a b : _root_.ISize) :
    (ISize.shiftLeft a b).toInt64 = Int64.shiftLeft a.toInt64 b.toInt64 := by
  show (a <<< b).toInt64 = a.toInt64 <<< b.toInt64
  apply Int64.toBitVec_inj.1
  rw [ISize.toBitVec64_toInt64 _ numBits, ISize.toBitVec64_shiftLeft _ _ numBits,
    Int64.toBitVec_shiftLeft, ISize.toBitVec64_toInt64 _ numBits,
    ISize.toBitVec64_toInt64 _ numBits]
  simp only [BitVec.signExtend_eq]

end CertiLean.Tactic.Header.ISize

/-- Reduce `Computes program runtime (SignedHeaderClight.sizeShiftRight ..) [a, b] v` or
`Computes program runtime (SignedHeaderClight.sizeShiftLeft ..) [a, b] v` on the `uint64_t` words
of `a b : Int64` to the run of the body (`computes_of_execStmt?`), with the distinctness of the
parameters and of the temporaries (both ways) in the context: it proves the side conditions on the
parameters and leaves the goal `∀ memory temps, execStmt? .. = some (.returned v)`, which
`ISize.sizeShiftRight_exec` and `ISize.sizeShiftLeft_exec` prove one step at a time. -/
macro "header_size_shift" : tactic =>
  `(tactic| (
    refine CertiLean.Runtime.Header.Inline.computes_of_execStmt?
      (by simp [header_simp, CertiLean.EmitC.SignedHeaderClight.sizeShiftRight,
        CertiLean.EmitC.SignedHeaderClight.sizeShiftLeft,
        CertiLean.EmitC.UIntHeaderClight.binaryFunction, *])
      (CertiLean.Runtime.Header.Inline.byValueType_of_all rfl) rfl ?_ ?_
    · simp only [CertiLean.Runtime.Header.Inline.ParametersCasted, header_simp,
        CertiLean.EmitC.SignedHeaderClight.sizeShiftRight,
        CertiLean.EmitC.SignedHeaderClight.sizeShiftLeft,
        CertiLean.EmitC.UIntHeaderClight.binaryFunction]
      and_intros <;> first
        | trivial
        | exact CertiLean.Runtime.Header.Inline.UIntWidth.uint64.castedValue _))

namespace CertiLean.Tactic.Header.UIntType

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {first second : Clight.Ident}

/-- `sizeof(size_t) * 8` in the words: the `unsigned long` `8` times the `int` `8` widened to `long`
is `64`, through `toNat` (`toNat_toBitVec_bits`, `mod_two_pow_of_lt`), without evaluating `2 ^ 32`
or `2 ^ 64`: `rewrite`, not `rw`, whose closing
`rfl` would decide `8 * 8 % 2 ^ 64 = 64`. -/
theorem sizeBits_toBitVec :
    (8 : UInt64).toBitVec * (Word32.toLong .signed 8).toBitVec = (64 : UInt64).toBitVec := by
  have msb : (8 : UInt32).toBitVec.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.2 (by
    rw [toNat_toBitVec_bits.1]
    exact Nat.lt_of_lt_of_le (by decide : 2 * 8 < 2 ^ 5)
      (Nat.pow_le_pow_right (by decide) (by decide)))
  apply BitVec.eq_of_toNat_eq
  show ((8 : UInt64).toBitVec * (8 : UInt32).toBitVec.signExtend 64).toNat =
    (64 : UInt64).toBitVec.toNat
  rewrite [BitVec.toNat_mul, BitVec.signExtend_eq_setWidth_of_msb_false msb, BitVec.toNat_setWidth,
    toNat_toBitVec_bits.1, toNat_toBitVec_bits.2.2.2,
    show (8 : UInt64).toBitVec.toNat = 8 from (BitVec.toNat_ofNat 8 64).trans
      (mod_two_pow_of_lt (n := 8) (k := 4) (w := 64) (by decide) (by decide)),
    mod_two_pow_of_lt (n := 8) (k := 4) (w := 64) (by decide) (by decide)]
  exact shift_mod_two_pow.2.2.2.1

/-- The number of bits `sizeof(size_t) * 8` of `UIntHeaderClight.sizeBits` in the concrete model:
the `size_t` `8` (`SizeShift.sizeOf_long`) times the `int` `8`, the `unsigned long` `64`
(`sizeBits_toBitVec`). -/
theorem binary_mul_sizeBits (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .mul (Value.long 8) ScalarClight.uint64Type (Value.int 8)
      UIntHeaderClight.intType memory =
      (some (Value.long 64) : Option (clightModel program runtime).Value) := by
  simp only [header_simp, sizeBits_toBitVec]

/-- The shift amount `b % (sizeof(size_t) * 8)` of a `size_t` in the concrete model, the number of
bits the `unsigned long` `64` (`binary_mul_sizeBits`): the word `b % 64`. -/
theorem binary_mod_sizeBits (b : UInt64) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).binary .mod (Value.long b) ScalarClight.uint64Type
      (Value.long 64) ScalarClight.uint64Type memory =
      (some (Value.long (b % 64)) : Option (clightModel program runtime).Value) := by
  simp only [header_simp, ite_false, toBitVec_bits_eq_zero.2, Option.map_some]
  rfl
/-- Evaluate the actual LP64 shift expression on arbitrary target words.
The target's `sizeof(size_t)` determines the modulus, including on other hosts. -/
private theorem sizeShift_words_exec (distinct : first ≠ second) (operation : Clight.BinaryOperation)
    (a b v : UInt64)
    (hv : ∀ memory, (clightModel program runtime).binary operation (Value.long a)
      ScalarClight.uint64Type (Value.long (b % 64)) ScalarClight.uint64Type memory =
        (some (Value.long v) : Option (clightModel program runtime).Value)) :
    ∀ memory temps, execStmt? (clightModel program runtime)
      (parameterValue? (UIntHeaderClight.sizeShift operation first second).parameters
        [Value.long a, Value.long b])
      (UIntHeaderClight.sizeShift operation first second).returnType memory
      (UIntHeaderClight.sizeShift operation first second).body temps =
        some (.returned (Value.long v)) := by
  intro memory temps
  simp only [UIntHeaderClight.sizeShift, UIntHeaderClight.binaryFunction, UIntHeaderClight.sizeBits,
    UIntHeaderClight.Width.usize, UIntHeaderClight.Width.uint64, execStmt?,
    evalExpr?, Clight.Expr.typeOf]
  rw [parameterValue?_first (V := (clightModel program runtime).Value) _ rfl
      (Value.long a) (Value.long b),
    parameterValue?_second (V := (clightModel program runtime).Value) distinct _ rfl
      (Value.long a) (Value.long b),
    show (clightModel program runtime).sizeValue
        ((clightModel program runtime).sizeOf ScalarClight.uint64Type) = Value.long 8 from
      SizeShift.sizeOf_long program.composites .unsigned Clight.noAttr,
    show (clightModel program runtime).intValue 8 = Value.int 8 from rfl]
  simp only [binary_mul_sizeBits, binary_mod_sizeBits, hv]
  rw [Option.bind_some (α := (clightModel program runtime).Value) (Value.long v)]
  rfl

/-- The run of the body `return a1 OP (a2 % (sizeof(size_t) * 8));` of `lean_usize_shift_left` and
`lean_usize_shift_right` (`UIntHeaderClight.sizeShift`) on the `size_t` words of `a` and `b`, one
step at a time, as `shift_exec_uint64`: `sizeof(size_t)` by `SizeShift.sizeOf_long`, the amount by
`binary_mul_sizeBits` and `binary_mod_sizeBits`, the shift by `hv` (the return cast is the
identity). It replaces the whole-body `simp` of `header_computes`. -/
theorem sizeShift_exec (distinct : first ≠ second) (operation : Clight.BinaryOperation)
    (a b : USize) (v : UInt64)
    (hv : ∀ memory, (clightModel program runtime).binary operation (Value.long a.toUInt64)
      ScalarClight.uint64Type (Value.long (b.toUInt64 % 64)) ScalarClight.uint64Type memory =
        (some (Value.long v) : Option (clightModel program runtime).Value)) :
    ∀ memory temps, execStmt? (clightModel program runtime)
      (parameterValue? (UIntHeaderClight.sizeShift operation first second).parameters
        [UIntType.value .usize a, UIntType.value .usize b])
      (UIntHeaderClight.sizeShift operation first second).returnType memory
      (UIntHeaderClight.sizeShift operation first second).body temps =
        some (.returned (Value.long v)) :=
  sizeShift_words_exec distinct operation a.toUInt64 b.toUInt64 v hv

/-- The target machine shifts every pair of 64-bit words using the low six
bits of the second one. The supplied binary-operation law chooses the direction. -/
theorem computes_sizeShift_words (distinct : first ≠ second) (operation : Clight.BinaryOperation)
    (a b v : UInt64)
    (hv : ∀ memory, (clightModel program runtime).binary operation (Value.long a)
      ScalarClight.uint64Type (Value.long (b % 64)) ScalarClight.uint64Type memory =
        (some (Value.long v) : Option (clightModel program runtime).Value)) :
    Computes program runtime (UIntHeaderClight.sizeShift operation first second)
      [Value.long a, Value.long b] (Value.long v) := by
  refine computes_of_execStmt? (by simp [header_simp, distinct, UIntHeaderClight.sizeShift])
    (byValueType_of_all rfl) rfl ?_ (sizeShift_words_exec distinct operation a b v hv)
  simp only [ParametersCasted, header_simp, UIntHeaderClight.sizeShift]
  and_intros <;> first | trivial | exact UIntWidth.uint64.castedValue _

/-- `lean_usize_shift_left` on `a` and `b` returns `USize.shiftLeft a b`, when
`System.Platform.numBits = 64`: the body `return a << (b % (sizeof(size_t) * 8));` of `size_t`
(`UIntHeaderClight.sizeShiftLeft`), one step at a time (`sizeShift_exec`). -/
theorem computes_sizeShiftLeft (numBits : System.Platform.numBits = 64)
    (distinct : first ≠ second) (a b : USize) :
    Computes program runtime (UIntHeaderClight.sizeShiftLeft first second)
      [UIntType.value .usize a, UIntType.value .usize b]
      (UIntType.value .usize (USize.shiftLeft a b)) := by
  rw [show UIntType.value .usize (USize.shiftLeft a b) =
      Value.long (a.toUInt64 <<< b.toUInt64) from
    congrArg Value.long (USize.toUInt64_shiftLeft_of_numBits numBits a b)]
  exact computes_sizeShift_words distinct .shiftLeft a.toUInt64 b.toUInt64 _
    (binary_shiftLeft_uint64Type a.toUInt64 b.toUInt64)

/-- `lean_usize_shift_right` on `a` and `b` returns `USize.shiftRight a b`, when
`System.Platform.numBits = 64`: the body `return a >> (b % (sizeof(size_t) * 8));` of `size_t`
(`UIntHeaderClight.sizeShiftRight`), one step at a time (`sizeShift_exec`). -/
theorem computes_sizeShiftRight (numBits : System.Platform.numBits = 64)
    (distinct : first ≠ second) (a b : USize) :
    Computes program runtime (UIntHeaderClight.sizeShiftRight first second)
      [UIntType.value .usize a, UIntType.value .usize b]
      (UIntType.value .usize (USize.shiftRight a b)) := by
  rw [show UIntType.value .usize (USize.shiftRight a b) =
      Value.long (a.toUInt64 >>> b.toUInt64) from
    congrArg Value.long (USize.toUInt64_shiftRight_of_numBits numBits a b)]
  exact computes_sizeShift_words distinct .shiftRight a.toUInt64 b.toUInt64 _
    (binary_shiftRight_uint64Type a.toUInt64 b.toUInt64)

end CertiLean.Tactic.Header.UIntType

namespace CertiLean.Tactic.Header.ISize

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {first second lhs size rhs : Clight.Ident}

/-- The steps of the shift amount `(((ptrdiff_t)a2 % size) + size) % size` and of the casts of
`lean_isize_shift_right` and `lean_isize_shift_left` in the concrete model: the casts between
`unsigned long` and `long`, and of `unsigned long` to itself, keep the word (`Checked.cast_steps`);
`x + y` at `long` is `FixedWord.add x y`; `x % 64` at `long` is `x.srem 64` (`signedRem?_sizeBits`). -/
theorem amount_steps (x y : UInt64) (memory : (clightModel program runtime).Memory) :
    (clightModel program runtime).cast (Value.long x) ScalarClight.uint64Type
        (.long .signed Clight.noAttr) memory = some (Value.long x) ∧
    (clightModel program runtime).cast (Value.long x) (.long .signed Clight.noAttr)
        ScalarClight.uint64Type memory = some (Value.long x) ∧
    (clightModel program runtime).cast (Value.long x) ScalarClight.uint64Type
        ScalarClight.uint64Type memory = some (Value.long x) ∧
    (clightModel program runtime).binary .add (Value.long x) (.long .signed Clight.noAttr)
        (Value.long y) (.long .signed Clight.noAttr) memory =
      some (Value.long (FixedWord.add x y)) ∧
    (clightModel program runtime).binary .mod (Value.long x) (.long .signed Clight.noAttr)
        (Value.long 64) (.long .signed Clight.noAttr) memory =
      some (Value.long (Word64.ofBits (x.toBitVec.srem (64 : UInt64).toBitVec))) := by
  refine ⟨(Checked.cast_steps x memory).2.2, (Checked.cast_steps x memory).1,
    (Checked.cast_steps x memory).2.1, by simp only [header_simp], ?_⟩
  simp only [header_simp, signedRem?_sizeBits, Option.map_some]

/-- The steps `ptrdiff_t size = sizeof(ptrdiff_t) * 8; ptrdiff_t rhs = (((ptrdiff_t)a2 % size) +
size) % size;` of `lean_isize_shift_right` and `lean_isize_shift_left`, before any statement
`rest`, when the variable `second` reads the `size_t` word `b`: `size` is the `long` `64`
(`SizeShift.sizeOf_long`, `UIntType.binary_mul_sizeBits`) and `rhs` the amount
`((b % 64) + 64) % 64` (`amount_steps`), whose number is `amount_toNat`. -/
theorem amount_exec (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (b : UInt64) (hb : var second UIntHeaderClight.Width.usize.type = some (Value.long b))
    (returnType : Clight.CType) (memory : (clightModel program runtime).Memory)
    (rest : Clight.Statement)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime)) :
    execStmt? (clightModel program runtime) var returnType memory
      (.sequence (.setTemp size (SignedHeaderClight.lift
          (UIntHeaderClight.sizeBits ScalarClight.signedLongType) ScalarClight.signedLongType))
        (.sequence (.setTemp rhs (SignedHeaderClight.sizeShiftAmount second size)) rest)) temps =
      execStmt? (clightModel program runtime) var returnType memory rest
        ((temps.set size (Value.long 64)).set rhs (Value.long (Word64.ofBits
          ((FixedWord.add (Word64.ofBits (b.toBitVec.srem (64 : UInt64).toBitVec)) 64).toBitVec.srem
            (64 : UInt64).toBitVec)))) := by
  simp only [UIntHeaderClight.Width.usize, UIntHeaderClight.Width.uint64] at hb
  simp only [SignedHeaderClight.sizeShiftAmount, UIntHeaderClight.sizeBits, SignedHeaderClight.lift,
    SignedHeaderClight.promoted, ScalarClight.signedLongType,
    UIntHeaderClight.Width.usize, UIntHeaderClight.Width.uint64, execStmt?,
    evalExpr?, Clight.Expr.typeOf]
  rw [hb,
    show (clightModel program runtime).sizeValue
        ((clightModel program runtime).sizeOf (.long .signed Clight.noAttr)) = Value.long 8 from
      SizeShift.sizeOf_long program.composites .signed Clight.noAttr,
    show (clightModel program runtime).intValue 8 = Value.int 8 from rfl]
  simp only [UIntType.binary_mul_sizeBits]
  unfold Option.map Option.bind
  dsimp only
  simp only [ClightSemantics.TempEnvironment.set, eq_self, ↓reduceIte]
  rw [(amount_steps b 0 memory).1]
  dsimp only
  rw [(amount_steps b 0 memory).2.2.2.2]
  dsimp only
  rw [(amount_steps _ 64 memory).2.2.2.1]
  dsimp only
  rw [(amount_steps _ 0 memory).2.2.2.2]

/-- The step `ptrdiff_t lhs = (ptrdiff_t)a1;` of `lean_isize_shift_right`, before any statement
`rest`, when the variable `first` reads the `size_t` word `a`: the cast of `unsigned long` to
`long` keeps the word (`amount_steps`), so `lhs` is the `long` `a`. -/
theorem lhs_exec (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (a : UInt64) (ha : var first UIntHeaderClight.Width.usize.type = some (Value.long a))
    (returnType : Clight.CType) (memory : (clightModel program runtime).Memory)
    (rest : Clight.Statement)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime)) :
    execStmt? (clightModel program runtime) var returnType memory
      (.sequence (.setTemp lhs (SignedHeaderClight.lift
          (.cast (.variable first UIntHeaderClight.Width.usize.type) ScalarClight.signedLongType)
          ScalarClight.signedLongType)) rest) temps =
      execStmt? (clightModel program runtime) var returnType memory rest
        (temps.set lhs (Value.long a)) := by
  simp only [UIntHeaderClight.Width.usize, UIntHeaderClight.Width.uint64] at ha
  simp only [SignedHeaderClight.lift, ScalarClight.signedLongType,
    UIntHeaderClight.Width.usize, UIntHeaderClight.Width.uint64, execStmt?,
    evalExpr?, Clight.Expr.typeOf]
  rw [ha]
  unfold Option.map Option.bind
  dsimp only
  rw [(amount_steps a 0 memory).1]

/-- The temporaries after the steps of `lhs_exec` and `amount_exec`: `lhs` reads `x` (it is neither
`rhs` nor `size`, `ite_eq_right`) and `rhs` reads `y` (`ite_eq_left`). -/
theorem shiftRight_temps (distinctLhsSize : lhs ≠ size) (distinctLhsRhs : lhs ≠ rhs)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (x y z : (clightModel program runtime).Value) :
    ((temps.set lhs x).set size z).set rhs y lhs = some x ∧
      ((temps.set lhs x).set size z).set rhs y rhs = some y := by
  constructor
  · show (if lhs = rhs then some y else if lhs = size then some z else
      if lhs = lhs then some x else temps lhs) = some x
    rw [ite_eq_right distinctLhsRhs, ite_eq_right distinctLhsSize, ite_eq_left rfl]
  · show (if rhs = rhs then some y else _) = some y
    rw [ite_eq_left rfl]

/-- The step `return (size_t)(lhs >> rhs);` of `lean_isize_shift_right` from any temporaries at
which `lhs` reads the `long` word `x` and `rhs` the `long` word `y` below `64`: the arithmetic shift
(`binary_shiftRight_long`), then the casts to `unsigned long` (`amount_steps`), which keep the word.
The words are variables here, so no step computes a word. -/
theorem shiftRight_return_step
    (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (memory : (clightModel program runtime).Memory) (x y : UInt64) (h : y.toBitVec.toNat < 64)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (hl : temps lhs = some (Value.long x)) (hr : temps rhs = some (Value.long y)) :
    execStmt? (clightModel program runtime) var UIntHeaderClight.Width.usize.type memory
      (.return (some (.cast (.binary .shiftRight (.tempVariable lhs ScalarClight.signedLongType)
        (.tempVariable rhs ScalarClight.signedLongType)
        (SignedHeaderClight.promoted ScalarClight.signedLongType))
        UIntHeaderClight.Width.usize.type))) temps =
      some (.returned (Value.long
        (Word64.ofBits (FixedWidth.signedShiftRight x.toBitVec y.toBitVec.toNat)))) := by
  simp only [SignedHeaderClight.promoted,
    UIntHeaderClight.Width.usize, UIntHeaderClight.Width.uint64,
    ScalarClight.signedLongType, execStmt?, evalExpr?, Clight.Expr.typeOf]
  rw [hl, hr]
  unfold Option.map Option.bind
  dsimp only
  rw [binary_shiftRight_long x y h memory]
  dsimp only
  rw [(amount_steps _ 0 memory).2.1]
  dsimp only
  rw [(amount_steps _ 0 memory).2.2.1]

/-- The word of the shift of `a` by the amount `((b % 64) + 64) % 64` of `amount_exec` is the word
of `Int64.shiftRight a b` (`amount_toNat`, `toUInt64_shiftRight`). -/
theorem shiftRight_word (a b : Int64) :
    Word64.ofBits (FixedWidth.signedShiftRight a.toUInt64.toBitVec
      (Word64.ofBits ((FixedWord.add (Word64.ofBits (b.toUInt64.toBitVec.srem (64 : UInt64).toBitVec))
        64).toBitVec.srem (64 : UInt64).toBitVec)).toBitVec.toNat) =
      (Int64.shiftRight a b).toUInt64 := by
  rw [(amount_toNat b.toUInt64).1, toUInt64_shiftRight]

/-- The step `return (size_t)(lhs >> rhs);` of `lean_isize_shift_right` after the steps of
`lhs_exec` and `amount_exec`: `lhs` reads the word of `a` and `rhs` the amount at the word of `b`
(`shiftRight_temps`), the step is `shiftRight_return_step` at these words, below `64` by
`amount_toNat`, and its word that of `Int64.shiftRight a b` (`shiftRight_word`). -/
theorem shiftRight_return_exec (distinctLhsSize : lhs ≠ size) (distinctLhsRhs : lhs ≠ rhs)
    (var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value)
    (memory : (clightModel program runtime).Memory) (a b : Int64)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime)) :
    execStmt? (clightModel program runtime) var UIntHeaderClight.Width.usize.type memory
      (.return (some (.cast (.binary .shiftRight (.tempVariable lhs ScalarClight.signedLongType)
        (.tempVariable rhs ScalarClight.signedLongType)
        (SignedHeaderClight.promoted ScalarClight.signedLongType))
        UIntHeaderClight.Width.usize.type)))
      (((temps.set lhs (Value.long a.toUInt64)).set size (Value.long 64)).set rhs
        (Value.long (Word64.ofBits ((FixedWord.add (Word64.ofBits
          (b.toUInt64.toBitVec.srem (64 : UInt64).toBitVec)) 64).toBitVec.srem
            (64 : UInt64).toBitVec)))) =
      some (.returned (Value.long (Int64.shiftRight a b).toUInt64)) := by
  have reads := shiftRight_temps distinctLhsSize distinctLhsRhs temps (Value.long a.toUInt64)
    (Value.long (Word64.ofBits ((FixedWord.add (Word64.ofBits
      (b.toUInt64.toBitVec.srem (64 : UInt64).toBitVec)) 64).toBitVec.srem
        (64 : UInt64).toBitVec))) (Value.long 64)
  rw [shiftRight_return_step var memory a.toUInt64 _ (by
    rw [(amount_toNat b.toUInt64).1]; exact (amount_toNat b.toUInt64).2) _ reads.1 reads.2,
    shiftRight_word]

/-- The run of the body of `lean_isize_shift_right` (`SignedHeaderClight.sizeShiftRight`) on the
`uint64_t` words of `a b : Int64`, one step at a time: `lhs` is the word of `a` (`lhs_exec`),
`size` and `rhs` the steps of `amount_exec`, and the shift of `lhs` by `rhs` the word of
`Int64.shiftRight a b` (`binary_shiftRight_long`, `amount_toNat`, `toUInt64_shiftRight`). It
replaces the whole-body `simp` of `header_size_shift`, whose `decide := true` put literals of
`2 ^ 64` into the proof. -/
theorem sizeShiftRight_exec (distinct : first ≠ second) (distinctLhsSize : lhs ≠ size)
    (distinctLhsRhs : lhs ≠ rhs) (a b : Int64) :
    ∀ memory temps, execStmt? (clightModel program runtime)
      (parameterValue? (SignedHeaderClight.sizeShiftRight first second lhs size rhs).parameters
        [Value.long a.toUInt64, Value.long b.toUInt64])
      (SignedHeaderClight.sizeShiftRight first second lhs size rhs).returnType memory
      (SignedHeaderClight.sizeShiftRight first second lhs size rhs).body temps =
        some (.returned (Value.long (Int64.shiftRight a b).toUInt64)) := by
  intro memory temps
  simp only [SignedHeaderClight.sizeShiftRight, UIntHeaderClight.binaryFunction]
  rw [lhs_exec _ a.toUInt64 (UIntType.parameterValue?_first
    (V := (clightModel program runtime).Value) _ rfl (Value.long a.toUInt64)
    (Value.long b.toUInt64)),
    amount_exec _ b.toUInt64 (UIntType.parameterValue?_second
    (V := (clightModel program runtime).Value) distinct _ rfl (Value.long a.toUInt64) _)]
  exact shiftRight_return_exec distinctLhsSize distinctLhsRhs _ memory a b temps

/-- The run of the body of `lean_isize_shift_left` (`SignedHeaderClight.sizeShiftLeft`) on the
`uint64_t` words of `a b : Int64`, one step at a time: `size` and `rhs` the steps of
`amount_exec`, and the shift of `a` by `rhs` the word of `Int64.shiftLeft a b`
(`binary_shiftLeft_long`, `amount_toNat`, `toUInt64_shiftLeft`). It replaces the whole-body
`simp` of `header_size_shift`, whose `decide := true` put literals of `2 ^ 64` into the proof
. -/
theorem sizeShiftLeft_exec (distinct : first ≠ second) (a b : Int64) :
    ∀ memory temps, execStmt? (clightModel program runtime)
      (parameterValue? (SignedHeaderClight.sizeShiftLeft first second size rhs).parameters
        [Value.long a.toUInt64, Value.long b.toUInt64])
      (SignedHeaderClight.sizeShiftLeft first second size rhs).returnType memory
      (SignedHeaderClight.sizeShiftLeft first second size rhs).body temps =
        some (.returned (Value.long (Int64.shiftLeft a b).toUInt64)) := by
  intro memory temps
  simp only [SignedHeaderClight.sizeShiftLeft, UIntHeaderClight.binaryFunction]
  rw [amount_exec _ b.toUInt64 (UIntType.parameterValue?_second
    (V := (clightModel program runtime).Value) distinct _ rfl (Value.long a.toUInt64) _)]
  simp only [UIntHeaderClight.Width.usize, UIntHeaderClight.Width.uint64,
    ScalarClight.signedLongType, execStmt?, evalExpr?, Clight.Expr.typeOf]
  rw [UIntType.parameterValue?_first (V := (clightModel program runtime).Value) _ rfl
    (Value.long a.toUInt64) (Value.long b.toUInt64)]
  unfold Option.map Option.bind
  simp only [ClightSemantics.TempEnvironment.set, eq_self, ↓reduceIte]
  rw [(amount_steps _ 0 memory).2.1]
  dsimp only
  rw [binary_shiftLeft_long _ _ (by
    rw [(amount_toNat b.toUInt64).1]; exact (amount_toNat b.toUInt64).2) memory]
  dsimp only
  rw [(amount_steps _ 0 memory).2.2.1]
  dsimp only
  rw [(amount_toNat b.toUInt64).1, toUInt64_shiftLeft]

/-- The body of `lean_isize_shift_right` on the `uint64_t` words of `a b : Int64` returns the word
of `Int64.shiftRight a b`, the arithmetic shift of `a` by `b` modulo `64`
(`SignedHeaderClight.sizeShiftRight`): the side conditions by `header_size_shift`, the body by
`sizeShiftRight_exec`. -/
theorem computes_sizeShiftRight (distinct : first ≠ second) (distinctLhsSize : lhs ≠ size)
    (distinctLhsRhs : lhs ≠ rhs) (distinctSizeRhs : size ≠ rhs) (a b : Int64) :
    Computes program runtime (SignedHeaderClight.sizeShiftRight first second lhs size rhs)
      [.long a.toUInt64, .long b.toUInt64] (.long (Int64.shiftRight a b).toUInt64) := by
  have := Ne.symm distinct
  have := Ne.symm distinctLhsSize
  have := Ne.symm distinctLhsRhs
  have := Ne.symm distinctSizeRhs
  header_size_shift
  exact sizeShiftRight_exec distinct distinctLhsSize distinctLhsRhs a b

/-- The body of `lean_isize_shift_left` on the `uint64_t` words of `a b : Int64` returns the word
of `Int64.shiftLeft a b`, the shift of `a` by `b` modulo `64`
(`SignedHeaderClight.sizeShiftLeft`): the side conditions by `header_size_shift`, the body by
`sizeShiftLeft_exec`. -/
theorem computes_sizeShiftLeft (distinct : first ≠ second) (distinctSizeRhs : size ≠ rhs)
    (a b : Int64) :
    Computes program runtime (SignedHeaderClight.sizeShiftLeft first second size rhs)
      [.long a.toUInt64, .long b.toUInt64] (.long (Int64.shiftLeft a b).toUInt64) := by
  have := Ne.symm distinct
  have := Ne.symm distinctSizeRhs
  header_size_shift
  exact sizeShiftLeft_exec distinct a b

/-- `lean_isize_shift_right` on the bits of `a` and `b` returns the bits of
`ISize.shiftRight a b`, the arithmetic shift of `a` by `b` modulo `sizeof(ptrdiff_t) * 8`, when
`System.Platform.numBits = 64`. -/
@[header_row ISize.shiftRight "lean_isize_shift_right"]
theorem computes_shiftRight (numBits : System.Platform.numBits = 64)
    (distinct : first ≠ second) (distinctLhsSize : lhs ≠ size) (distinctLhsRhs : lhs ≠ rhs)
    (distinctSizeRhs : size ≠ rhs) (a b : _root_.ISize) :
    Computes program runtime (SignedHeaderClight.sizeShiftRight first second lhs size rhs)
      [.long a.toUSize.toUInt64, .long b.toUSize.toUInt64]
      (.long (ISize.shiftRight a b).toUSize.toUInt64) :=
  computes_word_of_toInt64 numBits (args := [a, b]) (toInt64_shiftRight numBits a b)
    (computes_sizeShiftRight distinct distinctLhsSize distinctLhsRhs distinctSizeRhs a.toInt64
      b.toInt64)

/-- `lean_isize_shift_left` on the bits of `a` and `b` returns the bits of
`ISize.shiftLeft a b`, the shift of `a` by `b` modulo `sizeof(ptrdiff_t) * 8`, when
`System.Platform.numBits = 64`. -/
@[header_row ISize.shiftLeft "lean_isize_shift_left"]
theorem computes_shiftLeft (numBits : System.Platform.numBits = 64)
    (distinct : first ≠ second) (distinctSizeRhs : size ≠ rhs) (a b : _root_.ISize) :
    Computes program runtime (SignedHeaderClight.sizeShiftLeft first second size rhs)
      [.long a.toUSize.toUInt64, .long b.toUSize.toUInt64]
      (.long (ISize.shiftLeft a b).toUSize.toUInt64) :=
  computes_word_of_toInt64 numBits (args := [a, b]) (toInt64_shiftLeft numBits a b)
    (computes_sizeShiftLeft distinct distinctSizeRhs a.toInt64 b.toInt64)

end CertiLean.Tactic.Header.ISize
