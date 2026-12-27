# FloatLib proofs for Float and Float32

For every binary32 and binary64 input word, the bridge relates the Lean 4.37
model, the corresponding FloatLib number and the result of CertiLean's C
semantics. For the default scalar SSE model it gives the result bits,
including signed zeros and NaN payloads, with nearest-even rounding, masked
exceptions, gradual underflow and no input flushing. The [AArch64 proofs](#aarch64)
give exact comparisons, negation and precision changes. They compare arithmetic
results through Lean's bit API, which canonicalizes NaNs. The arithmetic equalities
omit exception flags. Physical hardware conformance remains a separate check.

The three optional packages build separately from the core library.

## What to use

The public namespace is `CertiLean.IEEE`. The two specializations are
`Binary32` and `Binary64`. FloatLib's `native_width_pair` generates both
from the same proofs.

| Files | Guarantee |
| --- | --- |
| [Widths](./CertiLeanFloat/Widths.lean), [Model](./CertiLeanFloat/Model.lean), [Numbers](./CertiLeanFloat/Numbers.lean) | Import and export packed values. Decoding commutes with arithmetic, square root, fused multiply-add, sign, absolute value, the four minimum and maximum variants, comparison and classification. Integer and decimal inputs use exact rationals. |
| [Words](./CertiLeanFloat/Words.lean), [Rounding](./CertiLeanFloat/Rounding.lean) | Exact word equations on every input. Finite real results have FloatLib's nearest-even meaning under the stated domain conditions. |
| [Claims](./CertiLeanFloat/Claims.lean), [Clight](./CertiLeanFloat/Clight.lean) | `total_iff` transports any native float result specification to FloatLib in both directions. For add, subtract, multiply, divide, negate, equality, less and less-or-equal, the modeled header bodies terminate and give the specified result for every call. |
| [Casts](./CertiLeanFloat/Casts.lean), [Size](./CertiLeanFloat/Size.lean), [Exit](./CertiLeanFloat/Exit.lean) | Generate 36 integer conversions from CertiLean's header table. The LP64 wrappers saturate after truncation. A direct C cast has a result only on its defined domain. |
| [Cross](./CertiLeanFloat/Cross.lean), [Export](./CertiLeanFloat/Export.lean), [Array](./CertiLeanFloat/Array.lean) | Prove both precision changes, characterize all 14 scalar export rows, and preserve every bit on both forms of a FloatArray read. |
| [Hardware](./Hardware/CertiLeanHardware/) | Match scalar SSE words, comparisons, conversions and integer casts with lean-hardware-float. The generic SSE proofs include square root and FMA at each shared rounding mode. |
| [AArch64](./Hardware/CertiLeanHardware/AArch64/) | Compare the modeled C operations to the default AArch64 instruction semantics on every binary32 and binary64 input. See the scope of each proof below. |
| [Assembly](./Assembly/CertiLeanFloatAsm/) | Match CompCert4Lean operators to FloatLib and SSE. `Entry` accepts an existing linked program. `Standalone` constructs a checked main with CompCert runtime helper declarations and proves initialization and translation. `Headers` specializes it to arithmetic, comparisons, negation and both precision changes. |

`bits` preserves the stored word. Lean's `toBits` canonicalizes NaNs.
`export_iff` proves exactly when a word observed through that API has the
specified value. `export_binary` composes the input and output conversions.
For example, these statements hold for every pair of arguments.

```lean
import CertiLeanFloatAsm

open CertiLean CertiLean.IEEE FloatLib.Floats
open CertiLean.CompCert.V318 CertiLean.EmitC

/-- Every successful compilation of this equality test exits with the IEEE Boolean. -/
theorem checkEquality32 {i j : Clight.Ident} (h : i ≠ j) (x y : Binary32) :
    Exits (Standalone.call (Float32HeaderClight.beq i j) (Binary32.args (x, y)))
      (x == y).toUInt8.toUInt32 :=
  Binary32.comparison_exits (.beq h) x y

/-- A sum observed through the runtime bit API is the canonicalized FloatLib sum. -/
theorem checkSum64 (x y : Binary64) :
    Concrete.FloatFormat.canonical
      (Concrete.FloatFormat.add (Binary64.canonical x) (Binary64.canonical y)) =
    Binary64.canonical (x + y) :=
  Binary64.export_binary Concrete.Binary64.model_add x y _ (Binary64.decode_add x y)

#assert_axioms checkEquality32 checkSum64
```

## AArch64

Does an Arm64 comparison make the same decision as the C code when one operand is a NaN?
Do the models agree on the sign of a zero quotient? In the default AArch64 model,
both answers are yes. The proofs cover every input word, including subnormals, infinities and signaling
NaNs. They assume nearest-even arithmetic, gradual underflow and disabled traps.

Save this as `packages/Float/Hardware/ArmDemo.lean`. After [building Hardware](#reproduce),
run `lake env lean ArmDemo.lean` from that directory.

```lean
import CertiLeanHardware

open CertiLean.IEEE CertiLean.CompCert.V318
open FloatLib.Floats

/-- A single FCMP on two binary32 words gives the C less-than result in the N bit. -/
theorem checkLess32 (x y : UInt32) :
    Concrete.Scalar.compareFloat .less x y =
      (AArch64Float.Spec.fcmp .binary32 .default x.toBitVec y.toBitVec).1.getLsbD 3 :=
  Binary32.aarch64_compare .less x y

/-- Every non-NaN quotient matches FDIV word for word, including negative zero. -/
theorem checkQuotient64 (x y : Binary64) :
    Concrete.FloatFormat.canonical
        (Concrete.FloatFormat.div (Binary64.bits x) (Binary64.bits y)) =
      Concrete.FloatFormat.canonical (UInt64.ofBitVec (AArch64Float.Spec.fdiv
        .binary64 .default (Binary64.bits x).toBitVec (Binary64.bits y).toBitVec).1) :=
  Binary64.aarch64_div x y

#assert_axioms checkLess32 checkQuotient64
```

The proofs connect Clight operations to modeled instructions. They leave AArch64
code generation, instruction sequencing, linking and execution on a processor open.
The assembly package currently targets x86-64.

| AArch64 instructions | What Lean checks |
| --- | --- |
| [FCMP, FNEG](./Hardware/CertiLeanHardware/AArch64/Compare.lean) | The six Clight comparisons agree with conditions on the four NZCV bits. Negation flips only the sign, even for a signaling NaN. The three comparison headers and the negation header terminate with the specified results. |
| [FADD, FSUB, FMUL, FDIV](./Hardware/CertiLeanHardware/AArch64/Arithmetic.lean) | The four Clight headers terminate. On the original input words, the result agrees with AArch64 bit for bit unless both outputs are NaNs. `FSQRT` and `FMADD` have separate FloatLib value proofs. |
| [FCVT](./Hardware/CertiLeanHardware/AArch64/Convert.lean) | Every execution of either precision-change header returns the exact converted word, including the quieted NaN payload. |
| [SCVTF, UCVTF, FCVTZS, FCVTZU](./Hardware/CertiLeanHardware/AArch64/Integer.lean) | Conversion from integers agrees exactly. Conversion to integers truncates and saturates on AArch64. Direct C casts agree when the input is finite and its truncated value is in range. |

Why canonicalize the result of division? For binary64 `0 / 0`, the modeled AArch64
result is `0x7ff8000000000000`. Clight uses the x86-64 default `0xfff8000000000000`.
Lean's `toBits` gives the same word for both. The operand rule differs too. Add a quiet
NaN to a signaling NaN and AArch64 chooses the signaling NaN's payload. Clight uses
the first operand's payload. See the checked examples `AArch64.invalid_quotient` and
`AArch64.nan_priority` in [Arithmetic](./Hardware/CertiLeanHardware/AArch64/Arithmetic.lean).

## Scope

The C++ scalar exports use CertiLean's existing runtime contracts. Lean 4.37
leaves `Float.toFloat32` and `Float32.toFloat` opaque. The precision-change
theorems use the modeled C operations and FloatLib casts. They require no
equations for those opaque constants.

The C proofs compare values. For FMA, a zero times infinity with a
quiet NaN addend can have a different invalid flag.

`Exits` proves that translation succeeds and that every successful compilation
has exactly one observable behavior, termination with the specified 32-bit
word and an empty trace. A comparison always returns zero or one. A floating
result must pass the signed C integer cast in `exitWord?`. Actual compilation
success, linking and execution of a particular binary remain separate checks.
For the comparison of the two binary32 zeros, the kernel checks compilation
as well (`CertiLeanFloatAsm.Compiled`).

## Reproduce

Use Lean 4.37.0. The manifests pin FloatLib 4.6.0 at `fdbbf09499` and
lean-hardware-float at `1863eea3c3`. Build the core first to fetch FloatLib.
For Assembly, prepare the CompCert4Lean checkout at `0aeaf3278a` as described
in [Asm/PORTING.md](../Asm/PORTING.md).

```sh
(cd packages/Float && lake build && lake env lean Audit.lean)
(cd packages/Float/Hardware && lake build && lake env lean Audit.lean)
(cd packages/Float/Assembly && lake build && lake env lean Audit.lean)
```

The prefix audits on `2d3514bffc` checked 302 declarations for Float,
379 with Hardware and 843 with Assembly. Each count includes the preceding
packages. All dependencies were within `propext`, `Classical.choice` and
`Quot.sound`.
