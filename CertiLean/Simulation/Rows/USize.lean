/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Rows.SizeShift

/-!
# The `size_t` functions of `lean.h` compute their Lean definitions

On the LP64 targets, `size_t` and `uint64_t` are both `unsigned long`, and 16 of the `lean_usize_*`
functions of `lean.h` have the C body of the `lean_uint64_*` function of the same name: `add`,
`sub`, `div`, `mod`, `land`, `lor`, `xor`, `complement`, `neg`, `log2`, `dec_eq`, `dec_lt`,
`dec_le`, `to_uint8`, `to_uint16` and `to_uint32`. `lean_usize_to_uint64`, `return ((uint64_t)a);`,
has the body of `lean_uint64_to_usize`, `return ((size_t)a);`, and `lean_usize_mul` is `return
a1*a2;` (`UIntHeaderClight.sizeMul`, while `lean_uint64_mul` is `return 1U*a1*a2;`), and
`lean_usize_shift_left` and `lean_usize_shift_right` reduce the shift amount modulo
`sizeof(size_t) * 8` (`UIntHeaderClight.sizeShiftLeft`, `sizeShiftRight`). Their Clight bodies
are therefore the `UIntHeaderClight` bodies at `UIntHeaderClight.Width.uint64`, `sizeMul`,
`sizeShiftLeft` and `sizeShiftRight`, and `computes_*` states that such a body, run by the
concrete model `Concrete.clightModel program runtime` on the `size_t` arguments `a` and `b`
(passed as `.long a.toUInt64`), returns the Lean
function `USize.*` of the same arguments: `.long (USize.* a b).toUInt64`, the `uint8_t` Boolean for
the comparisons, and the value of the target type for a conversion. Each theorem is the instance
at the width `.usize` of the theorem of `Simulation.Rows.Unsigned` that states it once over the width
(`UIntType.computes_*`, `UIntType.computes_sizeMul`, `UIntType.computes_log2` of
`Simulation.Rows.Log2`, and `UIntType.computes_sizeShiftLeft` and
`computes_sizeShiftRight` of `Tactic.Header.SizeShift`), whose `size_t` cases rewrite with the
lemmas `USize.toUInt64_*` and `USize.setWidth_toBitVec_*` of `Simulation.Rows.Word`. `computes_add`,
`computes_sub`, `computes_mul`, `computes_shiftLeft`, `computes_shiftRight`, `computes_complement`,
`computes_neg` and `computes_log2` assume `System.Platform.numBits = 64`, the width of `size_t` on
these targets; the others hold at every
`System.Platform.numBits`. The theorems and their attributes `@[header_row]` are generated from
the widths and the operations by `unsigned_header_theorems USize` (`Tactic.Header.Generate`): a
family of rows, for 64-bit targets only (their source rows have no result unless
`System.Platform.numBits = 64`).
-/

@[expose] public section

namespace CertiLean.Tactic.Header.USize

unsigned_header_theorems USize

end CertiLean.Tactic.Header.USize
