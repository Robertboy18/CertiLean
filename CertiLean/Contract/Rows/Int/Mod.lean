/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Int.Emod

/-!
# `lean_int_mod` on small `Int`s: its word arithmetic

The 64-bit fast path of `lean_int_mod` (lean.h:2076-2085, Lean 4.37.0, behind the extern
`Int.tmod`) on two scalar objects:

```c
int64_t v1 = lean_scalar_to_int64(a1);
int64_t v2 = lean_scalar_to_int64(a2);
if (v2 == 0)
    return a1;
else
    return lean_int64_to_int(v1 % v2);
```

It is the fast path of `lean_int_emod` without the correction, so it reuses that word arithmetic
(`Contract.Rows.Int.Emod`: `rem?_ofNat_emod`, `tmod_bounds`, `equal_zero_ofNat_emod`):

* `tmod_small`: `Int.tmod a b` is small for every `a` and every small `b ≠ 0`;
* `rem?_ofNat_tmod`: the C remainder `v1 % v2` of the `int64_t` words of a small `a` and a small
  `b ≠ 0` is the word of `Int.tmod a b`.

The header row of `lean_int_mod`, with those of the other three division functions of lean.h, is
`computes_intDivision_small` (`Contract.Rows.Int.Division`).
-/

@[expose] public section

namespace CertiLean.Tactic.Header.IntArith

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Model (IntSmall)

/-- `Int.tmod a b` is small for every `a` and every small `b ≠ 0`: `|a.tmod b| < |b| ≤ 2 ^ 31`. -/
theorem tmod_small {a b : Int} (secondSmall : IntSmall b) (nonzero : b ≠ 0) :
    IntSmall (a.tmod b) := by
  have bounds := tmod_bounds (a := a) nonzero
  unfold IntSmall at *
  omega

/-- **The remainder of `lean_int_mod` on small `Int`s.** The C remainder `v1 % v2` of two
`int64_t` (`FixedWord.rem?` at `.signed`) of the words of a small `a` and a small `b ≠ 0` is defined
and is the word of `Int.tmod a b`. -/
theorem rem?_ofNat_tmod {a b : Int} (firstSmall : IntSmall a) (secondSmall : IntSmall b)
    (nonzero : b ≠ 0) :
    FixedWord.rem? .signed (UInt64.ofNat (a % 2 ^ 64).toNat) (UInt64.ofNat (b % 2 ^ 64).toNat) =
      some (UInt64.ofNat ((a.tmod b) % 2 ^ 64).toNat) := by
  obtain ⟨r, defined, value⟩ := rem?_ofNat_emod firstSmall secondSmall nonzero
  rw [defined]
  congr 1
  apply UInt64.toBitVec_inj.mp
  apply BitVec.toInt_inj.mp
  rw [value, toInt_ofNat_emod (tmod_small (a := a) secondSmall nonzero)]

end CertiLean.Tactic.Header.IntArith
