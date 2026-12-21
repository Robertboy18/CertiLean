# CertiLean with Meta's Lean CompCert

This optional package uses [Meta's Lean CompCert](https://github.com/facebookresearch/lean-compcert/tree/77459516ce49005510eef3f510eb5461bf711379).
It has no CompCert4Lean dependency. The ordinary CertiLean build skips both assembly packages.

## What the theorem covers

For any checked input and argument list, `Entry.computes` takes CertiLean's
`Returns` proof and an `Entry` witness. It proves the x86-64 program has exactly
one behavior, termination with an empty trace and the expected 32-bit result.
For a 64-bit integer this is the low word. The witness must supply

* a Meta C program and a proof that every C behavior agrees with the CertiLean
  call for every integer result,
* an external-call model satisfying the compiler's three runtime conditions,
* inlining and allocation data and a proof that `compileChecked` produces the target.

For programs without external calls, `Entry.closed` uses Meta's `noExternals`
model and its proofs of all three runtime conditions. C correspondence must
still exclude getting stuck in that model.

`completeDecision` specializes this theorem to the true decision byte and pairs
the proposition with the assembly result. The target is an assembly syntax tree.
Assembling, linking and executing a binary remain outside the theorem.

## Using the tactic

Import `CertiLeanMeta.Decision` to enable `by certified_decide +complete`.
This module needs `deps/lean-compcert` (see Build below).
It certifies the root of `decide p` itself on the kernel route of `certified_decide`,
requests an `Entry` instance for the exact generated scalar input with no arguments,
and checks the axioms of the combined theorem.
Missing evidence fails the tactic.

**No automatic witness producer and no `Entry` instance are included yet**, so
`+complete` proves no goal of this repository. The missing work is to construct
the C entry, prove its correspondence from the translation, and supply checked
compiler data. The [existing assembly bridge](../Asm/README.md) stays available
until this path covers its proofs and inputs.

## Build

Start in this directory with an empty `deps/lean-compcert`. The external dependency
has its own [license](https://github.com/facebookresearch/lean-compcert/blob/77459516ce49005510eef3f510eb5461bf711379/LICENSE).
The pinned version targets Lean 4.36. The commands below update the toolchain
and adapt two conditional rewrites in a division proof for Lean 4.37.

```bash
set -eo pipefail
rev=77459516ce49005510eef3f510eb5461bf711379
mkdir -p deps/lean-compcert
curl -fsSL "https://codeload.github.com/facebookresearch/lean-compcert/tar.gz/$rev" |
  tar -xz -C deps/lean-compcert --strip-components=1
(
  cd deps/lean-compcert
  sed -i 's/v4.36.0/v4.37.0/' lean-toolchain
  sed -i 's/"version": "1.2.0"/"version": "1.3.0"/' lake-manifest.json
  sed -i '1535s/rw \[divs_mul, if_pos hm\]/simp only [divs_mul, Int.half_modulus, ite_eq_left hm]/;1569s/rw \[divs_mul, if_neg hm\]/simp only [divs_mul, Int.half_modulus, ite_eq_right hm]/' CompCert/backend/SelectDivproof.lean
)
lake build
```
