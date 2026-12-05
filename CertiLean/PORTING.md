# Building CompCert4Lean on Lean 4.35

CertiLean builds against [CompCert4Lean](https://github.com/fanlong/compcert4lean) at commit 0aeaf3278af8. That
commit is on Lean 4.33, and LeanCodegen is on Lean 4.35, so the copy of CompCert4Lean that CertiLean uses needs a
few changes, in six files. Four of them are what it takes to build on Lean 4.35. The other two only matter if you
want Lean's kernel to evaluate the compiler's passes, e.g. with `decide +kernel`. CertiLean itself doesn't do that,
so it doesn't need them. They don't change any statement or proof, though, and we build with all six.

Paths are relative to the root of the CompCert4Lean clone. The code shown here is code we add. For CompCert4Lean's
own lines, we only say what to change.

## Needed to build

### `lean-toolchain`

Set it to

```
leanprover/lean4:v4.35.0
```

### `CompCert4Lean/Lib/IEEE754_extra.lean`

In Lean 4.35, `Decidable` is a structure and `decide p` is its first field, so for an abstract `p`, `decide p` is
no longer definitionally equal to `if p then true else false`. One step of `ieee_manual_round_exact` relies on that.
Its `refine` leaves three goals, and in the second one, the first conjunct (the canonical-exponent check, closed with
`if_pos hcanonical`) is restated with `change` as an `if … then true else false`. State it instead with
`show decide (…) = true`, the same equation inside, and close it with `exact decide_eq_true hcanonical`. The second
conjunct, just below it, compiles as it is.

### `CompCert4Lean/Lib/Floats.lean`

Lean 4.35's float model (`Float.Model.UnpackedFloat.unpackExponent` and `unpackMantissa`) extracts the fields of a
float with `BitVec.extractLsb' start len`, where Lean 4.33 used `BitVec.extractLsb hi lo`, the form the proofs here
are written for. Three changes:

1. Add these six lemmas in `namespace CompCert4Lean.Lib.Floats`, right after the `open` lines at the start of the
   file. They fold the new form back into the old one, by `rfl`:

   ```lean
   @[simp] theorem extractLsb'_23_8 (b : BitVec 32) : BitVec.extractLsb' 23 8 b = BitVec.extractLsb 30 23 b := rfl
   @[simp] theorem extractLsb'_0_23 (b : BitVec 32) : BitVec.extractLsb' 0 23 b = BitVec.extractLsb 22 0 b := rfl
   @[simp] theorem extractLsb'_31_1 (b : BitVec 32) : BitVec.extractLsb' 31 1 b = BitVec.extractLsb 31 31 b := rfl
   @[simp] theorem extractLsb'_52_11 (b : BitVec 64) : BitVec.extractLsb' 52 11 b = BitVec.extractLsb 62 52 b := rfl
   @[simp] theorem extractLsb'_0_52 (b : BitVec 64) : BitVec.extractLsb' 0 52 b = BitVec.extractLsb 51 0 b := rfl
   @[simp] theorem extractLsb'_63_1 (b : BitVec 64) : BitVec.extractLsb' 63 1 b = BitVec.extractLsb 63 63 b := rfl
   ```

2. In `sqrt_nan_equiv`, add `extractLsb'_23_8` and `extractLsb'_0_23` to the last `simp only` of the proof.
3. In `remaining_components_notNaN64`, add Lean's `BitVec.extractLsb'_toNat` to the `simp only` at the hypothesis
   `extracted`.

### `CompCert4Lean/X86/Asmgenproof1.lean`

On Lean 4.35, `transl_cond_correct` needs more than the default 200,000 heartbeats. Put this line right before the
theorem:

```lean
set_option maxHeartbeats 4000000 in
```

## Only for evaluating the compiler in the kernel

Neither of these touches a statement or a proof, and CompCert4Lean builds with or without them.

### `CompCert4Lean/Backend/RTLgen.lean`

Delete the `termination_by` clause at the end of `transl_stmt` and the one at the end of `reserve_labels`. With the
clause, Lean compiles them by well-founded recursion, which the kernel doesn't reduce in practice. Both recursions are
structural, and without the clause Lean compiles them that way, so the kernel can unfold them.

### `CompCert4Lean/Lib/Wfsimpl.lean`

Add `accGen` in `namespace CompCert4Lean.Lib.Wfsimpl`, just before `Fix`:

```lean
/-- `wf` behind `2 ^ n - 1` accessibility constructors, built on demand. It is the same proof as `wf`
(proof irrelevance), but the kernel can reduce a recursion of fewer than `2 ^ n` steps over it
without reducing `wf` itself. -/
def accGen {A : Type} {R : A → A → Prop} :
    Nat → CompCert4Lean.Foundation.Recursion.Rocq.Coq.Init.Wf.well_founded R →
      CompCert4Lean.Foundation.Recursion.Rocq.Coq.Init.Wf.well_founded R
  | 0, wf => wf
  | n + 1, wf => fun x =>
      .Acc_intro x fun y _ => accGen n (accGen n wf) y
```

Then, in the body of `Fix`, pass `accGen 40 Rwf` to the underlying `Fix` in place of `Rwf`. It's the same trick as
Rocq's `Acc_intro_generator`. By proof irrelevance nothing that mentions `Fix` changes, but the kernel can now run a
recursion of fewer than `2 ^ 40` steps through `Fix` (`PrimIter.iterate` in `CompCert4Lean/Lib/Iteration.lean`, for
example) without reducing `Rwf`.

## Then build

In the clone, `lake build CompCert4Lean` builds the library. It takes a while (a bit under an hour on one core for
us). Then `lake build` in `CertiLean/` builds CertiLean against it, as in [README.md](README.md).
