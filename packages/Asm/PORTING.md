# Building CompCert4Lean on Lean 4.37

CertiLean uses CompCert4Lean at commit `0aeaf3278af87ba5b50c7c033ef3127d13a3315d`,
whose toolchain is Lean 4.33. The changes below bring that exact commit to Lean 4.37.0.
The compatibility changes first needed for Lean 4.35 still apply; the additional 4.37
changes are listed separately below. The two changes for kernel evaluation remain
separate from the proof-porting changes. All theorem statements stay the same.

Paths are relative to the root of the CompCert4Lean clone. The code shown here is code we add. For CompCert4Lean's
own lines, we only say what to change.

## Needed to build

### `lean-toolchain`

Set it to

```
leanprover/lean4:v4.37.0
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

## Additional changes for Lean 4.37

These changes concern dependent pattern matching and reduction in proof scripts. Apply them
on top of the compatibility changes above, before building. File paths remain relative to
the same pinned CompCert4Lean clone.

### `lake-manifest.json`

Change the manifest format version from `1.2.0` to `1.3.0`. Keep its empty dependency list
and other fields unchanged.

### `CompCert4Lean/Backend/Inliningspec.lean`

In `funenv_program_compat`, locate the `Internal f0` case that splits on
`should_inline cfg info id f0`. Before that split, introduce a local equality named
`expand`, proved by `rfl`, between `add_globdef cfg info fenv (id, Gfun (Internal f0))`
and the conditional that sets `id` to `f0` in `fenv` when `should_inline cfg info id f0`
is true, and otherwise removes `id` from `fenv`.

There are two local `hget'` proofs in these branches. Replace their simplification of
`add_globdef` with a rewrite backwards using `expand.trans (ite_eq_left hi)` in the
true branch, or `expand.trans (ite_eq_right hi)` in the false branch, followed by
`exact hget`. The remainder of both branches is unchanged.

### `CompCert4Lean/Backend/Tunneling.lean`

In `recordCondsTermination`, find the `Lcond` case containing the split named `hpeq`.
Remove the `unfold record_cond` immediately before the split. In both branches, include
`record_cond` alongside `hpeq` in the existing `simp` call.

### `CompCert4Lean/Backend/Tunnelingproof.lean`

Make three related changes:

1. In `record_conds_measure_termination`, make the same change as in
   `recordCondsTermination`: remove the preceding unfold and add `record_cond` to
   both branch simplifications.
2. In `record_cond_correct_aux`, remove the unfold before the `hpeq` split. In the
   `right` branch, the second component of the pair is proved by
   `simpa [record_cond, hpeq] using BMC`. Add `record_cond` to the `simp` call in the
   `left` branch.
3. In `gotos_measure_cond_step`, remove both the unfold of `record_cond_measure`
   and `record_cond` and the subsequent rewrite identifying `peqNode` with `peq`.
   In each branch of the `hpeq` split, add `record_cond_measure`, `record_cond`, and
   `show peqNode = peq from rfl` to the simplifier's list, keeping `hpeq` there. The
   `right` branch still closes by `simpa` using `BMC`; the `left` branch retains the
   rest of its proof.

### `CompCert4Lean/Backend/Unusedglobproof.lean`

In `ug_link_def_either`, replace the unfold of `link_def` and `link_vardef` at `hlink`
with `simp only` of those two definitions at the same hypothesis. Keep the following
simplification and case split.

### `CompCert4Lean/Cfrontend/Cop.lean`

In `cmp_inj_ptrs`, remove the initial unfold of `Val.cmplu_bool` and the following
`run_tac` block that searches for and unfolds `Values.boolOfSumbool`. Keep the split
`cases h : eq_block b1 b2 with`. In its `left he` branch, rewrite with `ite_eq_left he`,
then simplify only `Val.cmplu_bool` and `h`, then close by `rfl`. In its `right hn`
branch, use `ite_eq_right hn` followed by the same simplification and `rfl`.

### `CompCert4Lean/Lib/Floats.lean`

In `conversion_isNaN32_decode` and `conversion_isNaN64_decode`, remove `Binary.is_nan`
from the first `unfold` command. Keep the other two definitions in each command and
keep the following `change`. The three earlier changes for field extraction still apply.

### `CompCert4Lean/X86/NeedOp.lean`

In `needs_of_addressing_32_sound` and `needs_of_addressing_64_sound`, change the first
`unfold` at `heval` to `delta`. Keep its definition name and hypothesis unchanged.

### `CompCert4Lean/X86/SelectLongproof.lean`

In `eval_cmplu`, in the unsigned-integer case containing `Int64.cmpu c n1 n2`, replace
the two commands that unfold at `hv` and simplify `Option.map_some` there. First use
`change` at `hv` to state that `some (Val.of_bool (Int64.cmpu c n1 n2)) = some v`, then
use `injection hv with hv`. Keep the following rewrite and Boolean case split.

## Only for evaluating the compiler in the kernel

None of these changes a statement, and CompCert4Lean builds with or without them. They make the compiler's
well-founded recursions reducible by the kernel, so that CertiLean can evaluate the compilation of a program with
`decide`-style kernel computation.

### `CompCert4Lean/Backend/RTLgen.lean`

Delete the `termination_by` clause at the end of `transl_stmt` and the one at the end of `reserve_labels`. With the
clause, Lean compiles them by well-founded recursion, which the kernel doesn't reduce in practice. Both recursions are
structural, and without the clause Lean compiles them that way, so the kernel can unfold them.

### `CompCert4Lean/Foundation/KernelFix.lean` (new file)

Add this file. `kernelFix` is `WellFounded.fix` with up to `2 ^ 40` recursive calls on each path unrolled in front of
it, so the kernel can run a recursion of fewer steps without reducing the well-foundedness proof. `kernelFix_eq`
(a `csimp` lemma) says it is `WellFounded.fix`, so compiled code and every statement about the recursion are unchanged.

```lean
namespace CompCert4Lean.Foundation.Recursion

private def iterateStep {α : Sort u} (step : α → α) : Nat → α → α
  | 0 => step
  | depth + 1 => fun value => iterateStep step depth (iterateStep step depth value)

private theorem iterateStep_fixed {α : Sort u} (step : α → α) (value : α)
    (fixed : step value = value) (depth : Nat) : iterateStep step depth value = value := by
  induction depth with
  | zero => exact fixed
  | succ depth ih => simp only [iterateStep, ih]

/-- Unrolls up to `2 ^ 40` recursive calls on each path before using the original fixed point. -/
noncomputable def kernelFix {α : Sort u} {C : α → Sort v} {r : α → α → Prop}
    (wf : WellFounded r) (body : ∀ x, (∀ y, r y x → C y) → C x) : ∀ x, C x :=
  iterateStep (fun next x => body x (fun y _ => next y)) 40 (wf.fix body)

@[csimp] theorem kernelFix_eq : @kernelFix.{u, v} = @WellFounded.fix.{u, v} := by
  funext α C r wf body
  exact iterateStep_fixed _ (wf.fix body) (funext fun x => (wf.fix_eq body x).symm) 40

theorem kernelFix_unroll {α : Sort u} {C : α → Sort v} {r : α → α → Prop}
    (wf : WellFounded r) (body : ∀ x, (∀ y, r y x → C y) → C x) (x : α) :
    kernelFix wf body x = body x (fun y _ => kernelFix wf body y) := by
  rw [kernelFix_eq]
  exact wf.fix_eq body x

end CompCert4Lean.Foundation.Recursion
```

### `CompCert4Lean/Foundation/Recursion.lean`

Import `CompCert4Lean.Foundation.KernelFix`. In `Fix` (namespace `Init.Wf`), use
`_root_.CompCert4Lean.Foundation.Recursion.kernelFix` in place of `_root_.WellFounded.fix`, and in the proof of `Fix_eq`
use `_root_.CompCert4Lean.Foundation.Recursion.kernelFix_unroll` in place of `_root_.WellFounded.fix_eq`.

### `CompCert4Lean/Lib/Wfsimpl.lean`

In `Fixm`, replace the call of `Fix (R := fun y x : A => measure y < measure x) (measureWellFounded measure) F x` by
`CompCert4Lean.Foundation.Recursion.kernelFix (measureWellFounded measure) F x`. In `unroll_Fix` and `unroll_Fixm`,
apply `CompCert4Lean.Foundation.Recursion.kernelFix_unroll` in place of `_root_.WellFounded.fix_eq`, and in
`unroll_Fixm` unfold only `Fixm` (no longer `Fix`).

### `CompCert4Lean/Lib/UnionFind.lean`

Import `CompCert4Lean.Foundation.KernelFix`. In `repr`, use `CompCert4Lean.Foundation.Recursion.kernelFix` in place of
`WellFounded.fix`, and in `repr_unroll_calc` rewrite with `CompCert4Lean.Foundation.Recursion.kernelFix_unroll` in place
of `WellFounded.fix_eq`.

### `CompCert4Lean/Backend/Tunneling.lean`

In `recordCondsCore`, use `CompCert4Lean.Foundation.Recursion.kernelFix` in place of `WellFounded.fix`, and in
`recordCondsCore_equation` rewrite with `CompCert4Lean.Foundation.Recursion.kernelFix_unroll` in place of
`WellFounded.fix_eq`.

## Then build

In the clone, `lake build CompCert4Lean` builds the library. It takes a while (a bit under an hour on one core for
us). Then `lake build` in `packages/Asm/` builds CertiLean against it, as in [README.md](README.md).
