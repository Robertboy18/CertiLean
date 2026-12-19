# Check exported `certified_decide` proofs

The [challenge](Challenge.lean) imports only Lean's prelude. The
[solution](../../tests/CertiLeanTest/Decide/Kernel.lean) uses plain `certified_decide`.
Its `all_fact` proof depends on the checked Clight replay equation. The other two
goals cover natural arithmetic and machine words.

Generate the exports at the repository root on a machine where you trust the checkout.

```sh
bash audit/comparator/export.sh
```

Use Lean 4.37.0 on Linux with Bubblewrap supporting `--clearenv`. Run this inside
`.lake/comparator`, or copy the two NDJSON files and the [config](comparator.json)
to a separate checker running the same toolchain.

```sh
lake comparator --config comparator.json \
  --challenge-from-export challenge.ndjson \
  --solution-from-export solution.ndjson --paranoid --json
```

Check for `"judgement": "accepted"` and `"sandboxed": true`. The statement comparison
and axiom check must succeed. On Lean 4.37.0 all six entries in `kernel_reports`
succeeded for these exports, covering Lean default, Lean paranoid, lean4lean,
nanoda, con-leche and con-ron. Removing `Classical.choice` from the config made
the axiom check fail, as expected.

This checks the supplied exports. The checker trusts the challenge and configuration.
Build those independently when judging a third-party solution. Comparator skips both
source builds in this mode. It does not establish that compiling untrusted Lean code is safe.
