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
  --solution-from-export solution.ndjson --json
```

Check for `"judgement": "accepted"` and `"sandboxed": true`. The statement comparison,
axiom check and Lean default kernel must all succeed. Removing `Classical.choice` from
the config should make the axiom check fail.

This checks the supplied exports. The checker trusts the challenge and configuration.
Build those independently when judging a third-party solution. Comparator skips both
source builds in this mode. It does not establish that compiling untrusted Lean code is safe.
