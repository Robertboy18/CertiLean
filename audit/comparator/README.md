# Can I replace `native_decide`?

Keep the definitions and the proposition. Change the tactic. For example, the
[balanced tree test](https://github.com/sharmaeklavya2/lean-projects/blob/e899638e23fe4aeb21840ce02b5aaef2410ee288/BinTree/Build.lean#L29) asks for the height of the tree built from seven keys.

```lean
example : (BinTree.build [1, 2, 3, 4, 5, 6, 7]).height = 3 := by
  certified_decide
```

On Lean 4.37.0, all six checkers accepted [all **122 proofs**](results.json) by
`certified_decide`, in 23 exports, and all 122 by `certified_decide +fast`. The proofs by `+fast` stay
entirely in Lean. The run used code hash `352158feb75ebb4b`.
Compare it with `python3 audit/decide/native/run.py code` in your checkout.

## Try it

From the repository root, run the following on Linux with Lean 4.37.0 and
Bubblewrap supporting `--clearenv`.

```sh
bash audit/comparator/export.sh tree
cd .lake/comparator/tree/default
lake comparator --config comparator.json \
  --challenge-from-export challenge.ndjson \
  --solution-from-export solution.ndjson --paranoid --json
```

For the Lean-only proof, run `bash audit/comparator/export.sh tree +fast`
from the repository root and check the exports in `.lake/comparator/tree/fast`.
List the tasks with `bash audit/comparator/export.sh --list`.

| Task | Original use | Goals |
| --- | --- | ---: |
| `tree` | [Height of a balanced binary tree](https://github.com/sharmaeklavya2/lean-projects/blob/e899638e23fe4aeb21840ce02b5aaef2410ee288/BinTree/Build.lean#L29) | 1 |
| `gcd` | [Least common multiple of the numbers through ten](https://github.com/cirosantilli/project-euler-solutions/blob/aee1926b83a96fc993a2f35b3488d5b7cbdef496/ProjectEulerSolutions/P5.lean#L19) | 1 |
| `multiples` | [Sum of multiples and agreement with a closed formula](https://github.com/O6lvl4/lean-lang-sandbox/blob/20be2fd61bb8d734b788cd0ddb8140c3f7c16d4e/LeanLangSandbox/ProjectEuler1.lean#L43) | 2 |
| `triples` | [Reject a sequence that fails the two-coordinate order](https://github.com/arr-research/arr-research.github.io/blob/17b32c8158f56c50292d57a7a2aed45ca90099b0/papers/2026/10/2H/ARR-2026-2HHHW35HE98QVA5B/supplement/lean/Gowers.lean#L25) | 1 |
| `ack` | [Evaluate a nested recursive call to Ackermann](https://github.com/Brahmastra-Labs/logicaffeine/blob/29044109e0406e7fbcae486a645d0313e25ed6f5/crates/logicaffeine_tests/tests/fixtures/lean_conformance/cases/t11_adversarial/T11-005_normalize_fuel_exhaustion.lean#L127) | 1 |

These are standalone excerpts. [The larger benchmark](../decide/native/results.md)
measures the tactic in the files of the original projects.

The other tasks group the [Lean test goals](../decide/README.md) by file, up to
eight per export. Try `11773-0` for array and byte array folds. This suite includes
the 116 proved goals. It leaves the eight unresolved JSON goals in the benchmark.

## What the check establishes

[The generator](tasks.py) downloads the selected definitions from the
[pinned commits](../decide/native/sources.json), checks the file hashes and
caches the files under `.lake/comparator/sources`. The Lean test goals come
from the local corpus. You can inspect both generated Lean files before checking
the exports.

* The challenge uses [independent proofs](Reference.lean) with only `Std`.
  For machine words it checks both widths allowed by Lean.
* The solution uses the same definitions and propositions with
  `certified_decide` or `certified_decide +fast`. The original native proofs
  are absent from both modules.
* Comparator compares the theorem statements and their dependencies, checks
  the axiom policy and sends the solution to the kernels. A successful check
  establishes a Lean proof of the proposition. Only a compiled proof also
  contains a certificate about the emitted C.

Look for `"judgement": "accepted"`, `"sandboxed": true`, and success for
`compare_statements`, `check_axioms` and all six `kernel_reports`. The permitted
axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Reproduce the comparison

Run this from the repository root. Each task has one independent challenge,
which can also be checked with `lake check`.

Start with `tree` for a quick check.

```bash
set -euo pipefail
tasks=$(bash audit/comparator/export.sh --list)
for task in $tasks; do
  for mode in default fast; do
    args=("$task")
    if [[ $mode == fast ]]; then args+=(+fast); fi
    bash audit/comparator/export.sh "${args[@]}"
    (
      cd ".lake/comparator/$task/$mode"
      if [[ $mode == default ]]; then
        lake check --from-export challenge.ndjson --json > reference.json
      else
        cmp ../default/Challenge.lean Challenge.lean
        cmp ../default/comparator.json comparator.json
      fi
      lake comparator --config comparator.json --challenge-from-export challenge.ndjson \
        --solution-from-export solution.ndjson --paranoid --json > checked.json
    )
  done
done
```

Two controls caught mistakes in the `triples` task. Removing `propext` from
the permitted axioms rejected the proof. Changing `good 3` to `good 4` in the
challenge and exporting it again rejected the unchanged solution, even though
both statements are true.

## Three proofs from C

The [challenge](Challenge.lean) imports only Lean's prelude. The
[solution](../../tests/CertiLeanTest/Decide/Kernel.lean) uses `certified_decide` with
`certified.kernelShare 0`, so that its proofs are from certified C code.
Its `all_fact` proof depends on the checked Clight replay equation. The other two
goals cover natural arithmetic and machine words.

Generate the exports at the repository root on a machine where you trust the checkout.

```sh
bash audit/comparator/export.sh
```

Run the same Comparator command in `.lake/comparator`. You can also copy the
two NDJSON files and [config](comparator.json) to a separate checker using the
same toolchain.

For a quick recheck of the solution alone, run
`lake check --from-export solution.ndjson --json` in the export directory.
This skips the build and checks the export with Lean's default kernel and standard
axiom policy. Use Comparator above to match the challenge statements too.
Both commands use an existing export, so regenerate it after changing the proofs.
Adding `--paranoid` runs the bundled external checkers as well as Lean.

Check for `"judgement": "accepted"` and `"sandboxed": true`. The statement comparison
and axiom check must succeed. On Lean 4.37.0 all six entries in `kernel_reports`
succeeded for these exports, covering Lean default, Lean paranoid, lean4lean,
nanoda, con-leche and con-ron. Removing `Classical.choice` from the config made
the axiom check fail, as expected.

This checks the supplied exports. The checker trusts the challenge and configuration.
Build those independently when judging a third-party solution. Comparator skips both
source builds in this mode. It does not establish that compiling untrusted Lean code is safe.

## Checking a compiler theorem

This separate check covers `addOne` for every `UInt32` input. It uses the portable export
because the bundled `con-leche` reader on the tested installation expects version 2
of the `.olean` format and Lean 4.37 wrote version 4.

```bash
lake build CertiLeanTest.Certify.Calls
lake env leanexport CertiLeanTest.Certify.Calls -- \
  CertiLeanTest.Certify.Calls.addOne.certified.total > .lake/addOne.ndjson
lake env con-leche --verified --jobs=6 .lake/addOne.ndjson
```

On revision `460f4d0540`, one export took 85.38 seconds. The verified checker
accepted 14,329 declarations in 3.26 seconds with six workers. These wall times
measure export and independent checking after the compiler proof was built.
