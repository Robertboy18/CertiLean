# Comparing three tactics on public Lean goals

`native_decide`, `certified_decide` and `certified_decide +fast` each proved all 45 sampled public goals in nine projects on Lean 4.37.0 at [17e17baa96](https://github.com/Robertboy18/CertiLean/commit/17e17baa96112d2e29db2e6f5432a1d71f77a5bb). The sample includes 25 goals held out from tactic development. The table shows proofs accepted and median elapsed milliseconds for the tactic and the final kernel check. Imports and process startup are outside the timed interval.

| Project | Native | Certified | +fast | Native ms | Certified ms | +fast ms |
|---|---:|---:|---:|---:|---:|---:|
| [leanprover/lean4](https://github.com/leanprover/lean4) | 25/25 | 25/25 | 25/25 | 8.42 | 149.64 | 120.48 |
| [arr-research/arr-research.github.io](https://github.com/arr-research/arr-research.github.io) | 6/6 | 6/6 | 6/6 | 8.48 | 42.49 | 46.04 |
| [Brahmastra-Labs/logicaffeine](https://github.com/Brahmastra-Labs/logicaffeine) | 3/3 | 3/3 | 3/3 | 8.64 | 100.85 | 96.61 |
| [V-Sekai-fire/interactor-drape-guest](https://github.com/V-Sekai-fire/interactor-drape-guest) | 3/3 | 3/3 | 3/3 | 7.74 | 150.17 | 146.22 |
| [V-Sekai/TOOL_cloth_dynamics](https://github.com/V-Sekai/TOOL_cloth_dynamics) | 3/3 | 3/3 | 3/3 | 8.17 | 124.65 | 126.29 |
| [O6lvl4/lean-lang-sandbox](https://github.com/O6lvl4/lean-lang-sandbox) | 2/2 | 2/2 | 2/2 | 8.06 | 69.14 | 65.92 |
| [ChurilovMaksim/BGS](https://github.com/ChurilovMaksim/BGS) | 1/1 | 1/1 | 1/1 | 11.96 | 108.52 | 109.08 |
| [guoshaoyang-pku/lean-poincare](https://github.com/guoshaoyang-pku/lean-poincare) | 1/1 | 1/1 | 1/1 | 8.77 | 24.37 | 24.08 |
| [plasma-ai/erdos](https://github.com/plasma-ai/erdos) | 1/1 | 1/1 | 1/1 | 8.88 | 23.05 | 23.86 |
| **All public** | 45/45 | 45/45 | 45/45 | 8.38 | 107.81 | 104.12 |
| Held-out subset | 25/25 | 25/25 | 25/25 | 8.38 | 109.02 | 105.83 |
| Lean controls | 12/12 | 12/12 | 12/12 | 10.77 | 130.59 | 128.64 |
| Excluded JSON controls | 8/8 | 0/8 | 0/8 | 12.83 | — | — |

The certified proofs used only axioms from Lean’s standard set of `propext`, `Classical.choice` and `Quot.sound`. Stock `native_decide` used one fresh axiom per target. Across the public goals and 12 eligible controls, each certified mode used direct checking 35 times, symbolic evaluation 18 times and rewriting 4 times. No success used C or assembly.

The eight excluded controls exercise partial definitions. Six stop at `Lean.Json.Parser.anyCore` and two at `Std.Format.be`. Both certified modes lack a proved equation to continue.

Across the 45 public goals, the median of the certified-to-native time ratios was 12.59.
The final theorem check took a median of 0.327 ms for `certified_decide`.
This measures only the last check. Kernel reduction can also happen inside the tactic.
Of those proofs, 29 used direct evaluation, 14 used symbolic evaluation and two used rewriting.

## Sample and timing

The public sample takes one eligible goal per file in benchmark order, with imports from Init, Std or Lean. It takes 12 Lean files and one file each from eight other projects. It adds all 25 eligible held-out goals in these files. The goals share source files with development examples. The controls are two eligible goals per file ordered by the SHA-256 of their IDs, plus all eight excluded controls. The full benchmark includes 350 public goals and 124 controls, including projects with other dependencies.

Each method runs in a fresh Lean process under the same file options. We discard one warm-up per method in each sample and rotate the order of methods. We use three trials per development goal and eligible control, one per held-out goal and excluded control. The table takes a median for each goal first. The measured CertiLean code hash is `7e5c9459cca4dfa0`, printed by `python3 audit/decide/native/run.py code`.

[Per-goal measurements](goals.csv) include source links fixed to upstream commits. Public IDs match `audit/decide/native/corpus.json`. Remove the `controls/` prefix to find controls in `audit/decide/corpus.json`. Times use microseconds. The `_us` columns cover tactic and check together. The `_check_us` columns isolate theorem submission. Kernel computation requested by a tactic counts toward tactic time. The `_cpu_us` columns take the larger of thread CPU time and process CPU time in 10 ms ticks. Failed proofs have blank times.
