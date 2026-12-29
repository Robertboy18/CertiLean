# Contributing

Thanks for helping! [docs/ROADMAP.md](docs/ROADMAP.md) lists the open work, with a check for each item and a list of
good first tasks. This file says how to build and test, and the rules every contribution keeps.

Record reproducible issues and their regression checks in the [issue log](docs/ISSUES.md).
For changes to compiler or Lake specifications, run `lake env lean audit/Compiler.lean` and `lake env lean audit/Toolchain.lean`
and review [what each theorem requires](docs/TOOLCHAIN.md).

## Building and checking

You need [elan](https://github.com/leanprover/elan), which installs the toolchain in `lean-toolchain` (Lean 4.37.0).
The library has no dependencies (no Mathlib).

```bash
lake build                       # the library and CertiLeanExamples
lake test                        # the regression tests (CertiLeanTest)
lake env lean audit/Axioms.lean  # the axiom audit, after lake build CertiLean CertiLeanTest
lake exe certify <Module>        # a verdict and the theorems for each function of <Module>
```

The library and `MetaAsm` enable Lake's local artifact cache and keep the usual
`.lake/build` paths available. Keep the build directory between runs. Worktrees on
the same toolchain can reuse cached artifacts. For jobs with temporary home directories,
set `LAKE_CACHE_DIR` to a persistent private directory shared by your jobs.

`lake exe certify --json --blockers <Module>` prints the report as JSON, with a blocker class for each node of a
function it doesn't certify. With `--strict` it exits with 1 when a function isn't certified or the trust policy names
anything beyond the three standard axioms. Use `--allow-axiom <name>` to allow a specific extra axiom
for that run.

Run the core checks locally and list the results in your pull request. The script checks
import layers, Python tools, the library, examples, command, tests, axiom audits and
toolchain proofs. It also lists duplicates and possible unused declarations.

```bash
bash scripts/check.sh
```

Pass a separate built checkout of the base revision to check declaration types and
generated claims as well. Include the tests in both builds.

```bash
bash scripts/check.sh ../base
```

To isolate a failure, run `python3 scripts/layers.py`, `python3 scripts/dups.py` or
`python3 -m unittest discover -s audit/corpus`. [The statement check](scripts/statements.py)
uses declarations exported by [Statements.lean](scripts/Statements.lean).
[Lost.lean](scripts/Lost.lean) compares the generated proofs in the tests and examples.
A build can succeed even if the checker failed to generate a proof.

Use `module` for new library files. Group public and private imports separately and put the module
docstring above the section. Use `import all` on the defining module when a proof needs a hidden
reduction. Keep helpers private. A public definition may use `@[no_expose]` to hide its body.
In a client with a module header, use `import all CertiLean` for `certilean` and
`public import CertiLean` to re-export the library. A plain file can use `import CertiLean`.
See the [HTTP example](CertiLeanExamples/Retry.lean).

The script lists each theorem that only one of the builds has, and exits with 1 when one is lost.

The core library in `CertiLean/` builds with Lean alone. Each optional integration has its own
Lake project in `packages/` so contributors can build just the dependencies they need.

| To check | Build instructions |
| --- | --- |
| CompCert4Lean assembly proofs | [Asm](packages/Asm/README.md) and [porting notes](packages/Asm/PORTING.md) |
| Meta’s Lean CompCert bridge | [MetaAsm](packages/MetaAsm/README.md) |
| Float and Float32 against FloatLib, hardware and assembly models | [Float](packages/Float/README.md#reproduce) |

For a change to `certified_decide`, run `lake build CertiLean.Tactic.Decide` and then the
relevant module, for example `lake build CertiLeanTest.Decide.LiteralRoots`. The full suite is a
separate target. It runs with `lake test`. Keep concrete checks under `tests/` so that
they do not run when someone builds the library.

## Writing a test

A test is a Lean file under `tests/CertiLeanTest`, with the license header and a module docstring that lists its
cases; the lakefile picks up new files by itself. `tests/CertiLeanTest/Certify/Calls.lean` shows the pattern: a
`def`, then

```lean
/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addOne
```

then usually an `example` that restates the theorem in full, so the statement itself is pinned. A rejection is tested
by its expected `/-- error: certilean: <phase>: <reason> -/`. When your work makes a pinned rejection go
through, replace the expected error with the certified output in the same commit.

When a test needs both a verdict and the generated theorems, import
`CertiLeanTest.Certify.Verdict` and use `certilean? f`. It reports the axiom check and the
verdict from one certification. Use `verdictOf` inside `CertiLeanTest.Certify` only
for a probe that should discard its declarations.

## Rules

- **Axioms.** Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit`,
  `native_decide` or new `axiom`: `#assert_axioms` and the audit fail on anything else, and a test that declares an
  axiom on purpose (to check that certify catches it) says so in its docstring. The library and plain
  `certified_decide` use at most these three; a proof by the opt-in `certified_decide +native` of the `Asm` package
  also depends on the one axiom of its run, `<root>.native.observed` ([docs/TRUST.md](docs/TRUST.md)).
- **The audit sees what `CertiLean.lean` imports.** A new library module that no other library module imports goes
  into `CertiLean.lean`. `audit/Axioms.lean` also checks a list of named declarations; if you rename or delete one,
  update the list.
- **Never weaken a statement to make a proof go through.** Don't change, weaken or delete an existing theorem's
  statement, a test's pinned output or a specification without saying so, and why, in the pull request.
- **Trusted definitions.** The semantics of impure LCNF and of Lean's runtime, the transcription of CompCert 3.18 in
  `CertiLean/CompCert/V318` and the other items of [docs/TRUST.md](docs/TRUST.md) are trusted, so a change to them
  needs its reason. A change to the transcription cites the CompCert 3.18 definition it follows.
- **No new CompCert or CompCert4Lean code in the repository.** The package uses CompCert4Lean as an outside dependency.
  The two files of the package that adapt its code ([NOTICE](NOTICE)) are the exceptions, under CompCert's license.

## Licenses

A contribution is under the license of the files it changes. The library, the tests, certify and the assembly package
are Apache-2.0. The files of `CertiLean/CompCert/V318` that transcribe CompCert's dual-licensed definitions are
LGPL-3.0-or-later. `packages/Asm/CertiLeanAsm/ClightAsm.lean` and `packages/Asm/CertiLeanAsm/Entry/Switch.lean` adapt
CompCert4Lean code under CompCert's INRIA Non-Commercial License Agreement and are under it too. [NOTICE](NOTICE)
lists the files under each.

## Coding agents

Agents are welcome, and most of this repository was written with them. Point yours at the
[CertiLean skill](.agents/skills/certilean/SKILL.md) and an item of the roadmap. You're responsible for what you submit: run the checks above yourself, and say in the pull request
what the agent did and what you checked.
