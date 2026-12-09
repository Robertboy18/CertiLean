# Contributing

Thanks for helping! [docs/ROADMAP.md](docs/ROADMAP.md) lists the open work, with a check for each item and a list of
good first tasks. This file says how to build and test, and the rules every contribution keeps.
[AGENTS.md](AGENTS.md) has the same rules as a checklist for coding agents, which are very welcome here.

## Building and checking

You need [elan](https://github.com/leanprover/elan), which installs the toolchain in `lean-toolchain` (Lean 4.35.0).
The library has no dependencies (no Mathlib).

```bash
lake build                       # the library
lake test                        # the regression tests (LeanCodegenTest)
lake env lean audit/Axioms.lean  # the axiom audit, after lake build LeanCodegen LeanCodegenTest
lake exe certify <Module>        # a verdict and the theorems for each function of <Module>
```

`lake exe certify --json --blockers <Module>` prints the report as JSON, with a blocker class for each node of a
function it doesn't certify. With `--strict` it exits with 1 when a function isn't certified or the trust policy names
anything beyond the three axioms. There's no CI: run these locally before you open a pull request, and say in the pull
request which ones you ran.

The CertiLean package (`CertiLean/`) builds on its own, against this library and a copy of CompCert4Lean from its
authors ([CertiLean/README.md](CertiLean/README.md), [CertiLean/PORTING.md](CertiLean/PORTING.md)).

## Writing a test

A test is a Lean file under `tests/LeanCodegenTest`, with the license header and a module docstring that lists its
cases; the lakefile picks up new files by itself. `tests/LeanCodegenTest/Codegen/Calls.lean` shows the pattern: a
`def`, then

```lean
/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen addOne
```

then usually an `example` that restates the theorem in full, so the statement itself is pinned. A rejection is tested
by its expected `/-- error: certify_codegen: <phase>: <reason> -/`. When your work makes a pinned rejection go
through, replace the expected error with the certified output in the same commit.

## Rules

- **Axioms.** Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit`,
  `native_decide` or new `axiom`: `#assert_axioms` and the audit fail on anything else, and a test that declares an
  axiom on purpose (to check that certify catches it) says so in its docstring.
- **The audit sees what `LeanCodegen.lean` imports.** A new library module that no other library module imports goes
  into `LeanCodegen.lean`. `audit/Axioms.lean` also checks a list of named declarations; if you rename or delete one,
  update the list.
- **Never weaken a statement to make a proof go through.** Don't change, weaken or delete an existing theorem's
  statement, a test's pinned output or a specification without saying so, and why, in the pull request.
- **Trusted definitions.** The semantics of impure LCNF and of Lean's runtime, the transcription of CompCert 3.18 in
  `LeanCodegen/CompCert/V318` and the other items of [docs/TRUST.md](docs/TRUST.md) are trusted, so a change to them
  needs its reason. A change to the transcription cites the CompCert 3.18 definition it follows.
- **No new CompCert or CompCert4Lean code in the repository.** The package uses CompCert4Lean as an outside dependency.
  The two files of the package that adapt its code ([NOTICE](NOTICE)) are the exceptions, under CompCert's license.

## Licenses

A contribution is under the license of the files it changes. The library, the tests, certify and the CertiLean package
are Apache-2.0. The files of `LeanCodegen/CompCert/V318` that transcribe CompCert's dual-licensed definitions are
LGPL-3.0-or-later. `CertiLean/CertiLean/ClightAsm.lean` and `CertiLean/CertiLean/Entry/Switch.lean` adapt
CompCert4Lean code under CompCert's INRIA Non-Commercial License Agreement and are under it too. [NOTICE](NOTICE)
lists the files under each.

## Coding agents

Agents are welcome, and most of this repository was written with them. Point yours at [AGENTS.md](AGENTS.md) and at an
item of the roadmap. You're responsible for what you submit: run the checks above yourself, and say in the pull request
what the agent did and what you checked.
