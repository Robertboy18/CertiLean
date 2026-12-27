# Instructions for coding agents

This file is for automated agents that work in this repository. [CONTRIBUTING.md](CONTRIBUTING.md) has the rules for
people, in more detail. One rule is stricter here: an agent leaves an existing statement and a trusted definition as they
are, also when they look wrong, and reports it. [docs/ROADMAP.md](docs/ROADMAP.md) has the open work, each item with the
check that says it's done. Agents that load skills get the workflow (certifying code, reading a verdict, extending coverage in a
general way) from [.claude/skills/certilean/SKILL.md](.claude/skills/certilean/SKILL.md).

## What this repository is

CertiLean proves, inside Lean's kernel, that the C code Lean 4.37's compiler emits for a function matches the
compiler's impure LCNF for it, in a Lean transcription of CompCert 3.18's Clight (compiler IR → C), and for some functions that
it computes the Lean definition (Lean source → C). `certilean f` records the impure LCNF, prints its C with an emitter
the kernel can run, checks that the text is Lean's, lowers it to Clight and adds the theorems under `f.certified`, or
fails with a phase and a reason. The separate [assembly package](packages/Asm/README.md) proves results about CompCert4Lean's x86-64
assembly model for supported closed runs. It requires an entry check, translation and a successful compilation
equation. A library certificate alone does not verify a binary.

## Commands

Run these from the repository root. The default build excludes tests. The audit imports test modules.

```bash
lake build                                 # the library and CertiLeanExamples
lake test                                  # the regression tests
lake env lean audit/Axioms.lean             # the axiom audit after lake test
lake exe certify --json --blockers <Module>  # verdicts, reasons and blocker classes for a module
```

The package builds in `packages/Asm/` with `lake build`, against a CompCert4Lean clone set up as
[packages/Asm/README.md](packages/Asm/README.md) says. Building takes a while; run the smallest target that covers your
change, then the full checks before you hand over.

## Rules

- No `sorry`, `admit`, `native_decide` or new `axiom`. Every declaration may depend only on `propext`,
  `Classical.choice` and `Quot.sound`; check new theorems with `#assert_axioms`. The library and plain
  `certified_decide` use at most these three; a proof by the opt-in `certified_decide +native` of the `Asm` package
  also depends on the one axiom of its run, `<root>.native.observed` ([docs/TRUST.md](docs/TRUST.md)).
- Never change, weaken or delete an existing theorem statement or a definition listed in
  [docs/TRUST.md](docs/TRUST.md) (the impure LCNF and runtime semantics, the CompCert 3.18 transcription). If one looks
  wrong, say so in your report and leave it as it is.
- Never make a proof go through by assuming its conclusion, by adding a premise that the statement didn't have, or by
  proving a weaker statement under the old name. If a proof doesn't go through, leave the open goal and report it.
- A new library module that no other module imports goes into `CertiLean.lean`, so the audit sees it. A renamed or
  deleted declaration that `audit/Axioms.lean` lists is updated there.
- Keep tests' pinned outputs unchanged except when a pinned rejection becomes a success. In that case, replace
  the expected error with the certified output.
- Don't add CompCert or CompCert4Lean code to the repository. Keep a change's files under their current licenses
  ([NOTICE](NOTICE)).

## Reporting

When you hand over, say which roadmap item you worked on, which commands you ran and what they printed (the
`#assert_axioms` lines and the certify verdicts), which statements you added, and anything you left open.
