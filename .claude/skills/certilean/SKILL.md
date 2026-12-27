---
name: certilean
description: Use CertiLean to prove that the C code Lean's compiler emits for a Lean function matches Lean's own intermediate code (impure LCNF), and for some functions that it computes the definition, down to x86-64 assembly; and to extend what CertiLean covers in a general, reusable way. Load when asked to certify a Lean function or module (`certilean`, `lake exe certify`), to prove a decidable goal from certified code instead of `native_decide` (`certified_decide`), to find out why a function isn't certified, or to work on CertiLean itself (a roadmap item, a blocker class, a pinned rejection in `tests/`).
---

# CertiLean for coding agents

CertiLean answers one question per function: **does the C that Lean's compiler emits do what Lean's compiler says it
does?** Compiler IR → C: the C, read as CompCert Clight, matches the function's impure LCNF. Lean source → C: it computes the Lean
definition itself. The `packages/Asm/` package carries certified programs down to x86-64 assembly through CompCert4Lean.
Every theorem is checked by Lean's kernel. The library and plain `certified_decide` use only `propext`,
`Classical.choice` and `Quot.sound`. A proof by the opt-in `certified_decide +native` of the `Asm` package has one more
axiom, `<root>.native.observed`, about its own run.

The rules for changes are in [AGENTS.md](../../../AGENTS.md); read it first. This skill is the workflow.

## Set up (once)

```bash
lake build                       # the library and CertiLeanExamples (Lean 4.37.0 via elan, no Mathlib)
lake test                        # the regression tests
lake exe certify <Module>        # a verdict for every function of a module of this package
```

The package (`packages/Asm/`) also needs CompCert4Lean: [packages/Asm/README.md](../../../packages/Asm/README.md) and
[packages/Asm/PORTING.md](../../../packages/Asm/PORTING.md).

## Certify a function

In a module of this package (`tests/CertiLeanTest/...` is the usual place; running certify on a module of another
Lake package is still an open roadmap item):

```lean
import CertiLean

def addOne (x : UInt32) : UInt32 := x + 1

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addOne
```

The theorems land under `addOne.certified` (`refines` for compiler IR → C, `total` for Lean source → C when it gets there). For a
closed decidable goal, `by certified_decide` first looks for a proof in Lean (kernel evaluation, symbolic evaluation,
rewriting) and then for one from the certified C of `decide p`; `(share := 0)` skips the first part. For the C code
it tries Clight replay first when the root and a separate callee both allocate closures.
Otherwise it starts with the ordinary total-correctness routes. Replay checks the linked
program under a modeled runtime from the entry memory specified in both theorems.
See [decision procedures](../../../docs/COVERAGE.md#decision-procedures) for the precise scope.

**Reading a verdict.** `lake exe certify --json --blockers <Module>` gives every function a status, its `premises`
(assumptions about the entry state, such as `CountsReady entry`, that the claim still carries), its `level1Scope`
and `level3Scope`, and for a function it doesn't certify, a phase and a reason: `R` (record: no compiled code here,
`extern`, `implemented_by`), `S` (selection: the body is outside the supported fragment), `G` (residual: the checker
leaves a hole at a node), `V`, `K`, `I`, `A` and the others. Each blocker names its node (`dec x (not persistent)`,
`jump to ...`, a call) and a class (`rc`, `jp`, `externCall`, `closedRead`, `cases`, `closureApplication`, `pap`,
`selfCall`, `otherModuleCall`, ...). `--strict` exits with 1 when anything isn't certified.

## Extend CertiLean

1. **Pick by impact, not by function.** Run certify with `--blockers` on the modules you care about and count, over
   all their not-certified functions, which construct blocks most often, and which premises the certified ones
   still carry. Work on that construct or premise. A function counts only once every blocker it has is cleared, so
   one general piece usually certifies many functions at once. [docs/ROADMAP.md](../../../docs/ROADMAP.md) lists the
   open items with the test that says each is done.
2. **One general proof per construct, for every program.** A construct is covered when it has a node of the body
   validator, a framed step and a rule of the ownership checker
   (`tests/CertiLeanTest/Coverage/Inventory.lean` lists all 27 constructs of impure LCNF and what each still
   lacks). Never special-case one function, module or test: if your proof only works for the example, it isn't
   done.
3. **Reuse before you write.** Search `CertiLean/` for the lemma or definition you need before adding one. Where
   two copies would differ only in a type, a width or an example, write one declaration with that as a parameter.
   When you rename or replace a declaration, move every use to the new one and delete the old one: no aliases, no
   deprecated shims, no duplicate definitions or theorems.
4. **Tests that pin the result.** When a pinned rejection in `tests/` goes through, replace its expected error with
   the certified output in the same change. Add a test of the general statement (an `example` restating it), and a
   negative test where the construct must still be refused.
5. **Check, then hand over.** `lake build`, `lake test`, `lake env lean audit/Axioms.lean`, and the package build if
   you touched `packages/Asm/`. Report as [AGENTS.md](../../../AGENTS.md) says, with the counts your change moved: the
   functions certified, the premises discharged, and the inventory line of `Coverage/Inventory.lean`.

If you get stuck on a construct, leave the open goal, say what's missing in one paragraph, and open an issue. That's
far more useful than a weaker statement under the old name :)
