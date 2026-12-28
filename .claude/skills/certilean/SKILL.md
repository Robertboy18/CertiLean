---
name: certilean
description: Certify a Lean function or Lake module with CertiLean, inspect the generated C proof and its assumptions, or explain a blocker. Use for certilean, lake exe certify, certified_decide, or extending CertiLean's coverage.
---

# Certify Lean code

Start with the user's actual definition and fully qualified name. Preserve its body, input domain and imports. A successful check on a copy, a simplified function or one input does not certify the original.

## In a Lean project

1. Read the project's instructions, `lean-toolchain`, Lake file and manifest. Reuse a pinned CertiLean dependency. This revision uses Lean 4.37.0. If the toolchains differ, report the mismatch before attempting a migration.
2. If adding CertiLean is in scope and it is absent, add one dependency to the existing Lake file. For `lakefile.toml` use

   ```toml
   [[require]]
   name = "certiLean"
   git = "https://github.com/Robertboy18/CertiLean.git"
   rev = "main"
   ```

   For `lakefile.lean` use `require certiLean from git "https://github.com/Robertboy18/CertiLean.git" @ "main"`. Run `lake update certiLean` only for a new dependency. Keep the resolved revision in the manifest.
3. For a function such as `Shop.advance` defined in `Shop.lean`, run `lake build Shop @certiLean/CertiLean` from the project root. Create a fresh check file outside the project's library targets, for example `CheckShop.lean` at the root. Substitute the actual module and function.

   ```lean
   import CertiLean
   import Shop

   #certilean Shop.advance
   ```

4. Run `lake env lean CheckShop.lean`. For a definition in the current file, place `import CertiLean` with its imports and `certilean` after the definition. For imported code the recording needs matching source and compiled artifacts. Rebuild stale modules. Preserve any refusal and its exact diagnostic.

## Read the result

Read the single message in Infoview or the terminal. Quote the actual theorem names. Hover for the types or inspect the returned declarations in Lean when necessary. Never infer a theorem name from a successful exit code.

- Level 1 · Optimized Lean → C means the modeled C can match each terminating run of the optimized function under the theorem's conditions. This starts after optimization.
- A computation or return theorem describes values at the indicated call boundary. Check its hypotheses.
- Level 2 · Lean source → C requires a total correctness theorem. A direct proof can skip a separate Level 1 theorem. State its input domain, runtime and memory conditions. Keep it separate from any proof that the Lean algorithm meets a specification.
- Level 3 · Assembly requires a separate entry, translation and compilation proof. No binary guarantee follows from the command.

For a whole module, run `lake exe certify --json --blockers Shop` in the package root. The checker searches the working directory, `tests/` and the toolchain sources. Match each requested name in `functions`. Inspect `status`, `reported`, `theorems`, `total`, `premises`, `assumptions`, `axioms` and any blockers. Flag missing names. The JSON field `level3Scope` describes the **source-to-C** total theorem, not assembly.

Return the exact command, checked revision, function names, guarantees, conditions and axioms. For failures include the phase, reason and all reported blockers. Distinguish an unattempted check from a rejection. Keep the original statement. Never close a gap with a new axiom, `sorry`, `native_decide` or extra trust. The normal audit allows only `propext`, `Classical.choice` and `Quot.sound`.

## Closed decisions

Use `by certified_decide` on the original goal. It can finish in Lean before checking compiled code. For a proof through the C model use `by certified_decide (share := 0)`. Keep the proof and inspect its axioms. Avoid the optional native execution mode, which trusts an observed result.

## Extend CertiLean

Only when working in the CertiLean repository, read [CONTRIBUTING.md](../../../CONTRIBUTING.md) first.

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
   you touched `packages/Asm/`. Report as [CONTRIBUTING.md](../../../CONTRIBUTING.md) says, with the counts your change moved: the
   functions certified, the premises discharged, and the inventory line of `Coverage/Inventory.lean`.

If you get stuck on a construct, leave the open goal, say what's missing in one paragraph, and suggest a minimal reproducer. That's
far more useful than a weaker statement under the old name :)
