# Roadmap

Most of CertiLean is still open, and there's far more of it than one person can do. So here is the work that's left,
in four tracks, written so that you (or your coding agent) can pick something up. Every item says what exists, what's
left, and how you know it's done: a theorem that would build, a premise that would disappear from a statement, or a
test whose pinned rejection would turn into a certified verdict. If you're new, start with
[the good first tasks](#good-first-tasks). [AGENTS.md](../AGENTS.md) has the rules for coding agents, and
[CONTRIBUTING.md](../CONTRIBUTING.md) the same rules for people.

Items marked **in progress** are ones we're working on right now. Help is welcome there too, but please open an issue
first, so that nobody does the same proof twice.

## Track 1: no hypothesis left in the headline theorem

`CertiLean.headline` ([CertiLean/CertiLean/Headline.lean](../CertiLean/CertiLean/Headline.lean)) takes the Clight
program of a checked entry down to x86-64 assembly through CompCert4Lean's correctness theorem. It has one hypothesis,
H1 (`ClightAgrees`, in [Hypotheses.lean](../CertiLean/CertiLean/Hypotheses.lean)): the CompCert4Lean Clight program our
translation gives runs the way our Clight program does. Everything below Clight is already proved
(`ClightAsm.transf_clight_program_correct` composes CompCert4Lean's passes, and Asm's determinacy gives uniqueness).

Of H1, these parts are proved for every checked program: machine words of every width with every integer operation
of Clight, values, casts, truth values and all the unary and binary operators (pointer cases included, the float cases
given `FloatOps` below), the composite environment, the memory relation for loads, stores, allocation and freeing, and
expression evaluation. H1 itself is proved for one program, `int main(void) { return 42; }`
([Answer.lean](../CertiLean/CertiLean/Answer.lean)).

What's left, in the order the pieces depend on each other:

1. **`FloatOps`, the 25 floating-point equalities** (in progress). `CertiLean.Cast.FloatOps`
   ([Cast.lean](../CertiLean/CertiLean/Cast.lean)) is a structure of 25 equalities between our floating-point
   operations and CompCert4Lean's: the integer conversions, truth values, negation and absolute value, the four
   arithmetic operations at each width, the comparisons, and the single/double conversions with their NaN payloads.
   The fields are independent, so the work splits field by field. *Done when* a term of type `CertiLean.Cast.FloatOps`
   builds with only the three axioms.
2. **`malloc` and `free` as external calls.** If `State.malloc` (or `State.mallocFree`) succeeds at agreeing memories,
   CompCert4Lean's `EF_malloc` (or `EF_free`) succeeds with the empty trace, at memories that still agree. They should
   follow from `Memory.alloc` with `Memory.store`, and from `Memory.load` with `Memory.free`, which is how ours are
   built. H1 doesn't need them at the `closed` interface it's stated for, but item 9 does. *Done when* both theorems
   build in the package.
3. **The global environment and the initial memory** (in progress). Symbol lookup and function lookup agree through
   `Translate`, and *done when*
   `Global.initialMemory p.input = some mem → ∃ m0, Genv.init_mem (Ctypes.program_of_program q) = some m0 ∧ Memory.Agrees mem m0`
   builds for every checked program `p` with `Translate.program p.input = .OK q`, together with the initial state.
4. **`switch`, case selection and call arguments.** `Cop.sem_switch_arg` against our `switchArgument`,
   `select_switch` and `seq_of_labeled_statement` against `Translate`, and a forward `eval_exprlist` from
   `eval_expr_val`. *Done when* the three theorems build.
5. **Assignment to a location** (in progress). A forward theorem from our `assignLocation` to CompCert4Lean's
   `assign_loc`, at agreeing memories and composite environments. *Done when* it builds and covers the by-value,
   by-copy and bitfield cases.
6. **Function entry and freeing the locals.** CompCert4Lean's `function_entry1` from our `FunctionEntry1`, and a lemma
   that `Mem.free_list` on two orders of the same ranges gives memories that agree. *Done when* both build.
7. **The step simulation** (in progress). A match relation between our states and continuations and CompCert4Lean's,
   and a CompCert4Lean step for each of the 27 constructors of our `Step`, up to termination. *Done when*
   `Cast.FloatOps → ∀ program : CheckedProgram, ClightAgrees program` builds with only the three axioms.
8. **H1 for every checked program.** Items 1 and 7 together. *Done when* `CertiLean.headline` has no `Hypotheses`
   argument and `#print axioms CertiLean.headline` still lists only `propext`, `Classical.choice` and `Quot.sound`.

Each open piece except `FloatOps` has a counterpart in the Rocq route, proved for its imported copy of our model on
stated fragments (`audit/bridge/rocq`: `Access.v` for `malloc` and `free`, `Layout.v` for `assign_loc` and single
steps, `Initial.v` for the initial state). Those proofs are good blueprints.

Around the theorem:

9. **Beyond the closed runtime.** A `headline` at a runtime interface that has external calls, starting with `malloc`
   and `free`, so it applies to an entry that allocates a Lean object.
10. **Beyond `int(void)` wrappers.** A statement about the assembly of a call of one certified function at every
    argument value. It needs a call-level counterpart of the whole-program composition.
11. **A headline from a run statement.** A variant of `headline` that takes the run statement
    (`EndToEnd.RunsToFinal`) in place of the entry check, with `headline` proved from it. Then a level (3) theorem
    reaches assembly for every argument value it covers.
12. **An instance with no hypothesis.** `headline` at one certified entry (the `answer` row, say), with H1 proved
    there, so the theorem about that entry's assembly has no `Hypotheses` argument.
13. **A compile equation in the kernel.** `transf_clight_program … q = .OK tp` for one concrete program, by evaluating
    CompCert4Lean's compiler at concrete configuration and oracle values. With `asm_behaves_iff` that's a statement
    about the assembly of one program with no premise at all.

Building the package needs CompCert4Lean from its authors; [CertiLean/README.md](../CertiLean/README.md) and
[CertiLean/PORTING.md](../CertiLean/PORTING.md) say how.

## Track 2: more of what Lean's compiler emits

We ran `lake exe certify` on Lean 4.35.0's Init and Std, about 16,000 functions: about 1,500 are certified at level (1),
about 1,250 more under a premise about the entry state, and about 250 at level (3). `lake exe certify --json --blockers
<Module>` gives every function it doesn't certify a phase and a reason, and every node a blocker class, so you can see
what stops a function of yours. Most items below come with a test whose pinned rejection would turn into a certified
verdict; that's the check.

- **A census** (good first, for the script). A small script that reads a directory of `--json --blockers` reports and
  prints counts by status, phase, reason, blocker class and scope. Then publish the Init and Std reports it reads, so
  the numbers above are reproducible and each item below gets a count.
- **Calls into other modules.** A function of another module is an external declaration in the caller's C file.
  *Done when* `certify_codegen callTag` in `tests/LeanCodegenTest/Codegen/LinkCaller.lean` is certified.
- **`Nat` arithmetic and other externs.** Validator nodes for `Nat.add`, `Nat.sub` and `Nat.mul`, whose source steps
  exist, and source steps for the externs that have none. *Done when* `addSome`
  (`tests/LeanCodegenTest/Codegen/LineHeader.lean`) and `natSum` (`tests/LeanCodegenTest/Header/RowCalls.lean`) are
  certified.
- **Reference counting.** A validator node for nonpersistent `dec`, with the release cascade through `lean_del_core`.
  *Done when* `pickSome` (`tests/LeanCodegenTest/Codegen/LineModuleWord.lean`) is certified.
- **Join points and jumps on the validator routes.** The framed steps exist. *Done when* the `jp` and `jmp` exemptions
  of the coverage inventory (`tests/LeanCodegenTest/Coverage/Inventory.lean`) are gone.
- **Object fields.** Field projections under the dispatcher profile and in the arms of object cases. *Done when*
  `fstOf` (`tests/LeanCodegenTest/Residual/Open.lean`) is certified without a tactic.
- **Scalar fields, `isShared`, `setTag` and in-place `oset`.** *Done when* these constructors meet the validator and
  framed requirements of the coverage inventory.
- **Closures and partial applications.** Under- and over-application, shared closures and `lean_apply_m`. *Done when*
  `addBoxed` (`tests/LeanCodegenTest/Codegen/CountedPap.lean`) is certified.
- **Wider `cases`, string literals and big `Nat` literals.** *Done when* `wide`
  (`tests/LeanCodegenTest/Codegen/TotalNat.lean`) is certified.
- **Recursion.** Structural recursion on the call route, non-tail recursion and self calls on the validator routes
  (`tests/LeanCodegenTest/Codegen/Recursion.lean`).
- **`partial_fixpoint` definitions.** A level (2) claim at Clight against the fixpoint equation, for `still` or `search`
  in `tests/LeanCodegenTest/Codegen/Recursion.lean`.
- **Ground and `[init]` declarations.** A claim about the module initializer. *Done when* `farewell`
  (`tests/LeanCodegenTest/Codegen/Ground.lean`) is certified.
- **`Float` and `Float32`.** The header theorems for the float operations exist; the fragments and the readback don't
  take floats yet. *Done when* `floatIdentity` (`tests/LeanCodegenTest/Codegen/Certify.lean`) is certified.
- **`@[implemented_by]`.** Certify such a function from a proved equation between the replacement and the definition.
  *Done when* `fast` (`tests/LeanCodegenTest/Codegen/Certify.lean`) is certified once that lemma is supplied.
- **Kernel cost.** A recording is refused past 300 `let`s on one path (`Size.maxChain`, with its measurements in
  `LeanCodegen/Tactic/Codegen/Size.lean`). A cheaper kernel evaluation would raise the bound; *done when* `sum300`
  (`tests/LeanCodegenTest/Codegen/Size.lean`) is recorded.
- **Emitter, resolver and lowering refusals.** Once the census says which occur, cover them.
- **Level (3) beyond scalars.** Products, lists, arrays, strings and structures as inputs and results. *Done when*
  `fstOf` gets `fstOf.codegen.total`.
- **`Nat` and `Int` beyond the small range.** A model of big numbers in the heap relation, and proofs or stated
  contracts for the big paths (`lean_nat_big_add` and friends).
- **The entry-state premises.** Discharge `CountsReady` (the `m_rc` premise; *done when* `natIdentity` in
  `tests/LeanCodegenTest/Codegen/Certify.lean` reports no premise), `OnceStatics.Warm` (filled once cells), and
  `ParametersShaped` with `GroundStatics.Placed`.
- **Residual holes by tactic.** When the validator search leaves holes, `certify_codegen f by tac` can close them. A
  first test with a nonempty hole list closed this way would be nice.
- **Mutual inductive types.** Copy whole mutual blocks into the certifying environment, so functions over mutual types
  get `f.codegen.total`.
- **Compiler-made bodies.** Verdicts for the auxiliaries and the boxed entries, so every C function of a module has one.
- **Modules from other packages** (good first). A documented and tested way to run `certify` on a module of another
  Lake package, without copying it into `tests/`. If certify breaks on a module of yours, please send it over :)

## Track 3: a smaller trusted base

[docs/TRUST.md](TRUST.md) lists what no proof checks, with the reason for each item. Each of these would shrink it.

- **The transcription of CompCert 3.18.** Track 1: once H1 is proved, our Clight model no longer has to be trusted for
  the way down to assembly.
- **A second checker.** Re-check every declaration of the library and of the package with a checker other than Lean's
  own kernel (Lean4Lean, for example).
- **The semantics of impure LCNF.** A differential check: run an evaluator proved sound for our semantics on recorded
  bodies and compare with what the compiled Lean function returns, in tests with `#guard`.
- **The lowering to Clight.** Tie `ToClight`'s program to CompCert's own front end for every certified function,
  starting with the `cc_default`/`cc_unproto` difference for calls before a definition.
- **The emitter.** Today certify compares our emitter's text with Lean's at run time. A theorem that our emitter's
  text equals `emitCForDecls`'s for every declaration list it accepts would replace the comparison.
- **The runtime contracts.** A scripted check of each relation against Lean 4.35.0's runtime, as
  `audit/compcert/lean_is_scalar_check.c` does for one function, or a proof against a tested model.
- **The header bodies.** Compare the `once` reads' Clight with `clightgen`'s output for their `lean.h` definitions, in
  `audit/fixtures`.
- **certify's own computations.** Write every certified claim as a Lean file that restates the theorem at its reported
  level and scope, and have a fresh process check it.
- **Untrusted modules.** Check the certificates in a process that never ran the module's code.

## Track 4: housekeeping

- **Lean 4.36.** Bump both toolchains, re-check the emitter aliases and the `lean.h` line references, regenerate the
  fixture slices, and model 4.36's `lean_apply_1` in the closure rows. *Done when* `lake build`, `lake test`, the axiom
  audit and the package build pass on 4.36.
- **The library's name.** The library is still `LeanCodegen`. Renaming it means picking names that don't collide with
  the `CertiLean` package, then the package, libraries, namespaces and imports.
- **Root imports** (good first). A check that fails when a module under `LeanCodegen/` is imported neither by another
  library module nor by `LeanCodegen.lean`, since the axiom audit reaches the library only through `import LeanCodegen`.
- **Axioms of the tests' own theorems** (good first). 75 lines in 13 files under `tests/` start with a bare
  `#print axioms`. Guard them with `#guard_msgs` or replace them with `#assert_axioms`.

## The Rocq route

The Rocq route ([audit/bridge](../audit/bridge/README.md)) isn't where we're pushing now that the step below Clight
lives in Lean, but it's all still there, and contributions are welcome. Its main open item is the run statement at the
15 release rows, which Rocq gets without its proof (the kernel's evaluation of our pipeline, far slower over Rocq's
unary naturals). Two smaller ones are floating point in the bridge's scalar layer, and `audit/bridge/run.sh full`
finishing with no skipped entries. [audit/bridge/compose/PREMISES.md](../audit/bridge/compose/PREMISES.md) has the
status of every premise.

## Good first tasks

Small, self-contained, and each with a check you can run locally:

- **Guard the headline's axioms in the package's build.** Add `#assert_axioms CertiLean.headline` (with
  `import LeanCodegen.Tactic.Axioms`), so a new axiom fails `lake build` in `CertiLean/`.
- **Guard the tests' bare `#print axioms` lines** (Track 4).
- **The root imports check** (Track 4).
- **The census script** (Track 2).
- **certify on modules from other packages** (Track 2).
- **Script the `lean_is_scalar` check.** Turn `audit/compcert/lean_is_scalar_check.c` into a script that applies the
  adapted patch, builds the check against the Lean 4.35.0 headers, runs it and fails on a mismatch.
- **A headline from a run statement** (Track 1, item 11).
- **`malloc` and `free` as external calls** (Track 1, item 2), and **`switch`, case selection and call arguments**
  (item 4): small proofs with clear statements.

To claim one, or to ask about anything here, open an issue on GitHub.
