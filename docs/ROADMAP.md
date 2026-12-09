# Roadmap

Most of CertiLean is still open, and there's far more of it than one person can do. So here is the work that's left,
in four tracks, written so that you (or your coding agent) can pick something up. Every item says what exists and what's
left, and most say how you know it's done: a theorem that would build, a premise that would disappear from a statement, or a
test whose pinned rejection would turn into a certified verdict. If you're new, start with
[the good first tasks](#good-first-tasks). [AGENTS.md](../AGENTS.md) has the rules for coding agents, and
[CONTRIBUTING.md](../CONTRIBUTING.md) the same rules for people.

## Track 1: down to assembly, for more programs

`CertiLean.computes` takes a function that certify proves at level (3), with an integer result of at most 32 bits,
down to x86-64 assembly through CompCert4Lean's correctness theorem. The agreement of our Clight semantics with
CompCert4Lean's that it rests on (H1, `ClightAgrees`) is proved for every checked program
(`CertiLean.Lockstep.clightAgrees`), and [CertiLean/README.md](../CertiLean/README.md) has the details. What's left:

1. **External calls.** H1 is stated for programs without external calls. Extend it to a runtime interface that has
   them, starting with `malloc` and `free`: if `State.malloc` (or `State.mallocFree`) succeeds at agreeing memories,
   CompCert4Lean's `EF_malloc` (or `EF_free`) succeeds with the empty trace, at memories that still agree. Then the
   `builtin` and `externalFunction` cases of the step simulation. *Done when* a form of `computes` holds at a
   function whose code allocates a Lean object.
2. **Object arguments and results.** `computes` covers scalar arguments, and results that are scalars, small `Nat`s
   (the low 32 bits of the tagged word) or values of a type with one value. The rest needs level (3) beyond scalars
   (Track 2) and a statement of what the assembly's result represents. *Done when* `computes` holds at a
   function with an object argument, a product for example.
3. **64-bit results.** The entry `main` returns an `int`, so at a `UInt64` or `USize` result the assembly returns the
   low 32 bits (`computes_uint64`, `computes_usize`). *Done when* a statement gives all 64 bits, for example through
   an entry that returns both halves.
4. **The premises at every checked entry.** `computesEvery` proves all the premises but the compile equation at every
   argument of a function with a `computes` instance. That they hold at every checked entry isn't proved.
5. **A compile equation for every argument.** Per program it's done: `entry_witness` and `computes_witness` prove
   the compile equation by running CompCert4Lean's compiler in the kernel (`compiled`, at the configuration and
   oracles of the certificate), so `behaves` and `computes` hold there with no premise at all. `every`, the form at
   every argument, still takes the compile equation as a premise at each argument.
6. **More of Init and Std.** The corpus (declared in `CertiLean/scripts/corpus.tsv`; `scripts/corpus.py` generates its
   modules and `corpus.md`) covers the 249 functions and constants that certify proves at level (3) without a `lean.h` row, and `computes` holds at 248.
   It grows with Track 2.

Building the package needs CompCert4Lean from its authors; [CertiLean/README.md](../CertiLean/README.md) and
[CertiLean/PORTING.md](../CertiLean/PORTING.md) say how.

## Track 2: more of what Lean's compiler emits

We ran `lake exe certify` on Lean 4.35.0's Init and Std, about 16,000 functions: about 1,600 are certified at level (1),
about 1,750 more under a premise about the entry state, and about 510 at level (3). `lake exe certify --json --blockers
<Module>` gives every function it doesn't certify a phase and a reason, and every node a blocker class, so you can see
what stops a function of yours. Most items below come with a test whose pinned rejection would turn into a certified
verdict; that's the check.

- **A census** (good first, for the script). A small script that reads a directory of `--json --blockers` reports and
  prints counts by status, phase, reason, blocker class and scope. Then publish the Init and Std reports it reads, so
  the numbers above are reproducible and each item below gets a count.
- **Calls into other modules.** A function of another module is an external declaration in the caller's C file.
  *Done when* `certify_codegen callTag` in `tests/LeanCodegenTest/Codegen/LinkCaller.lean` is certified.
- **`Nat` and `Int` arithmetic and other externs.** Calls of `Nat.add`, `Nat.sub`, `Int.add`, `Int.sub` and `Int.mul`
  are certified on the contract route, with the big paths of `lean.h` as contracts (`addSome`, `natSum` and the
  `Int` tests are certified). Left: `Nat.mul`, whose `lean_nat_mul` the lowering doesn't define yet, `Int.neg` and the
  other `Int` operations, and source steps for the externs that have none. *Done when* `mulOf`
  (`tests/LeanCodegenTest/Codegen/NatArith.lean`) and `negOf` (`tests/LeanCodegenTest/Codegen/IntArith.lean`) are
  certified.
- **Reference counting.** The release cascade through `lean_del_core` is proved on heaps whose counts cover the
  references (`LeanCodegen.Runtime.ReleaseReady`). Left: a validator node for nonpersistent `dec` that uses it.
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
- **`Float` and `Float32`.** The `lean.h` operations of both formats and eight casts are certified at level (3)
  through their `lean.h` rows. A function with float parameters or a float result of its own isn't yet: the
  fragments and the readback don't take floats. *Done when* `floatIdentity` (`tests/LeanCodegenTest/Codegen/Certify.lean`) is certified.
- **`@[implemented_by]`.** Certify such a function from a proved equation between the replacement and the definition.
  *Done when* `fast` (`tests/LeanCodegenTest/Codegen/Certify.lean`) is certified once that lemma is supplied.
- **Kernel cost.** A recording is refused past 300 `let`s on one path (`Size.maxChain`, with its measurements in
  `LeanCodegen/Tactic/Codegen/Size.lean`). A cheaper kernel evaluation would raise the bound; *done when* `sum300`
  (`tests/LeanCodegenTest/Codegen/Size.lean`) is recorded.
- **Emitter, resolver and lowering refusals.** Once the census says which occur, cover them.
- **Level (3) beyond scalars.** Products, lists, arrays, strings and structures as inputs and results. *Done when*
  `fstOf` gets `fstOf.codegen.total`.
- **`Nat` and `Int` beyond the small range.** The big paths of `Nat.add` and `Nat.sub` are stated as contracts
  (`lean_nat_big_add`, `lean_nat_big_sub`) over a model of big numbers (`MpzGhost`), and they're satisfiable there.
  Left: the other big paths, proofs of the contracts against Lean's runtime, and big numbers as inputs and results at
  level (3).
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

- **The transcription of CompCert 3.18.** With H1 proved, our Clight model no longer has to be trusted on the way
  down to assembly, for the programs the package covers. The library's own theorems still stop at it.
- **A second checker.** Re-check every declaration of the library and of the package with a checker other than Lean's
  own kernel (Lean4Lean, for example).
- **The semantics of impure LCNF.** A differential check: run an evaluator proved sound for our semantics on recorded
  bodies and compare with what the compiled Lean function returns, in tests with `#guard`.
- **The lowering to Clight.** Mostly done: CertiLean's front-end forms of `headline` and `computes` start from the C
  text that Lean's emitter prints, through CompCert's `transf_c_program`, with the reader and the elaboration trusted
  in place of `ToClight` for the printed functions (`docs/TRUST.md`), and 27 `lean.h` bodies read from the text of
  `lean.h`. Left: the whole package at Lean 4.36 (the library and the front-end modules build there); functions with
  two blocks that declare the same name (the elaboration renames the second declaration as CompCert does, while
  `ToClight` gives both one variable, so no front-end instance exists yet); and the parts `ToClight` still lowers
  itself (the `lean.h` helpers outside the excerpt, the entry wrapper, globals and types).
- **The emitter.** Today certify compares our emitter's text with Lean's at run time. A theorem that our emitter's
  text equals `emitCForDecls`'s for every declaration list it accepts would replace the comparison.
- **The runtime contracts.** A scripted check of each relation against Lean 4.35.0's runtime (running the real
  `libleanrt` function on generated inputs), or a proof against a tested model.
- **The header bodies.** The front-end forms read 27 `lean.h` bodies from a verbatim excerpt of `lean.h`. The others
  (the `once` reads, for example), and all of them in the library's own theorems, are still transcribed by hand.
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
- **Axioms of the tests' own theorems** (good first). 107 lines in 14 files under `tests/` start with a bare
  `#print axioms`. Guard them with `#guard_msgs` or replace them with `#assert_axioms`.

## Good first tasks

Small, self-contained, and each with a check you can run locally:

- **Guard the tests' bare `#print axioms` lines** (Track 4).
- **The root imports check** (Track 4).
- **The census script** (Track 2).
- **certify on modules from other packages** (Track 2).
- **`malloc` and `free` as external calls** (Track 1, item 1): two forward theorems with clear statements.

To claim one, or to ask about anything here, open an issue on GitHub.
