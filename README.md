# CertiLean

A theorem about a Lean definition says nothing about the program that runs unless the compiler is right, since what
actually runs is the C that Lean's compiler produces. [Lean4Lean](https://github.com/digama0/lean4lean) is doing the
kernel side of trust: is the proof really a proof? I think the compiler side matters just as much: is the program
really the definition?

CertiLean checks Lean's existing compiler one function at a time. For supported calls, Lean's kernel
can check a proof from the **Lean definition to x86-64 assembly**. For example, the
[identity witness](Asm/CertiLeanAsm/Witness/Computes.lean) proves that the assembly for
`identity 7` terminates with result `7` and an empty trace.

```mermaid
flowchart TB
    F["Lean definition f"] -->|Lean compiler| I["Impure LCNF"]
    I -->|Lean emitter| C["Emitted C"]
    I -->|CertiLean emitter| R["Reconstructed C"]
    C --> M["Check identical text"]
    R --> M
    M -->|Lower to Clight| P["Checked Clight program"]
    I -. Level 1 · refines LCNF .-> P
    F -. Level 3 · computes f .-> P
    P -->|Prove it computes decide p| V["Checked decision program"]
    V -->|Prove it returns true| D["certified_decide proves p"]
    F -->|Kernel evaluates decide p| D
    P -. Prove entry agreement .-> E["Supported CompCert entry"]
    E -->|Check compilation and runtime assumptions| A["x86-64 assembly behavior"]
    classDef result fill:#dcfce7,stroke:#15803d,color:#14532d
    class D,A result
```

**Level 1** relates Clight to impure LCNF. **Level 3** relates Clight to the Lean definition.
For a closed decision, [`certified_decide`](#what-does-certified_decide-prove) first lets Lean's kernel
evaluate `decide p`. When that gives no proof, it checks two claims about the same Clight program: it
computes `decide p`, and it returns `true`.

The [assembly step](#down-to-assembly) requires a matching entry and a checked compilation.
The diagram groups the supported CompCert implementations under one label. Each needs its own proof
that the entry agrees with the CertiLean call.

- **The library:** `import CertiLean`. The library uses Lean 4.37.0 and nothing else (no Mathlib).
- **Optional assembly packages:** [`Asm/`](Asm/README.md) and [`MetaAsm/`](MetaAsm/README.md).
- **The site:** [robertboy18.github.io/CertiLean](https://robertboy18.github.io/CertiLean/), with a progress page for
  every function of Init and Std, built by [`scripts/site`](scripts/site/README.md).

## How it works

Lean's compiler turns a definition into impure LCNF (its last intermediate form) and then prints C. For a declaration
`f`, `certilean f`

- records that impure LCNF and prints its C with an emitter the kernel can evaluate,
- checks that this text is exactly what Lean's own emitter prints,
- lowers it to a Clight program (a Lean transcription of CompCert 3.18's Clight semantics),
- then either adds theorems about that program under `f.certified` or fails with the reason.

`lake exe certify <Module>` does this for every function of a module and prints one verdict per function.

For an imported function, `certilean f for_refinement` requests the proof that the C body
refines its impure LCNF, even when the default search finds a proof of the Lean result first.
For example, `certilean Nat.toUInt64 for_refinement` produces `Nat.toUInt64.certified.refines`
for the conversion of tagged naturals below `2^63`. Use separate files to check both forms
since they populate the same certificate namespace.

After certification, you can request a reached claim under its argument assumption
when the report selects a different claim. For example,

```lean
import CertiLean

certilean String.instDecidableLtPos
certilean_assumed String.instDecidableLtPos.certified.refines_reached
#check String.instDecidableLtPos.certified.refines_reached_assumed
```

The command also accepts `f.certified.typed_reached`. It derives and audits the
`_assumed` theorem from the named claim using `ArgumentsRepresent`. The theorem
still covers only reached memories, and the reported verdict stays the same.

If a function calls an imported definition, try `certilean f with_imports`. For an imported
caller, CertiLean first checks its source against the imported build. It then recompiles
available callees into the caller’s C file and checks that file. For example,

```lean
import CertiLean.Tactic.Certify.Linked
import Std.Time.DateTime.Timestamp

certilean Std.Time.Timestamp.addDays with_imports
```

The command lists the imports it used. Separately compiled objects are outside the claim.

## A small example

Here's one from our test suite (`tests/CertiLeanTest/Certify/Calls.lean`):

```lean
/-- `x + 1`, a call of `lean_uint32_add`, whose body the C file takes from `lean.h`. -/
def addOne (x : UInt32) : UInt32 := x + 1

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addOne
```

Among the theorems `certilean` adds is `addOne.certified.total`, which the test file states as

```lean
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem addOne.certified.program runtime addOne.certified.function)
      (clightCallInputs addOne.certified.program runtime fun a : UInt32 =>
        List.map scalarValue [.uint32 a])
      (clightOutputs addOne.certified.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => addOne a) :=
  addOne.certified.total runtime
```

i.e., every run of the call terminates, and its result is the word of `addOne a`. Nothing particularly exciting about
`x + 1`, of course. The nice part is that we're proving this about the C text Lean really emits, and for every runtime
interface, so it doesn't depend on what the external C functions do.

## Three claim levels

Every result is at one of three levels, and we count them separately (`CertiLean/Source/Claim.lean`):

1. **Operational refinement** (`f.certified.refines`). Every execution of the stored impure LCNF body is matched by
   Clight steps of the emitted function, ending in a related state. It doesn't mention the Lean definition.
2. **Partial correctness against a specification** (`Source.Claim.PartialCorrect`). Every run that ends gives a value
   that meets the specification. We prove it only at the source model.
3. **Total correctness against the Lean definition** (`f.certified.total`). Every run from a represented input
   terminates, and its result represents `f a`. certify states it mostly for functions whose parameters and result
   are scalars (`Bool`, `UInt8` to `USize`, `Char`, enumerations and one-field structures of these).

## What does `certified_decide` prove?

| Entry point | Proof path |
| --- | --- |
| `certified_decide +fast` | Lean decision → direct or symbolic evaluation or rewriting → proof of the proposition, with no claim about C code |
| `certified_decide` | Lean decision → Lean's kernel evaluates it → proof of the proposition; when that gives none, the path of the next row |
| `certified_decide (share := 0)` | Lean decision → compiler → emitted C → Clight certificates → proof of the proposition |
| [`certified_decide +complete`](MetaAsm/README.md) | Clight decision → supplied C entry and checked compilation → proposition and x86-64 exit status 1 |
| [`certified_decide +native`](Asm/README.md#certified_decide-native) | Lean decision → level 3 proof → checked compilation by CompCert4Lean → one run of the x86-64 executable → proposition, with one axiom: the observed exit status |
| [`CertiLean.computes`](Asm/README.md) | Supported Lean function → level 3 proof → Clight agreement → CompCert → x86-64 assembly behavior |

The ordinary build skips both [assembly packages](#down-to-assembly). In `Asm/`, import
`CertiLeanAsm.Native` to enable `+native`. In `MetaAsm/`,
import `CertiLeanMeta.Decision` to enable `+complete`. The tactic requires a
scalar return proof and a `MetaAsm.Entry` instance for the exact generated input.
It fails if either is missing. The repository has no `Entry` instance yet, and generating
one automatically remains open.

For a closed proposition `p`, the decision procedures start with `decide p`. In Lean 4.37.0,
[`native_decide`](https://github.com/leanprover/lean4/blob/8ace68f13a4e75a6379035dc8cb6366221ca8c1d/src/Lean/Meta/Native.lean#L37-L87)
runs compiled code. On success it adds an axiom stating that the expression evaluates to `true`.

[`certified_decide`](CertiLean/Tactic/Decide.lean) first lets Lean's kernel evaluate `decide p`, as
`decide +kernel` does. That proof is checked by the kernel and uses only the standard axioms, so
this adds no trusted item. It says nothing about the compiled code. When the kernel gets stuck or
reaches its limit, the tactic proves `p` from two Clight claims, on one of two routes.

- **Run route.** The fixed-width integer literals of `p` (`UInt8` to `UInt64`, `Int8` to `Int64`)
  become the parameters of a decision function `g`, so that `g` on the literals is `decide p`
  by unfolding. `certify` proves that the C function of `g` terminates and computes `g` for
  every input. The kernel checks one run of that C function on the literals, from the initial
  memory of the program, which returns `true`.
  [`Replay.of_checkRounds`](CertiLean/Contract/Replay.lean) gives `p`. The kernel does not
  evaluate `decide p`. A run that returns `false` refutes `p`.
- **Kernel route.** When `p` has no such literal, `g` has no level-3 certificate, or the run
  fails (stuck, out of rounds or heartbeats, no Boolean result, rejected by the kernel), the root
  is `decide p` itself, and both claims are about its Clight program, with the same inputs,
  outputs and runtime. Every execution terminates and computes `decide p`. Every execution also
  terminates and returns the observed Boolean `b`: the kernel evaluates the recorded LCNF body
  of the root, and `certify` carries the result to the Clight program.
  [`TotalCorrect.decide_eq`](CertiLean/Source/Decide.lean) gives `decide p = b` by
  uniqueness. When `b` is `true`, this proves `p`. After a failed run route, the kernel route
  gets a heartbeat budget of its own, so the two can spend up to about twice `maxHeartbeats`,
  and about three times when the kernel route also retries the last compiler passes.

The first kernel evaluation stops at 10 percent of `maxHeartbeats`, and `(share := n)` changes
that percentage. If it stopped there and neither route gives a proof, it runs once more with
the whole limit. A share above 100 counts as 100. With `maxHeartbeats 0` the first evaluation still
has a finite limit, Lean's default for `maxHeartbeats`. These limits count steps and allocations;
they do not limit wall time or memory.

`certified_decide +verbose` and `set_option trace.CertiLean.decide true` say what proved a goal.
`+verbose` also says why the steps before it gave no proof: the kernel got stuck on `decide p` or
reached its limit, the fixed-width literals are missing, `certify` rejects `g` (with its phase), the
run needs more than `rounds` rounds or the heartbeat limit, it calls an unsupported external
function, or it returns no Boolean. `(rounds := n)`, `(runtime := n)` and `(links := n)` raise
the replay rounds, the budget of the runtime handlers and the number of linked functions of
other modules.

Before compilation, the tactic can [simplify container operations](CertiLean/Tactic/Decide/Fusion.lean).
For example, it replaces the length of a range's list with the range's size. Lean checks
`decide q = decide p` for the simplified proposition `q` and the original `p`. The Clight
proofs cover the code emitted for `q`. They say nothing about the loop that would build
the list. The assembly entry point keeps the original root.

Use `certified_decide (share := 0)` to check what the compiler emitted. It skips the first kernel
evaluation, so its proof comes from the C code. If you only need a
proof of the Lean proposition, `certified_decide +fast` tries direct reduction and
uses the remaining share for symbolic evaluation before trying source rewrites.
It tries rewrites first for container observations such as list length. With
`+fast (share := 0)` it uses only source rewriting and kernel reduction.
It audits the proof’s axioms and skips compilation. It can fail on goals
the compiled route handles.

`certified_decide +native` proves `p` from one run of an executable. It certifies the decision
function `g` of the run route at level 3 and compiles the C entry that calls `g` on the literals
with CompCert4Lean's verified compiler; the kernel checks the compilation. The tactic then prints
the assembly, assembles and links it, and runs it once. The exit status enters the proof as one
axiom, `<root>.native.observed`. A `+native` proof depends on this one trusted statement per run
beyond `propext`, `Classical.choice` and `Quot.sound`; the plain mode and the library keep exactly
those three (`audit/Axioms.lean` shows it). Unlike `native_decide`, it trusts neither Lean's
compiler nor a C compiler on the goal's code. It trusts the printer, the assembler, the linker, the
loader and the processor ([What is trusted](docs/TRUST.md#what-is-trusted)). On the
6 goals of the benchmark in [`audit/decide/native`](audit/decide/native) that it proved, a goal took
35 to 48 s of CPU time: the tactic and the check of its theorem, without the imports and the rest of
the file before the goal (`native_decide` took about 0.01 s). In the profile of `2 + 3 = 5`, 22.5 s
of 35.7 s were the kernel's check of the compilation.

**When do you pay for the proof?** Lean checks it while building the theorem.
For example, checked replay can spend much longer verifying the steps of a
loop than native code spends running it. Lean erases proof arguments when
compiling a function that uses the theorem. Calling that function later
doesn't run the checker again. The same holds for a proof about assembly.

If certification fails, `certified_decide +verbose` shows the full compiler diagnostics and
the functions that could not be linked.

The equality above applies whenever we have the two certificates. A successful native run alone
cannot supply them. For example, [`implemented_by`](https://lean-lang.org/doc/reference/latest/Definitions/Recursive-Definitions/)
lets compiled code use a replacement whose agreement with the Lean definition needs a separate proof.
If the definition returns `false` and its replacement returns `true`, compiled evaluation
can accept a proposition whose negation the kernel proves. No sound tactic can accept
every such native result.

A true goal can still fail if a runtime operation is unsupported or proof search runs out of fuel.
A goal whose decision needs the value of a partial definition can't be proved in stock Lean.
For example, Lean 4.37 compiles `Lean.Json.Parser.anyCore` but gives the kernel no unfolding equation
for this partial definition. Both modes name the partial definition. The compiler mode checks
the value needed after simplification and tries a source proof before reporting it, so a
partial definition in an unused branch doesn't block the proof.

In compiler mode, symbolic search and replay share one checked recording. When the root and a separate callee both
allocate closures, the tactic tries [checked replay](CertiLean/Contract/Replay.lean) first.
Otherwise it starts with the usual level 3 routes.
The kernel checks the entry, steps and returned value. The claim covers every call continuation
at the specified entry memory under the [runtime model](docs/TRUST.md#closed-decision-procedures).
It stops at Clight. The assembly bridge has its own proof obligations.

[Recheck the exported proofs with Comparator](audit/comparator/README.md). On Lean 4.37.0,
all six checks in `lake comparator --paranoid` accepted three `certified_decide` proofs,
including a Clight replay. The only permitted axioms were `propext`, `Classical.choice`
and `Quot.sound`.

### How often can `certified_decide` replace `native_decide`?

Of the [92 public goals in the default run](audit/decide/native/results-symbolic.json), 88 are eligible.
The default tactic proves 76 of those 88 and `+fast` proves 78. Both prove 116 of
[124 Lean controls](audit/decide/results.md). Both use the original limits and a 10% decision share.

| Goals | Mode | Proved / eligible | Direct | Symbolic | Rewriting | C kernel | C run |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Public | Default | 76 / 88 | 61 | 5 | 0 | 10 | 0 |
| Public | `+fast` | 78 / 88 | 57 | 15 | 6 | 0 | 0 |
| Lean | Default | 116 / 116 | 33 | 0 | 0 | 83 | 0 |
| Lean | `+fast` | 116 / 116 | 30 | 56 | 30 | 0 | 0 |

`+fast` proves every goal the default run proves and two more in `grind_spoly.lean`.
It proves the proposition entirely in Lean. Only the last two columns count proofs
about compiled C. Every proof uses at most `propext`, `Classical.choice` and `Quot.sound`.

The eligible public count excludes one false goal and three that need equations Lean 4.37.0
does not provide. The eight excluded Lean controls depend on partial JSON parsing
or formatting functions.

The Init and Std census below counts individual functions. The [decision procedure results](docs/COVERAGE.md#decision-procedures)
count whole goals separately.

## How far does it get on Init and Std?

The Lean 4.37.0 [census](docs/COVERAGE.md) counts **11,463 eligible names**.
[Look up a function](https://robertboy18.github.io/CertiLean/progress.html) to see its verdict.

| Result | Functions | What it means |
| --- | ---: | --- |
| Green | 5,282 (46.08%) | 1,371 of these rely on correct runs of closures passed as arguments |
| Initializers | 56 | The proof requires the initializers of the function’s once cells to terminate |
| Assumed | 637 | One or more registered assumptions |
| Conditional | 3,518 | Other premises remain or the claim is unclassified |
| Red | 1,960 | No certificate |
| Missing | 10 | The name is missing from its module’s report |

The verdict describes a function within its stated scope. A proof about assembly needs
the separate checks below.

## Down to assembly

The [assembly package](Asm/README.md) uses [CompCert4Lean](https://github.com/fanlong/compcert4lean).
Its proofs end at the behavior of the x86-64 assembly program. Printing, assembling and linking
that program are outside the proof; `certified_decide +native` trusts them for one run.

- [`CertiLean.computes`](Asm/CertiLeanAsm/Computes.lean) takes a proof of the function's return value,
  checks on the entry and initial state, and successful translation and compilation. For a supported
  integer result up to 32 bits, the only assembly behavior is termination with the encoded value of
  `f a` and an empty trace. A [witness](Asm/CertiLeanAsm/Witness/Computes.lean) discharges these
  premises for a particular call. `computesEvery` still requires successful compilation at each argument.
- [`CertiLean.headline`](Asm/CertiLeanAsm/Headline.lean) starts from a checked run at fixed arguments.
  It proves the assembly returns the checked word. Relating that word to `f a` requires a separate proof.
- `CertiLean.Lockstep.clightAgrees` connects the two Clight semantics. The
  [emitted C path](Asm/CertiLeanAsm/FrontEnd/Emitted.lean) also checks reader coverage and agreement
  at RTL, and uses the full C compiler (`transf_c_program`).
- **Assembly examples.** The [assembly package](Asm/README.md) has 32 worked examples and an additional
  random sample of 80 functions. The Lean 4.37 source retains **246 distinct Init and Std witness targets**
  from the baseline corpus. Two rows dropped out, one missing declaration and one unsupported cold call.
  This inventory is separate from the progress census and counts targets in source, pending a fresh audit.
- [Open work](docs/ROADMAP.md) includes external calls such as `malloc`, general heap objects
  and full 64-bit results. For `UInt64` and `USize`, the current entry returns the low 32 bits.

**Meta's Lean CompCert.** [MetaAsm](MetaAsm/README.md) is an experimental, separate
package. It requires a proof that the Meta C entry agrees with CertiLean and a checked
compilation certificate. Generating those inputs automatically remains open.

**WebAssembly.**
[LeanExe](https://github.com/exaspec/leanexe) already proves a Wasm result for a subset of Lean.
For a shared definition, a first bridge could prove both targets return the same encoded result
on the same input. That would still leave compilation from CertiLean's Clight to Wasm open.

## What is trusted

The theorems are checked by Lean's kernel, and `audit/Axioms.lean` checks that they use only `propext`,
`Classical.choice` and `Quot.sound`. No proof checks these:

- our semantics of impure LCNF and of Lean's runtime;
- the hand transcription of CompCert 3.18 in `CertiLean/CompCert/V318`;
- our lowering of the C text to Clight, which stands in for CompCert's front end;
- Lean's compiler and emitter as they run;
- the contracts we assume of the external C functions.

[docs/TRUST.md](docs/TRUST.md) has the full list, with the reason for each item.

## How it compares

[docs/COMPARISON.md](docs/COMPARISON.md) puts CertiLean next to MetaRocq and CertiRocq on the Rocq side, and next to
[LeanExe](https://github.com/exaspec/leanexe), a verified compiler for a first-order subset of Lean, with a diagram of
each pipeline. Those are verified compilers, proved once for every program they accept. CertiLean is a verified
checker for the code Lean's own compiler emits.

## Building and checking

The toolchain is the one in `lean-toolchain` (Lean 4.37.0), which elan picks up.

```bash
lake build                       # the library and CertiLeanExamples
lake test                        # the regression tests (CertiLeanTest)
lake env lean audit/Axioms.lean  # the axiom audit: only propext, Classical.choice and Quot.sound
lake exe certify <Module>        # a verdict and the theorems for each function of <Module>
```

- `lake exe certify --json <Module>` prints the report as JSON. The checker looks for source files in
  the working directory, `tests/`, then the pinned toolchain's `src/lean/`. For example, run
  `lake exe certify --json --blockers Init.Data.Option.Basic` from the repository root.
- `--functions FILE` selects one name per line. Use the names from the plain report.
  You can also list a compiler-generated helper by its name from the defining module's
  `--json --blockers` auxiliary list. It gets a function row with the usual checks and linked
  retries. An empty list, unknown name or ambiguous name is an error.
- `--shard I/N` selects rows I, I+N, … in report order, starting at 1. Save the JSON reports
  as `DIR/<Module>.shard-1.json` through `DIR/<Module>.shard-N.json` and run
  `python3 scripts/join_shards.py DIR <Module>` to write `DIR/<Module>.json`.
  Use the same source, toolchain and options for every part. Each shard gets its own
  `--publication-budget` (default 9,000,000), so a retry that a whole run skips can succeed.
  Compare runs with the same partition.
- Each selection keeps the module's trust checks and, with `--blockers`, all remaining auxiliaries.
  With `--strict`, the exit code is 1 when a listed function isn't certified or the trust policy
  names anything beyond the three axioms without a matching `--allow-axiom`.
- `lake build` builds only the library, and the repository requires no other package. The assembly package builds on
  its own, against this library and a copy of CompCert4Lean ([Asm/README.md](Asm/README.md)).

Neither CompCert nor CompCert4Lean is part of this repository. To build the assembly package, get CompCert4Lean from
[its authors](https://github.com/fanlong/compcert4lean), and [Asm/PORTING.md](Asm/PORTING.md) says what to change for
Lean 4.37.

See [Layers of the library](docs/LAYERS.md) for the module layout and the import check.

## Contributing

- [docs/ROADMAP.md](docs/ROADMAP.md): the open work in four tracks, most items with a check that says it's done, and a
  few good first tasks.
- [CONTRIBUTING.md](CONTRIBUTING.md): the rules.
- [AGENTS.md](AGENTS.md): the same rules for coding agents, which are very welcome here (with a skill for them in
  `.claude/skills/certilean`).

## AI usage

CertiLean was built with heavy use of LLM coding agents, directed by me. Every proof of the library and of the
assembly package is checked by Lean's kernel, with no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. A
few tests declare axioms or skip the kernel's check on purpose, to test that certify catches them. What the kernel
doesn't check is listed in [docs/TRUST.md](docs/TRUST.md).

## License

- **The library and the assembly package:** Apache-2.0 (`LICENSE`, `Asm/LICENSE`), copyright Robert Joseph George.
- **`CertiLean/CompCert/V318`:** the twelve files that transcribe CompCert's dual-licensed definitions are
  LGPL-3.0-or-later.
- **Two files of the assembly package** adapt CompCert4Lean code that is under CompCert's INRIA Non-Commercial License
  Agreement, so they are under that agreement too (`LICENSES/LicenseRef-INRIA-NC-CompCert.txt`, educational, research
  or evaluation use only):
  - `Asm/CertiLeanAsm/ClightAsm.lean`, a proof of `Driver/Compiler.lean`;
  - `Asm/CertiLeanAsm/Entry/Switch.lean`, the switch compilation of `Prototype/RuntimeHelpers.lean`.
- **CompCert4Lean** isn't part of this repository. Its LICENSE puts its authors' own work under MIT and keeps
  CompCert's non-commercial terms for its compiler passes (`Backend`, `Cfrontend`, `Driver`, `X86`, apart from the
  modules CompCert dual-licenses), `Allocator/` and the CompCert-derived parts of `Prototype/`. So building the
  assembly package is for educational, research or evaluation use only.
- **`NOTICE`** lists the files under each license and credits CompCert, CompCert4Lean and Lean, and `LICENSES/` has
  the texts.

This repository comes with no warranty, and I take no responsibility for how it's used. I'm just trying to verify the
compiler :)
