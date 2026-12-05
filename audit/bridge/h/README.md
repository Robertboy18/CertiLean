# A release row's `h`

The release theorem `release_checked` (`audit/bridge/certify/params/release/ReleaseMake.v`)
takes `h : Lean.eq (check e c) Bool_true` as an argument. Each release row states its `h` in
`ReleaseBox_<row>.v`. At the row Certify5_identity its script is
`exact_no_check (LeanImport.Lean.eq_refl Bridge.ImportStep.Bool_true)`. `exact_no_check` skips
only the tactic's own type check: at `Qed`, Rocq's kernel still has to convert `check e c` to
`Bool_true`, and that conversion has not finished within a 3000 s timeout. So the row's `h` is
not proved.

This directory builds another route: a kernel-checked theorem whose conclusion is the imported
proposition. It is built for one row, Certify5_identity. The general parts hold for every
program: `check_of_checkAt`, `b1/Lit.v`, `b1/CheckB.v`, the twins, the encoders and the
injectivity theorems. The row file and `b1/BoxPT.v` cover that one row.

## Why the direct route is slow

The plugin's `Nat` is unary. The import writes a literal below 5000 as that many `Nat_succ`,
and a larger one in binary with `Lean.double`. Rocq's kernel runs every `Nat` operation on these
terms in unary, where Lean's kernel uses GMP. Lean checks all of `BridgeHRows.lean` in seconds.
In Rocq, `checkAt` at this row takes about 44 times as many steps when every operation is unary.
Several of its conjuncts each exceed a 240 s line timeout, and the whole check exceeds 900 s.
`checkAt` does no operation on 2^64-1, but the target's program holds that literal, so a
conversion must meet it as the same literal and never evaluate it.

So the route here is a binary twin (B1): a check `checkAtB` over Rocq's `N`, computed by Rocq's
kernel, with one soundness theorem for every program, and twins whose results decode into the
import's literal terms. It adds no axiom and uses no `vm_compute` or `native_compute`.

## Files

- `BridgeH.lean`: `check_of_checkAt`, the converse of `check_eq`
  (`LeanCodegen/EndToEnd/EntryCheck.lean`), with the certificate's target as a proposition. It
  covers all programs.
- `BridgeHRows.lean`: the row Certify5_identity (one example). `Certify5_identity_checkAt`
  (`decide +kernel`) and `Certify5_identity_target` (`kernel_rfl`) give
  `Certify5_identity_checked`, the proposition of `h` at the row, as an instance of
  `check_of_checkAt`. These files are outside every `lean_lib`, so they change no library
  closure.
- `run.sh`: the stages below.
- `b1/Lit.v`, `b1/CheckB.v`: the literal layer and the binary check (below).
- `b1/BoxT19.v`: the generated binary twins used below, for 21 roots. `b1/BoxT9.v` is a smaller
  extract for 12 roots, still compiled. Both are generated; do not edit them by hand.
- `b1/decops/`: copies of the operation layer's files that the twins `Require` (logical root
  `DecOps`), md5-checked by `run.sh boxtw`.
- `b1/BoxTwins.v`, `b1/BoxCheckAt.v`, `b1/BoxCheckAtE.v`, `b1/BoxCheckAtI.v`: the six fields of
  `CheckAtTwins`.
- `b1/mkenc.py` writes the encoders `BoxEnc.v`, `BoxEncI.v`, `BoxEncC.v` and `BoxEncP.v`.
  `b1/mkinj.py` writes the injectivity files `BoxInj.v`, `BoxInjI.v`, `BoxInjC.v` and
  `BoxInjP.v`. `b1/mkpt.py` writes `BoxPT.v`. The stages check each committed file against its
  generator's output.
- `audit/bridge/certify/params/release/ReleaseH_Certify5_identity.v`: the row's `h` through the
  closed module. It is hand-written, beside `ReleaseBox_Certify5_identity.v`, which it does not
  change. Only `run.sh boxrow` compiles it.

## Stages (`run.sh STAGE`)

Paths come from the environment:

- `OUT` is the work directory. It is required except for `selftest` and `stricttest`.
- `ROOT` is the repository.
- `OLEANS` holds the library oleans and `BRIDGE` the certify bridge oleans.
- `TC` is the Lean toolchain and `EXPORT` is lean4export.
- `OVER` is the colon-separated chain that `piece` compares against.
- `HEADER` is the chain's header and `PREV` the module that `H1.v` exports.
- `PLUGIN` is rocq-lean-import, and `ROCQFLAGS` holds its `-R/-Q/-I` flags.
- `HROW` (default `OUT/rocq`) is where `H1.vo` is.
- `CT` is the compile timeout (default 900 s).
- `LOG` is the log that `report` reads.

The stages:

- `lean`: compiles the row's entry certificate, `BridgeH.lean` and `BridgeHRows.lean`, then
  exports the four theorems to `OUT/out/h.ndjson`. No theorem uses an axiom beyond `propext`,
  `Classical.choice` and `Quot.sound`.
- `piece`: writes `OUT/rocq/H1.v` from the declarations the chain lacks (Error Mode Skip, a line
  timeout per declaration). It also writes `H2.v`, which states `h` at the row by `exact` of the
  imported theorem.
- `rocq`: compiles `H1.v` and `H2.v`, with every output line stamped. At this row `H1.v` skips
  the two kernel proofs (they time out), so `H2.v` does not compile. This stage needs about
  13 GB.
- `report`: per declaration of a `rocq` log, its import time and its Skipping lines.
- `lit`, `checkb`, `boxtw`, `boxat`, `boxenc`, `boxin`, `boxinj`, `boxrow`, `boxpt`: each
  checks its generated files against their generators and compiles its files over the outputs
  of the earlier stages. It prints the assumptions in one walk, through one constant whose body
  names all the others (`CheckB_all`, `BoxT_all`, `BoxA_all`, `BoxE_all`, `BoxI_all`,
  `BoxJ_all`, `BoxR_all`, `BoxP_all`). The box stages need about 6-7 GB each.
- `recheck [STAGE...]`: reruns the STRICT and RELATIVE checks over the saved assumption logs.
- `stricttest`: the STRICT check and the gate on 20 fixed logs, each with its expected verdict.
- `selftest`: `report` on two fixed logs that cross midnight.

Two checks run on each assumption block. STRICT decides: a block passes only if it is closed,
or if it names only entries of `audit/bridge/compose/trusted-assumptions.txt` by their exact
printed names. RELATIVE is a report only: it says whether the block lists only lines that the
imported frame `BridgeH_check_of_checkAt` also lists.

Exit codes: 0 the stage passed; 1 a compile, an input or a file check failed; 3 every compile
and file check passed but STRICT failed. A later stage may run over a stage that exited 3 for
development, but that is never release evidence.

## The literal layer (`b1/Lit.v`)

It covers every literal; each theorem is stated for every `n : N`.

- `lit : N -> Nat` is the term the import writes for the literal `n`.
- `lit_Nat_of_N`, `N_of_Nat_lit`, `lit_N_of_Nat` and `lit_inj` make `lit` a bijection onto the
  imported `Nat`.
- `lit_zero`, `lit_succ`, `lit_double` and `lit_succ_double` are its base equations.
- `elim_lit_*` and `Nat_rect_lit_*` hold for every eliminator with its equations.
- `lean_eq_of_eq` turns `Logic.eq` into `Lean.eq`, by `Lean.eq`'s definitional UIP (not an
  axiom).
- Two `#[global]` strategy lines make the kernel unfold `lit` first and `double` last. Without
  them, the kernel overflows its stack on an even imported literal of 5000 or more.

## The binary check (`b1/CheckB.v`)

`CheckAtTwins` (a module type) is the interface. It has twin types with decoders into the
imported types, and twins of `Certificate.input?`, `Certificate.route`, `routeCheckAt` and the
target's three `Closing.Input` fields, each with its relation
`Logic.eq (dec (fB x)) (f (dec x))`. The functor `CheckB` defines, for every instance and every
program:

- `checkAtB` and `checkAtB_sound`;
- `targetB` and `targetB_sound`;
- `checkB_sound`, through the imported `BridgeH_check_of_checkAt`;
- `entry_h_of_checkAtB`: the release's `h` from the two computations and one decoding equation
  per entry value.

No proof unfolds `routeCheckAt` or the pipeline (`CheckB_checkAt_unfold`, `CheckB_check_congr`).
For non-vacuity, `IdTwins` is an instance and `CheckB_Id_checkAtB_eq` shows that `checkAtB` is
`checkAt` there. Only twins that compute in binary make the check fast.

## The twins

- `BoxTwins.v` gives four of the six fields: `routeB`, `routeCheckAtB`, `identB` and `fnB`. It
  also gives `BoxT_fe`, the twin of `Closing.Input.functionEvaluation`. `routeCheckAt__B` still
  runs the imported checks at decoded arguments.
- `BoxCheckAt.v` gives `progInB`. `BoxGoals` states the three twins still missing, and
  `BoxCheckAt G` and `BoxCheckBG G` are the instances at any `G`.
- The encoders `enc__X : forall x, {y | dec__X y = x}` are proved for every value. Their cost is
  unary in each number of `x`.
- `BoxCheckAtE.v` takes both header twins from the encoders.
- `BoxCheckAtI.v` closes `BoxCheckI`, a `CheckAtTwins` module with all six fields. Its
  `BoxI_inputB` is a stand-in: it decodes, computes `Certificate.input?` through the import in
  unary, and encodes. A row closed by computation needs a generated twin of
  `Certificate.input?` (G1) instead. `checkAtB` never reads `progInB`, so the headers' unary
  cost is never paid.

## The row (`ReleaseH_Certify5_identity.v`, `b1/BoxInj*.v`, `b1/BoxPT.v`)

`ReleaseH_Certify5_identity.v` applies `BoxCheckI.B.C.entry_h_of_checkAtB` at Certify5_identity.
No release theorem uses it. Six of its eight premises are proved for the row.
`h_Certify5_identity_of_checkAtB` leaves two open, as hypotheses:

- `H1 : checkAtB (Entry_entry E) aB rB wB cB = Bool_true`;
- `H2 : targetB cB = Some (pB, (Entry_callee E, fB))`.

Both are computations at closed terms, but neither runs on twins yet. From `inputCheckAt`, 66
imported calls run at decoded twin values. `RowH_checkAtB_eq`, `RowH_targetB_of_target` and
`RowH_target_of_targetB` show that H1 and H2 are equivalent to the decoded facts that Lean
proves. `mkinj.py`'s `dec_inj__X` proves every decoder injective. `b1/BoxPT.v` gives the
program input's binary twin `pT`, with the 2^64-1 leaf kept at a variable literal.
`PT_encP_eq_pT` follows by injectivity, and `PT_leaf_pT` is a non-vacuity check.
`Eval lazy in RowH_cB` overflows Rocq's stack; why is not known.

What is left for this row:

1. G1's twin of `Certificate.input?`.
2. Twins that run on twins for the 66 calls.
3. Close H1 and H2 by `reflexivity`.
4. Then add `Certify5_identity_checked` to the Box stage's Lean import module (under
   `certify/params/release/`), replace the `exact_no_check` in `ReleaseBox_Certify5_identity.v`
   by `exact`, and rerun the assumptions audit.

Every other row needs its own `checkAt` and target facts. `check_of_checkAt` and the B1 files
are shared.

## Trust

This directory adds no axiom and no TRUST line. The only Parameters are in the module types
`BoxGoals` and `BoxGoalsI`, which `BoxCheckI` instantiates. In `b1/Lit.v`, 15 of the 16
theorems are closed, and `lean_eq_of_eq` relies only on definitional UIP. Every other stage's
assumptions are lines that the imported frame `BridgeH_check_of_checkAt` already lists
(RELATIVE).

STRICT against the 85 entries of `compose/trusted-assumptions.txt`:

| stage | distinct entries | not listed | STRICT |
|---|---|---|---|
| `lit` | - | 0 | passed |
| `checkb` | 125 | 95 | FAILED |
| `boxtw` | 121 | 91 | FAILED |
| `boxat` | 63 | 37 | FAILED |
| `boxenc` | 4 | 0 | passed |
| `boxin` | 125 | 95 | FAILED |
| `boxinj` | 63 | 37 | FAILED |
| `boxrow` | 125 | 95 | FAILED |
| `boxpt` | 4 | 0 | passed |

`rocq` has no block, because `H2.v` does not compile. Every entry left is an import flag; the
3 axioms are listed. `checkb`'s 95 include every other stage's. They are unsafe-hierarchy
flags (and one definitional-UIP flag) on the imported copies of the CertBox constants, plus the
unsafe-hierarchy flags of `Bridge.ImportStep`'s
`LeanCodegen_CompCert_V318_Concrete_Runtime_ConstructorAllocationMemoryCore` and its `_mk`. The
bridge's flag inventory lists each of them as not listed. These stages stay FAILED until those
entries are approved or removed, or until a translation avoids those copies. No list is
widened.
