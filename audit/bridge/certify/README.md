# certify: the Lean side of the release theorem, and its release record

The release theorem says: for a function `f` that certify certifies within the stated scope,
the assembly compiled from its entry program behaves as the Lean definition says. This
directory supplies the Lean fact for one function and joins it to the Rocq side
(`audit/bridge/compose/`, `audit/bridge/frontend/`). It also records, per row, which premises
of the assembly theorem are checked and which stay hypotheses.

**One instance covers every argument.** From the total `f.codegen.total` (at every runtime
interface, scalar arguments, scalar result), Lean's kernel proves `b.Runs`: at every argument
`a`, the entry program that calls `f` at `a` runs to the word of `f a`
(`LeanCodegenCertify.entry_runs_of_total`, `LeanCodegenCertify/EntryRuns.lean`). The Rocq
theorem `end_to_end` concludes `entry_behaves (entry_at a)` for every `a`. The request's
literal arguments only name the point where `entry_check` is evaluated once
(`entry_runs_arguments`, `compose/ShortPath.v`). No interpreter value is a premise.

**The program is ours.** The statements of steps 1-5 are about `f.codegen.program`, certify's
Clight program of the recorded C. ccomp's own Clight program is joined to it by the front end
(`audit/bridge/frontend/README.md`, C4 and C5).

## The release scope (`scope.py`)

`scope.py <corpus reports>` sorts every certified corpus row into one class (it exits 1 if a
row is in none). A row is in the scope when it has `Returns` at every runtime interface and
every memory, with scalar arguments and result. It can get there by the `returns` route
(fragments `return`, `straightLine`, `casesLine`), by the call route (`Returns.of_computes`) or
by the call-route total (`line`). The excluded classes, first match wins:

1. a heap or once entry premise (`CountsReady`, `OnceStatics.Warm`, `ParametersShaped`);
2. 2a, 2b, 2c: only `ReturnsAtCalls`, from a total at every runtime interface, at every
   `GeneratedRuntime`, or at one runtime; 2: another restricted runtime interface or memory
   (the dispatcher classes, which state a `ClightCallRun` from a caller frame);
3. a non-scalar argument or result;
4. another premise (none is known).

Current counts: 3742 certified rows, 635 of them in the scope, in 50 modules.

## `certify --bridge` (`LeanCodegenCertify/Bridge.lean`)

    lake exe certify --bridge f args [--bridge-dir D] [--emit-certificate C] M

The input is a function `f` of module `M` that this run certifies with a total at every runtime
interface, with scalar arguments and a scalar or tagged-`Nat` result, no entry premise, and a C
return type cast to `int`. Rocq imports statements and literals only, and Lean's kernel proves
them. The proofs cannot be exported, because they hold the kernel evaluation of the pipeline
and Rocq's imported `Nat` is unary. Each request is handled alone. A refused request prints
`bridge <f>: refused: <reason>`, and its changes are rolled back.

1. **Certify M.** The bridge environment has certify's imports and `bridgeModules`, not `M`.
   So no `.olean` or `initialize` code of `M` runs, and every constant of `M` the bridge uses
   is checked by the kernel in this run. The per-request checks:
   - Acceptance: `bridgeRefusal?`.
   - Agreement: `Bridge.disagreement?`, same type and value for each shared constant.
   - Replay: `addDecl` of each missing constant, after the ones it uses.
   - The .olean of `M`: `Bridge.reach`. Every constant reached must be the one in `M`'s
     .olean, so a stale or forged .olean is refused.
   - Axioms: `Bridge.axiomViolation?`, within `propext`, `Classical.choice`, `Quot.sound`. This
     runs again on the written module.
2. **Literals and statement** (`Bridge.add`). The literals are `b.input`, `b.function`,
   `b.callee`, `b.entry` and `b.temp`. The functions of the argument are `b.arguments a`,
   `b.result a` and `b.word a` (`f a` applied and encoded; `Bridge.wordOf` takes a 64-bit
   result's low 32 bits and refuses floats). `b.point` is read from the request
   (`Bridge.pointOf`). The six premises of `entry_runs_of_total` are kernel-checked, and
   `b.runs : b.Runs` is proved. The literals at the point come from kernel reduction. A value
   that is stuck at the opaque platform word size is computed at 32 and at 64 bits, and it must
   agree at both (`numBitsCases`).
3. **The olean.** The module `BridgeCertify.<tag>` is written to `D/BridgeCertify/<tag>.olean`
   (`D` defaults to `build/bridge/certify`). It goes to a part file and is renamed under the
   `flock` of `D/.lock`. `<tag>` writes each non-alphanumeric character as `_<hex>_`. With some
   requests refused, the bridged ones go to `BridgePartial.<tag>` and the exit is 1. With none
   bridged, or a late failure, no module is written. A run first removes the modules of `M`
   that earlier runs left, under the lock. A directory that cannot be locked stops the run with
   one line and exit 1.
4. **The export** (`generate.py`). It copies `compose/run.sh` and edits it at asserted anchors:
   the bridge oleans on `LEAN_PATH`, the roots (`b.Runs`, the literals and the entry `_Runs`
   statements), a check that each root is exported, and a check that no proof is exported.
5. **The Rocq file** `Certify<i>_<name>.v`. It holds `entry_at a`, `entry_checked` (by
   computation, at the point), and
   `Theorem end_to_end : Box L.<b>_Runs -> forall a, entry_behaves (entry_at a).`
   The equations between the entry at `a` and at the point hold by `eq_refl` of the literal
   constants, so the point's value is never unfolded in unary.

## run.sh

    audit/bridge/certify/run.sh certify|rocq|all [<Module> <function> <arguments>]...
    audit/bridge/certify/run.sh release

- `certify`: step 1 per module. `CERTIFY_JOBS` (1-8, default 1) runs modules in parallel, and
  the output, exit status and files are those of a run with 1.
- `rocq`: steps 4-5 and the copy. Each `Print Assumptions` is checked in fail mode against
  `compose/trusted-assumptions.txt` (`audit/bridge/scripts/check_assumptions.py`). It also
  writes `BridgeCertifyEntries.lean` (the entries, `<S>_Runs` and `<S>_runs`). `evidence.py
  run` compiles it, checks its axioms and logs the sha256 of the artifact manifest of every
  module in its import closure (`olean.py`). `evidence.py bind` binds each Lean proof to its
  Rocq statement (`audit/bridge/scripts/bind_statement.py`). It writes `entries.txt`, which is
  copied to `audit/bridge/certify/entries.txt`, the input of `frontend/c5.sh`.
- With no triples it runs the 15 default requests of `entries.txt`: `tone`,
  `Examples.classify`, `answer`, `addOne`, `identity`, the six `System.Uri.UriEscape` letters
  and digits, `System.FilePath.extSeparator`, `Std.Time.TimeZone.convertUt` and `convertWall`,
  and `LeanCodegenTest.Codegen.Calls.usePick`.
- `release`: the release record (below). It is not part of `all`.

`tests/run.sh [<certify binary>]` runs the refusal and publication checks (stale, forged,
private, rejected, axiom, partial, unpublished, unlockable, wide, wordsize, jobs, release,
signed, measure, functorize, ...; the header lists the groups), each PASS or FAIL. Groups run
in parallel with `CERTIFY_TESTS_JOBS` (1-8), and the output order stays fixed.
`compose/run.sh` runs `run.sh all`, `tests/run.sh` and then `run.sh release` (report mode;
it fails only at exit 2) as must-pass blocks.

## The release record (`release.py`)

    python3 audit/bridge/certify/release.py [--entries T] [--c4 D] [--certify D] [--bridge D]
        [--lake D] [--trusted L]... [--out F] [--generate D | --apply D]

For each row of the c5 table it reads the files the pipelines wrote and runs no prover. It
writes one column per item: runs (the Lean proof checked and bound to the Rocq premise), the
five Rocq checks (`entry_check`, `chain`, `tags`, `rn`, `noext`), the conditional theorem
`Compiled<rowid>.<tag>_entry_compiled`, the compilation equation (`open`, or discharged by a
Qed `<tag>_compiles`), the release application `Release<rowid>.<tag>_release` and the assembly
theorem (discharged only when every premise is). A `.vo` counts only with fresh inputs, read
from its `.glob`. A malformed row is refused alone. Exit codes: 0 when every row has its
conditional theorem, bound run theorem, five checks and (with `--apply`) application; 1
otherwise; 2 on inconsistent inputs (a lemma stated otherwise, an `Admitted` or axiom, a
missing `--trusted` file); 3 when a generated application fails. `run.sh release` generates,
compiles and applies. Its allow-list is `RELEASE_TRUSTED`, by default compose's
`log/trusted-compiled.txt`.

With `C5_ADM=1` rows (an `adm` table of reachable externals), the application is
`entry_compiled_at` at `adm`. Its satisfiability premise is met by `Sat<rowid>.v`, from the
compiled `compose/FrontendTable.v` witness `big_nat_satisfiable`. `rows_ok`, `adm_rows` and
`adm_rename` stay hypotheses. Tests: `tests/check_release_adm.py`,
`tests/check_release_witness.py`, `tests/check_frontend.py`.

## The batch (`rows.sh`, `rows.py`)

    . "$COMPCERT_ENV"; OCAMLPATH=... LEAN_IMPORT=... LEAN4EXPORT=... COMPCERT_TREE=... \
      ROWS_JOBS=4 sh audit/bridge/certify/rows.sh <copy> <Module>...

This runs the release application at every in-scope certified row of the named modules, in a
`git clone --shared` copy (the batch replaces `entries.txt` there). The stages are `build`,
`measure`, `select`, `certify`, `generate`, `compose`, `table`, `c0`, `c4`, `c5`, `frontend`
and `release`. A row that fails is refused with its reason, and only a stage failure stops the
batch.

- `ROWS_JOBS`: the worker count.
- `ROWS_ONLY`: a list of `<Module> <function>` rows to keep.
- `ROWS_REQUESTS`: hand-given triples, for a module with no corpus report.
- `CERTIFY_REFUSED`: set by the batch so that one failing instance is refused, not fatal.
- `FRONTEND_HELPERS`: the helper exports for the `frontend` stage.

Tests: `tests/check_rows.py`.

`measure/` is the generality measure. `requests.py rows` lists the requests and `Points.lean`
prints each row's point. `measure.sh --jobs N` runs certify per module under a cap.
`summary.py` gives each row `bridged`, `checked`, `lean only`, `refused` (with its class) or
`failed`. `measure/must-pass.txt` lists the rows that must stay bridged.

## The compilation equation

Stock `Compiler.transf_clight_program E = OK tp` reads 24 `Parameter`s with no Rocq value (the
22 of `frontend/compiler-statement.txt`, `Archi.win64` and `Compopts.debug`). It can be neither
proved nor refuted: `regalloc := fun _ => Error nil` makes it false and the OCaml answers make
it true. Stock Allocation's dataflow solver is sealed by opaque ascription
(`params/TransparentTest.v`: `analyze_is_sealed_fixpoint`, `analyze_at_none`), so no premise
on the Parameters alone gives it either. The method makes CompCert a functor over its
Parameters and proves the equation there, at each row's recorded values:

- `params/functorize.py gen TREE CHUNK OUT.v` reads a pristine CompCert 3.18 tree (each file
  pinned by sha256; no CompCert line is in this repository). It writes `Module Make (PARAMS)`.
  The output repeats only the blocks that read a Parameter (or a repeated name), and every other
  definition stays CompCert's. There are chunks 1-7 in pass order. The sealed solvers
  (Allocation, Liveness, Deadcode, CSE) and Tunneling's union-find are transparent copies.
  `functorize.py remaining` names what is left at a row. Tests:
  `tests/check_functorize.py`.
- `params/record-params.py`, `params/CompilerParams.v` and `params/run-row.sh` record ccomp-cert's
  answers (the switches, `more_likely`, `regalloc`, `enumerate_aux`) for one row's compilation.
  They check that recording does not change the `.s` bytes.
- `params/rowgen.py` writes each row's files from `params/rowgen/*.v.in` and the row's line of
  `params/rowgen/rows.txt`. `rowgen.py check-rec` and the regen check compare them with the
  record. `params/release/` holds the generated `ReleaseRow_<M>.v` and `ReleaseBox_<M>.v`, plus
  `Witness.v`.
- `ClightAt.v`, generated by `params/clightat.py`, is Compiler.v at `Make(P)`.
  `params/AsmBridge.v` proves `stock_correct`: for every Clight program, `Make(P)`'s equation
  gives a simulation by CompCert's own `Asm.semantics`, under `Archi.win64 = PARAMS.win64`.
  `params/Endpoint.v` states the endpoint for any row.
- `params/release/ReleaseMake.v` holds `entry_compiled_by` (the front-end theorem at any
  compiler with a simulation proof), `ReleaseAt(P, AB)` with `release_at` and
  `release_checked`, and the non-vacuity instance `ReleaseAtStock`. Each row's
  `ReleaseRow_<M>.v` is a one-line instance at `Make(Row)`.
- Checks: `params/check-c4link.sh` (with `params/c4link-block.sh`; it checks that the pinned
  export is c4's `E` by reflexivity and compiles the release rows), `params/check-at.sh`,
  `params/check-asmbridge.sh`, `params/check-acciter.sh` (`params/AccIter.v`),
  `params/check-t4.sh` (the row sets `params/t4` and `params/t4q1`). The Box stage is
  `params/boxc.sh` and `params/box-export.sh`. It imports, in fail mode, a Lean module under
  `params/release/` that imports every entry certificate, and it compiles a row's
  `ReleaseBox_<M>.v`.

## `--emit-certificate C`

This writes, per bridged request, `C/<tag>.lean`, which restates the equations certify's
kernel checked, closed over the run's constants. It also writes a `C/<tag>.json` manifest
(sha256 of the module, tool and bytes). The files are staged per run. They are published under
the `flock` of `C/.lock` only when the run exits 0 and a fresh Lean process elaborates every
file. `entry/mkentry.py` writes a row's entry certificate module
`LeanCodegenEntryCertificate.<tag>`, and `entry/check.sh` checks it. `module/` holds the calls
form of one row. Tests: `tests/check_certificate.sh`.

## Results

- Release record at the 14 rows Certify1-14: each row has its conditional theorem, its Lean
  run theorem bound to its premise, the five checks and its release application, with 0
  assumptions outside the allow-list. No row has every premise discharged. `Box Runs` is a
  hypothesis at every row (Box 0 of 14; 0 of 29 at the row sets t4 and t4q1), and the stock
  compilation equation is open at every row (0 of 14; 0 of 29).
- `Make(Row)`'s equation holds at 14 of 14 rows (one program per row, at the row's recorded
  Parameters) and at WrapOf's export (`e30_at_rowC`). `ReleaseRow_<M>.v` uses it, with `Box`
  and `Archi.win64 = false` as hypotheses. Each `<tag>_release_row` has 87 assumptions, 0 of them
  outside `trusted-compiled.txt`. `entries.txt` also has row 15, `Certify15_usePick`, whose
  release files are generated the same way.
- Batch: over the 635 in-scope rows, the release application was measured at 90 rows and
  compiles at 30. 0 rows have the assembly theorem with every premise discharged.
- Certificates: the 14 rows are published. 13 fragment rows have entry certificates, and
  `addOne` uses the calls form, which only Lean checks.

## Limits

- A total only at `GeneratedRuntime` or the dispatcher, or with arguments in memory, is
  refused. `compose/ContractEntry.v` is that route.
- `entry_check` admits every external function. The conclusion is `entry_behaves`, with the Asm
  premises of `ShortPath.v`.
- A `UInt64`/`USize` result gives only its low 32 bits as the exit word, and a float result is
  refused.

## Trusted

See `docs/TRUST.md` and `compose/trusted-assumptions.txt`. On top of the front end's items:

- The recorded-parameter compiler. The recording module that `params/record-params.py` adds to
  ccomp-cert logged the answers the OCaml oracles gave. `more_likely_key` matches the OCaml key (compared case by case by
  `tests/check_record_params.py`). `record-params.py` turned the log into the row terms.
- `Archi.win64 = false`: the configuration boundary (ccomp-cert is built for x86_64 Linux).
- Lean's kernel and its three axioms for the Lean side. rocq-lean-import for the imported
  statements, and lean4export for the exported ones.
