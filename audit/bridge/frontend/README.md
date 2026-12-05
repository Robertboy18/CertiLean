# The front end: ccomp's own Clight program, exported and compared

This directory connects the bridge's Clight program (the program `program_of_lean` converts
from an imported Lean entry) to the assembly that the installed CompCert 3.18 `ccomp` writes
for the emitted C file. It has three parts:

- `ccomp-cert`, a `ccomp` that also exports the Clight program it compiles, and the checks
  that it writes the same assembly as `ccomp` (`diff-asm.sh`);
- Rocq theorems for every program that relate two Clight programs that differ by names,
  temporaries, tags, local variables, composite tables and function kinds (C4, C5, T3);
- one theorem per entry kind (`compose/FrontendEntry.v`), applied once per row of the entry
  tables by `c5.sh --table`.

## ccomp-cert and where the program is taken

    ccomp-cert -export-clight X.v [the other options of ccomp] X.c

writes to `X.v`, with `clightgen`'s printer (`export/ExportClight.ml`), the program that
`Compiler.transf_c_program` hands to `Compiler.transf_clight_program`: the output of
`SimplExpr.transl_program`, before `SimplLocals`. That function first applies the extracted
`print print_Clight` (`PrintClight.print_if`, which returns its argument), and
`apply-export-clight.py` adds a hook after `print_if` that only reads the program. So `X.v` is
the argument of `transf_clight_program` in the run that writes the `.s` file. This is the
program of `audit/compcert/ClightBackendSemantics.v` (`lean_transf_clight_program_correct`,
about `Clight.semantics1`). `clightgen` itself runs `SimplLocals` and does not give it.

`build-ccomp-cert.sh` copies the built stock tree `STOCK` to `CERT` (both required), runs
`apply-export-clight.py` on two files (`cfrontend/PrintClight.ml`, `driver/Driver.ml`), checks
that every other source file of the copy has the stock bytes, rebuilds the OCaml extraction
and installs `bin/ccomp-cert` with a `compcert.ini` whose `stdlib_path` is the stock one.
There is no patch file, because CompCert is under the INRIA Non-Commercial License and a patch
carries its context lines. The script holds our 27 inserted lines and one anchor per insertion.
It checks the sha256 of each file before and after editing, and it writes nothing if a hash
differs or an anchor does not match exactly one line.

## Files

    apply-export-clight.py, build-ccomp-cert.sh   build ccomp-cert (above)
    EmitFiles.lean        the emitted C files of ToneOf, ExitSeven, EmptyByte, CallChain, WrapOf
    EmitRows.lean         the C file of each row of certify/entries.txt, from certify's recording
    diff-asm.sh           the assembly checks (below); also writes the C0 include forms
    wrap-main.py          C0: the wrapper and its include form; --check, --test, --include
    wrap-run.sh           C0: build, check, compile, link and run both forms
    typedef_names.py      the name table for c4.py (lean.h's untagged composites by typedef)
    c4.py, c4.sh          C4: the export against program_of_lean's program
    c5.sh                 C5: the row theorems; --table for every row; module mode (diagnostics)
    entries.txt           the generated entry table (`c4.py entries`)
    certify-must-pass.txt the rows of certify/entries.txt that `c5.sh --table` must cover
    compiler-statement.txt the assumptions of Compiler.transf_clight_program's statement
    c7.py, c7.sh, c7/     C7: the literal objects that ccomp rejects
    tests/                c5-wrong-row.sh, wrap-run-duplicate.sh
    rocq/                 the Rocq files named in the sections below

## diff-asm.sh

For each emitted file and two flag sets (`pinned`: `-fno-cse -fno-redundancy -DNDEBUG
-DLEAN_COMPCERT` with `audit/fixtures/compcert-include` and the adapted `lean.h`; `default`:
the same without the two `-fno` flags), it runs `ccomp -S`, `ccomp-cert -S` and `ccomp-cert -S
-export-clight X.v`, and checks:

- `asm`: the `.s` files of `ccomp` and `ccomp-cert` are byte-identical;
- `export`: the export run's `.s` file is the same except its `# Command line:` comment;
- `coqc`: `X.v` compiles against the stock tree's `.vo` files.

It writes `build/frontend/diff-asm.txt` and exits 1 if any check fails or is skipped.

## C0: the wrapper

Clight's `initial_state` needs `main : int (void)`, and Lean's emitted `main` is
`int main(int argc, char ** argv)`, which calls `lean_run_main`. The C file of the theorem is
the include form that `wrap-main.py --include CCOMP FLAGS X.c [ENTRY]` writes. It has the
emitted `X.c` included byte for byte (its `main` renamed to `lean_c0_emitted_main` with the
preprocessor), then `int main(void)` that calls it. A file without `main` is followed by
`int main(void) { return (int) ENTRY; }`. ENTRY is one C expression with a constant argument,
so a statement about every argument is a family of wrapper programs, one per argument.
`wrap-main.py` refuses a file that defines or undefines `main`, `lean_run_main` or `run_main`,
that has two emitted `main`s, or whose `main` does not call `lean_run_main` once. It checks the
preprocessed text of the include form against that of `X.c`.

`wrap-main.py` (build mode, `--check`, `--test`) also makes an edited copy whose `main` is the
C text of `zeroParameterMain` (`LeanCodegen/EmitC/ZeroParameterMain.lean`). `--test` runs 12
mutation cases on ExitSeven and 8 on ToneOf. The edited copy is a test only; no theorem is
about it.

`wrap-run.sh` compiles both forms with the installed ccomp, links them with `leanc` and runs
them to their expected exit codes (ToneOf 20, ExitSeven 7, each certify row its own). No link
passes `--allow-multiple-definition`. A row of a toolchain module links against a copy of
the module's archive member with only the shared symbols made weak. Each link checks its map,
and `tests/wrap-run-duplicate.sh` checks that a duplicate symbol fails.

## C4: the export against our program

`c4.sh` compares, in Rocq (`rocq/FrontendCompare.v`), the program ccomp-cert exports with the
program `program_of_lean` converts from the bridge's imported literal, for ToneOf, ExitSeven,
EmptyByte, the C0 wrappers and one wrapper per certify row. The generated `Compare<X>.v` gives
each global a class (`equal`, `temporaries`, `temporaries+skip`, `body`, `signature`, a pair of
kinds, `only-first`, ...). `<x>_differs` states that the two programs are not equal. `c4.py
table` writes `build/frontend/c4/table.md`. No worked module is equal: the differences are
composite tags, lean.h's `static inline` helpers (defined by ccomp, external in ours), ccomp's
builtins, `return 0` at the end of `main`, the order of globals and the numbers ccomp gives
lean.h's untagged composites.

Each class has a theorem for every program and a boolean checker that c4.sh runs:

    rocq/Temps.v    rename_sim, check_temps        renamed temporaries (a permutation)
    rocq/Skip.v     skip_sim, check_norm_sim       Sskip and the grouping of sequences
    rocq/Tags.v     tags_sim, check_tags_sim       composite tags renamed injectively
    rocq/Locals.v   locals_sim, check_locals_sim   parameters and locals renamed
    rocq/Globals.v  globals_sim, check_rn_sim      every identifier renamed by a bijection; traces renamed
    rocq/Cenv.v     cenv_sim                       composite tables that agree where consulted
    rocq/Kinds.v    check_kinds_sound              an external replaced by an internal body (premise: contracts)
    rocq/Public.v   pub_diff_no_sim                no CompCert simulation while public symbols differ

`Globals.v` assumes `ext_rename`: CompCert's two uninterpreted parameters
(`external_functions_sem`, `inline_assembly_sem`) do not depend on the numbering of
identifiers. Because public symbols differ, C5 uses `lean_forward_simulation` (CompCert's
record without `fsim_public_preserved`; `rocq/LeanSim.v`).

## T3: the run transport

- `rocq/Transport.v`: `run_transport`, `run_transport_all` and `run_transport_adm`. A
  terminating run of `p` is a run of `q`, for every pair of programs that agree on the
  definitions reachable from `main`. This holds for a run with no external call, for any run
  when no reachable function is external or runs a builtin, and at a table `A` of admitted
  externals whose rows meet `row_ok`. The injection and `Mem.inject` of the initial memories
  are built, not assumed.
- `rocq/Inject.v`: reachability from `main` and its checker (sound). `rocq/InjectCall.v`:
  CompCert's builtins through an injection. `rocq/InjectCounter.v`: `weak_inject_false`, two
  counterexamples to a weaker external-call premise.
- `rocq/TransportCheck.v`: the transport at the checker (`common_reach_b`, `noext_b`,
  `adm_ext_b`), the entry chain (`chain_adm_b`, `chain_terminates_adm`), the C0 main
  (`MainCall`, `MainCheck`) and the renaming of globals at a table (`NoExtRn`).
- `rocq/Main.v`: `main_vacuous`. An export without an `int (void)` main simulates no run, so
  bare ExitSeven, ToneOf and EmptyByte are refused and their wrappers are used.
- `rocq/C5.v`: `c5_compose` and `c5_terminates`, from our program to the export's assembly.

## The entry theorem

`compose/FrontendEntry.v` holds the theorem for every imported entry `e`, every three Clight
programs `Eall`, `Ern`, `E`, every two renamings and every Asm program `tp`:

- `entry_compiled_adm` (at a table `A` and a list `rows`). Its premises are `Box (Entry.Runs e)`
  and the boolean checks `entry_check_b`, `entry_chain_adm_b`, `Tags.check_tags`,
  `Globals.check_rn` and `side_b && adm_ext_b`. It also takes `row_ok` at `rows`,
  `incl A (map fst rows)`, `Globals.ext_rename_at`, and the compilation equation
  `Compiler.transf_clight_program E = OK tp`. Conclusion: `Terminates E0 (entry_word e)` is the
  only behaviour of `Asm.semantics tp`. CompCert's simulation and determinacy are used inside;
  they are not premises.
- `entry_compiled`: its corollary at `A = nil`, `rows = nil` (tier 1: no external call and no
  builtin reachable).

`compose/FrontendTable.v` states it at ContractEntry's contract runtime of a table
(`entry_compiled_table`). It shows the premises satisfiable at a nonempty table
(`table_premises_satisfiable`, `big_nat_satisfiable`). `compose/WrapOfComparison.v` proves
`row_ok`, `ext_sim`, `ext_rename_at` and `adm_ext_b` at WrapOfWrap's five externals, under
premises about `external_functions_sem`. `wrapof_premises_satisfiable` meets them at a
concrete semantics. It also shows that a comparison premise in CompCert's own form is false at
that export.

## c5.sh: the rows

`c5.sh X F` checks one row. `c5.sh --table [FILE]` checks every row of `entries.txt` and of
`audit/bridge/certify/entries.txt` (FILE: a test table alone). For each row it rebuilds the
include form and checks it byte for byte against the file c4.sh exported. It generates
`build/frontend/c4/Entry<X>_<F>.v`, which proves each boolean premise by computation
(`lazy`/`vm_compute`). Lean's binary numerals are rewritten one at a time, because the
imported `Nat` is unary. It also generates `Compiled<X>_<F>.v`, one application of
`entry_compiled`, and `PA_`/`LOC_` files whose `Print Assumptions` must be within
`compose/trusted-assumptions.txt` and `compiler-statement.txt`. A table run fails on duplicate
identities, a must-pass line that names no row, or any reached row that fails (must-pass or
not; `tests/c5-wrong-row.sh` checks this). Module mode (`c5.sh [X]`) only prints diagnostics.

With `C5_ADM=1`, a row whose `noext_b` is false is generated at its table
`adm := reach_ext E_rn` and applies `entry_compiled_at`. It is off by default, and
`certify/release.py` reads only the plain form.

compose/run.sh runs these as must-pass blocks: `C0 wrappers` (diff-asm.sh, wrap-run.sh),
then `front end at every row` (c4.sh, `c5.sh --table`, the `cmp` of each row's compiled C
against the export, and `audit/bridge/scripts/check_premises.py` over the PA_ logs).

## C7: literal objects outside ccomp's C

Lean writes each simple ground declaration as a static literal object whose last member is a
flexible array. ccomp rejects each such object that the file uses ("initializer element is not
a compile-time constant"). It also rejects each one with an empty initializer `{}`, used or
not. `lake exe certify --compcert` stops with the reason `literal outside ccomp's C` (exit 1)
when the recording's C file has one. The rule is `rejected`/`refuse?` in
`LeanCodegenCertify/Literals.lean`. `c7.sh` checks the rule against ccomp itself (4 checks, 6
with `PREVIOUS_TWICE`). `c7.py` runs ccomp on each emitted file of
the corpus's repository modules and on `c7/Spellings.c` and requires that the rejected lines are
the rule's lines (`c7/Lines.lean`). `certify --compcert` must refuse `c7/LiteralMain.lean`.
Of the 31 corpus repository modules, 20 have rejected lines in their whole emitted files. The
only one with `main` (ExitSeven) has none in the recording of `main`.

## Running

    STOCK=... CERT=... audit/bridge/frontend/build-ccomp-cert.sh
    audit/bridge/frontend/diff-asm.sh
    audit/bridge/frontend/wrap-run.sh
    OCAMLPATH=... LEAN_IMPORT=... COMPCERT_TREE=... BRIDGE_BUILD=build/compose audit/bridge/frontend/c4.sh
    (same variables) audit/bridge/frontend/c5.sh --table

- `OCAMLPATH`, `LEAN_IMPORT` (rocq-lean-import), `COMPCERT_TREE` (CompCert 3.18) and
  `BRIDGE_BUILD` (where the bridge was compiled; `build/bridge/certify/compose` for the certify
  rows) are read by c4.sh and c5.sh.
- `C5_JOBS`: worker processes for c4.sh and `c5.sh --table` (default 4, 1 to 8). The output
  is the same for every count.
- `C5_MODULE`: the Lean module of a certify row checked at its wrapper.
- `C5_CERTIFY_TABLE`, `C5_MUST_LIST`: replace the certify table and the must-pass list (tests).
- `C5_ADM=1`: the admitted-externals form (above).
- `PREVIOUS_TWICE`: c7.sh's directory of an earlier run to compare byte for byte.

## Results

- diff-asm.sh: the `asm`, `export` and `coqc` checks hold on the five emitted files, the C0
  wrappers and the certify rows' files, at both flag sets.
- C4: every class has a checker that holds on the worked modules.
- Rows: `entries.txt` has one row (ToneOfWrap at argument 1). ExitSevenWrap is no row: its run
  reaches 16 externals or builtins, and ExitSeven has no `Entry`. Each of the 15 rows of
  `certify/entries.txt` is in `certify-must-pass.txt`. Each row theorem covers one program;
  `entry_compiled` covers every tier-1 entry.
- What stays a premise at every row: `Box (Entry.Runs e)` (proved in Lean, imported as a
  hypothesis) and the compilation equation `Compiler.transf_clight_program E = OK tp`, whose
  statement assumes the names in `compiler-statement.txt`. This is an open decision, not a
  trusted item. `audit/bridge/certify/README.md` describes how the equation is discharged at a
  functorized compiler.

## Trusted items

See also `docs/TRUST.md` and `compose/trusted-assumptions.txt`.

- CompCert's C front end before Clight: the preprocessor, `cparser/`, the elaborator and
  `cfrontend/C2C.ml`. They are unverified in CompCert too. The program is taken after
  `SimplExpr`, so its proof is not used.
- `ExportClight` (`clightgen`'s printer) prints the OCaml value as a Rocq term that denotes the
  same program.
- Extraction and the OCaml runtime: the extracted `transf_clight_program` computes what the
  Rocq function computes.
- Our inserted lines in `apply-export-clight.py` write the value they are given. diff-asm.sh
  checks that the `.s` files are unchanged.
- The Rocq axioms in `Print Assumptions`: proof irrelevance and functional extensionality (for
  `Locals.v`), CompCert's `external_functions_sem`/`inline_assembly_sem` parameters and
  `Archi.win64`.
- As for every CompCert result: `Asmexpand`, `PrintAsm`, the assembler and the linker. That the
  installed ccomp writes the assembly of `tp` is not a Rocq statement; diff-asm.sh is the
  evidence.
