#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# The regressions of certify --bridge (audit/bridge/certify/README.md, "Tests"):
#
#   audit/bridge/certify/tests/run.sh [<certify binary>]
#
# The binary is .lake/build/bin/certify unless given; the Lake build must have
# LeanCodegenTest.Codegen.Forged.  Each check prints PASS or FAIL with the reason, or NOT RUN
# with the reason (entries, below); the last line counts them, and the script exits 1 when one
# fails or is not run.  Work files and logs: build/bridge/certify/tests/.
#
# stale: the .olean of stale/v0/BridgeStale.lean (value returns 0) is on the search path while
#   certify --bridge BridgeStale.value uint32:3 runs on stale/v1/BridgeStale.lean (value returns
#   1): the bridge module would import that .olean (Bridge.moduleEnvironment), whose value returns
#   0 at every argument, so the request is refused with the reason (BridgeStale.value is not the
#   constant of the .olean), the run exits non-zero and writes no module.
# forged: the .olean of forged/BridgeForged.lean, whose value.codegen.returns states the result
#   7 and is added under debug.skipKernelTC with a proof the kernel never checks, is on the search
#   path while certify --bridge BridgeForged.value uint32:3 runs on that source: the request is
#   refused with the reason, or the module states the word of BridgeForged.value applied (the
#   run statement comes from the total, not from the return theorem); never the word 7.
# wide: certify --bridge on BridgeWide.mix (a UInt64 result) and BridgeWide.grow (a USize result)
#   of wide/BridgeWide.lean, whose C functions return a long type: both are proved at every
#   argument, with the word Word64.toInt .i32 .signed of the 64-bit result (its low 32 bits) and
#   the kernel's check of the premise converted, written to the bridge module (exit 0); and on
#   BridgeWide.pick (a Nat result, the tagged word lean_box(n) at the pointer return type
#   lean_object *), proved from its total by entry_runs_of_value_total with the word
#   Word64.toInt .i32 .signed of taggedWord (pick a) and the kernel's check of the premises value
#   and converted. As the Rocq Entry has no return type field, each of the three has
#   its entry at the point, the kernel's check of runsAtPoint and the entry line with the C call
#   and the int of the low 32 bits: mix at (uint64_t)4294967298u gives 7 (3 * (2^32 + 2) + 1 =
#   3 * 2^32 + 7), grow at (uint32_t)7 gives 7, pick at (uint8_t)1 gives 81 (lean_box(40)), and
#   the summary counts the three with the Rocq entry (before, the line "not exported: ..."
#   marked them lean only). wide-float:
#   --bridge on BridgeWide.one (a Float result) is refused with the reason, exits non-zero and
#   writes no module.
# partial: --bridge on BridgeWide.grow and BridgeWide.one in one run of
#   BridgeWide: one is refused and grow is bridged, and the module is written with grow's
#   declarations alone (publication per request), as the partial module BridgePartial.BridgeWide
#   at BridgePartial/BridgeWide.olean, with no BridgeCertify/BridgeWide.olean: the
#   run exits 1 and says that the module is written with the 1 bridged request, the
#   bridge theorems are grow's, the stage lines come in the order check, summary, transfer, axiom
#   check of the module, wrote, published, the four before wrote saying that the module is not
#   written yet, and a Lean file that imports BridgePartial.BridgeWide checks
#   BridgeWide.grow.codegen.bridge.runs.
# unpublished: --bridge on BridgeWide.grow alone with a read-only
#   bridge directory that has a writable .lock (made before the chmod, so that the lock of
#   Bridge.withLock is taken and the removals of Bridge.invalidate succeed), so the write of the
#   module fails after every check: the run exits 1, its log has the check, summary, transfer and
#   axiom-check lines, each saying that the module is not written yet, and no wrote or published
#   line, the error says BridgeCertify.BridgeWide is not written, and no file but .lock is there.
# unlockable: the same request with a read-only bridge directory without .lock,
#   so the lock file cannot be opened: Bridge.invalidate, which certify's main calls before
#   anything else, fails, and the run exits 1 with exactly one line certify --bridge: <error>;
#   BridgeCertify.BridgeWide is not written, no bridge line (it stops before any check), no
#   uncaught exception, and the directory stays empty.
# unlockable-certificate: the same request with --emit-certificate, in two runs
#   whose one directory is read-only without .lock and whose other holds an output of an earlier
#   run: (a) the certificate directory read-only, an earlier BridgeCertify/BridgeWide.olean in the
#   bridge directory; (b) the bridge directory read-only, an earlier certificate, entry certificate
#   and manifest of BridgeWide.grow in the certificate directory. certify's main tries both
#   removals (Bridge.invalidate, Certificate.invalidate), so each run exits 1 with exactly one line
#   certify --bridge: <error>; BridgeCertify.BridgeWide is not written that names the .lock of its
#   read-only directory, no bridge line, no uncaught exception, the read-only directory empty and
#   no earlier output left in the other.
# private: certify --bridge BridgePrivate.half uint32:6 on private/BridgePrivate.lean, whose
#   half is private (the constant _private.BridgePrivate.0.BridgePrivate.half, its certificates
#   named after it): the request names it without the prefix, and the bridge finds the
#   certificates under the constant (Bridge.Request.constant), phase V accepts them (they have
#   half's own private prefix, ownPrivate), the kernel checks BridgePrivate.half.codegen.bridge.runs,
#   pointResult_eq and runsAtPoint, certify prints the entry at the point (the C call at
#   (uint32_t)6 and the int 3) and the summary counts it with the Rocq entry, and the module is
#   written (exit 0). A failure of the entry at the point refuses the request (exit 1).
# generate: generate.py on the logs of the cases wide
#   (BridgeWide.grow, a USize result, and BridgeWide.pick, a Nat result) and private
#   (BridgePrivate.half, a UInt32 result): one Rocq instance and one entry per row, Certify1_grow,
#   Certify2_pick and Certify3_half, and two (theorem, statement) pairs per row in rocq/bind.txt,
#   b.runs : b.Runs (H3) and BridgeCertifyEntry.<name>_runs : <name>_Runs,
#   which compose.sh's evidence.py bind command binds (with the .olean of
#   BridgeCertify.BridgePrivate and of BridgeCertify.BridgeWide); the export of compose.sh takes
#   each row's b.Runs, its point literals and <name>_Runs as roots, and no constant of a return
#   type field (b.size, b.signedness, b.attr: certify defines none).
# private-forged: certify --bridge on BridgePrivateForged.secret and
#   BridgePrivateForged.other of private/BridgePrivateForged.lean, private functions with theorems
#   of True named like their total certificates, secret's under its own private prefix and other's
#   under another module's: both are refused in phase V (secret's theorem does not state the
#   generated total; other's is private under a foreign prefix), the run exits non-zero and
#   writes no module.
# rejected: --bridge on LeanCodegen.Tactic.ForgedTests.increment, which certify rejects, exits
#   non-zero, prints the reason (V (validation)) and writes no module.
# axiom: --bridge on assumed (its certificates in the module proved from the axiom bogus) and on
#   source (certified) of LeanCodegenTest.Codegen.Forged: assumed is refused with the reason;
#   source is refused at the .olean of the module (the module would import it, and its forged
#   certificates are not those certify generates); the run exits non-zero and writes no module.
# environment: a run that writes the bridge module of BridgeStale, then a run that fails at the
#   environment step (its .olean replaced by a file that is no .olean): the second run exits
#   non-zero and leaves no bridge module.
# unit: lake env lean tests/LeanCodegenTest/CompCert/Bridge.lean (the agreement check on a
#   conflicting imported constant, the axiom check, and the output of failed runs: an
#   environment-step failure and an injected write failure leave no module, and the axioms of
#   entry_runs_of_total and entry_runs_of_value_total) elaborates without an error.
# wordsize: certify --bridge on BridgeWordSize.ret (the USize result of
#   LeanCodegenTest.Corpus.Random.sample05) at uint32:0,uint8:0 and BridgeWordSize.arg (sample29,
#   a USize argument compared with 4294967295, over sample00) at usize:0,usize:0 of
#   wordsize/BridgeWordSize.lean: Lean's kernel reduces neither value at the point to a numeral
#   (System.Platform.numBits is opaque), and the bridge's natValue gives each with an equation by
#   the cases of System.Platform.numBits_eq; the kernel checks runs, pointResult_eq and
#   runsAtPoint of both, the entry lines are the C calls at (uint32_t)0,(uint8_t)0 with the int 200
#   and at (size_t)0,(size_t)0 with the int 1, the summary counts 2 bridged with the Rocq entry and
#   0 refused, and the module is written (exit 0).
# wordsize-unit: lake env lean audit/bridge/certify/tests/wordsize/WordSizeUnit.lean
#   elaborates without an error: natValue gives USize.toNat 200 and the UInt64 of a comparison of
#   the USize 0 with 4294967295 with an equation (kernel checked, with its axioms), refuses
#   USize.toNat 4294967296 (0 at 32 bits, 4294967296 at 64 bits) with both values, and gives
#   UInt32.toNat 5 by the kernel's reduction; scalarValue gives .usize (USize.toUInt64 200) with an
#   equation and .uint32 7 by the kernel's reduction; the values of RandomSeed9.sample25 (0)
#   and sample66 (199) at their points by natValue's second search (arithValue?), each with an
#   equation, and USize 4294967295 + 1 (0 at 32 bits, 4294967296 at 64 bits) refused.
# wordsize-parts: certify --bridge on BridgeWordSizeParts.parts (the
#   USize result of RandomSeed9.sample25) at uint16:0 and BridgeWordSizeParts.nested (sample66, a
#   UInt64 result that compares a USize argument) at usize:0,usize:0 of
#   wordsize/BridgeWordSizeParts.lean, where
#   natValue's first search splits the word size's cases at 2 ^ numBits (two values) and
#   exceeds the recursion depth, and its second search (arithValue?) gives 0 and 199 with an
#   equation; the kernel checks runs, pointResult_eq and runsAtPoint of both, the entry lines are
#   the C calls at (uint16_t)0 with the int 0 and at (size_t)0,(size_t)0 with the int 199, and the
#   summary counts 2 bridged with the Rocq entry and 0 refused (exit 0).
# wordsize-docs: lean audit/bridge/certify/tests/wordsize/
#   WordSizeDocs.lean, with the bridge module that wordsize wrote on the search path, prints for
#   each of the six literals pointArguments, pointResult and pointWord of BridgeWordSize.ret and
#   BridgeWordSize.arg whether the kernel's reduction proves the value at the point equal to it
#   (Kernel.isDefEq) and the literal's docstring: the docstring says "the kernel reduces" exactly
#   where the reduction proves it, "is equal to by a theorem, not by the kernel's reduction" with
#   System.Platform.numBits_eq where it does not, and both kinds occur among the six.
# measure: python3 audit/bridge/certify/measure/test_summary.py: the summary
#   of the generality measure counts every requested row (a row after a truncated points file
#   fails), counts a request of two overlapping batches once (and rejects batches that request
#   other rows of a module), tells a refusal (exit 1 with the bridge summary) from a run that
#   did not complete (the cap; exit 1 with no refusal), and counts a request bridged only in a
#   run that published its module (`wrote <module> to <path>` and the file, at exit 0 or at exit
#   1 next to a refusal), checked in a run that refused another request and wrote no module
#   .
# jobs: tests/jobs.sh, the certify stage of run.sh at CERTIFY_JOBS 1, 2 and 4 with a stub
#   lake and a stub certify in a scratch tree (no Lean): the same lines, exit status and files at 4
#   as at 1 with and without a failed module, no call after a failure, 0, 9 and x refused.
# release: tests/check_release.py, the release record (release.py) on scratch trees
#   in the layout of c5.sh's row files (no Lean, no Rocq): every row's conditional theorem checked;
#   coqc's first error in the tags lemma (first failing premise tags, rn and noext not checked) and
#   in the word lemma (no premise fails); a row not reached and a row with no Lean entry; a stale
#   .vo; a Lean theorem with no axiom line; a stale summary over a raw log with an
#   outside axiom, a changed allow-list, stale inputs (a newer Compare .vo, step.ndjson, a changed
#   source, no .glob, an unresolved library, a newer Lean import) and no raw log; a proved
#   compilation equation (discharged by its name, the assembly theorem still conditional); the
#   inconsistencies (exit 2) of a misstated lemma, an Admitted, a Lean axiom outside propext,
#   Classical.choice and Quot.sound, and an entry of another constant; no
#   premise labelled discharged without the name of its Qed proof; and the release
#   application: --generate (the rows with the five checks only, each theorem with exactly the
#   hypotheses Box Runs and the compilation equation, FrontendEntry.entry_compiled at exactly the
#   five lemmas), --apply (checked; a compile error, an outside axiom, an edited, missing,
#   uncompiled or stale file fail with exit 3) and run.sh release itself with a stub rocq;
#   the Lean evidence of evidence.py run, and the bind of evidence.py bind over the real
#   bind_statement.py (no bind log, another step, other pairs, an edited or forged log: not bound;
#   the producer refuses an axiom, another closure, another type and a changed .olean).
# release-adm: tests/check_release_adm.py, the release record's admitted-call
#   form (release.py, ADM) at c5.sh's own C5_ADM=1 text on check_release.py's scratch tree (no Lean,
#   no Rocq): the statements, entry_compiled_at at adm, rows_ok, adm_rows and adm_rename open in the
#   assembly theorem, the Release and Sat files, the satisfiability witness at FrontendTable.v (and
#   no witness when Sat does not compile or FrontendTable.v differs), and the refusals.
# release-witness: tests/check_release_witness.py, the satisfiability witness
#   of the admitted-call form from compiled evidence only (release.py adm_witness, --witness) on
#   fabricated compose work directories (no Lean, no Rocq): accepted when fresh; a missing artifact,
#   a stale one (the source's sha256, a .vo, .glob, library or log out of date) and an assumption
#   outside the list refused, the premises satisfiable at the row only at the fresh witness.
# frontend: tests/check_frontend.py, generate.py --frontend (the row compose on
#   through the front-end phase, frontend.sh; no Lean, no Rocq): the Require closure of FrontendTable.v
#   at this tree's compose/run.sh (its order, none of the files loop, run.sh's sed edits), and on a
#   fabricated tree frontend.sh's text, the generator's refusals and frontend.sh itself with a stub
#   rocq (ok; a helper source not the one read, no ImportStep.vo, a missing Frontend library, a
#   compile or Print Assumptions failure refused); run.sh frontend, the stage that rows.sh runs between
#   c5 and release (not run with no admitted-call row; generate.py and frontend.sh with one; a
#   FRONTEND_HELPERS that is no directory refused).
# rows: tests/check_rows.py, the release batch's rows.py on a scratch work directory
#   (no Lean, no Rocq): select keeps the in-scope bridged rows at their points; summary gives each
#   in-scope row its first failing stage (certify --bridge with its class, export, front end, c5
#   instance, release) and `compiled` only at a checked release application; (option
#   (b)) a row of refused.tsv refused at export with its class and detail, one count line per
#   module, rows.py refusal's counts, families and class ("needs unsafe-hierarchy import
#   flags" when every unlisted flag is one), and generate.py's compose.sh assumption loop on stub
#   Rocq logs: with CERTIFY_REFUSED the failing instance refused and the other checked, without it
#   the failure.
# import tail: tests/check_import_tail.py, compose/import_tail.sh on a fixture export
#   and ImportStep.v filled in (no Lean, no Rocq): unchanged with no constant of roots/lists.sh after
#   the LIMITS line, split exactly at the three of a UInt64 and USize batch, two or no last imports
#   refused.
# literal: tests/check_literal.py, generate.py's instance of BridgeWide.mix at
#   uint64:4294967298 and BridgeWide.grow at uint32:4294967295 against their small points (no Lean,
#   no Rocq): one text at every value of the point, end_to_end's four field equations eq_refl of the
#   literal constants, the point only in entry_checked and the joined theorem's first argument.
# c5chain: tests/check_c5chain.py, the Entry file
#   that audit/bridge/frontend/c5.sh generates for a row, plain and C5_ADM=1 (no Rocq; 8 generated
#   cases, 2 refused probe outputs): <t>_chain by lazy short of uint64_of_lean, UInt64.ofNat and
#   Lean.double, rewrite ?Memory.uint64_ofNat_match, bin_lits (N_of_Nat_double and Expr.N_of_Nat_succ
#   once per numeral) and vm_compute, Qed, at C5_ADM=1 one variable per distinct binary UInt64
#   numeral, and no ENTRY_CHAIN Eval; c4.py entry at 5 synthetic Entry .out files
#   (with no ENTRY_CHAIN line and an empty Entry .vo, `chain_b assumed (compiled earlier ...)`,
#   never `chain_b true`); 17 changes of c5.sh's text that fail.
# c4num: tests/check_c4num.py, the Compare file that audit/bridge/frontend/c4.sh
#   generates for a module (no Rocq; --rocq also checks the Ltac on fixture
#   literals): one variable and one substitution per distinct binary UInt64 numeral of the input,
#   at zero, one non-maximal and two distinct numerals (sample101's) and with:F; a probe that lists
#   a value twice or prints no NUMERALS fails the module.
# signed: tests/check_signed.py, the expected int of a certify row (no Rocq;
#   --rocq also compiles c5.sh's <t>_word steps at -1 and -2^31):
#   release.py's one signed-result policy (expected_int; expected.py on the command line) against
#   Bridge.lean's printer, release.py at a mixed table (-1, 0, 42 and four malformed rows: exit 1,
#   the three rows checked, generated and applied, each malformed row refused alone), rows.py's
#   release line, c5.sh's int check and <t>_word statement (Integers.Int.repr (-1)),
#   c5-wrong-row.sh's wrong int.
# functorize: tests/check_functorize.py, params/functorize.py's split of a repeated
#   Section on a synthetic file pair (no CompCert file, no Rocq): which declarations stay the
#   installed module's constants and which are repeated (16 cases; 27: deps,
#   row 3, nested modules, the re-import of a Require Export).
# clightat: tests/check_clightat.py, params/clightat.py's ClightAt.v from the
#   CompCert 3.18 tree $COMPCERT_TREE (no Rocq): the
#   text after the header is the one Rocq checked (its sha256), the header records the
#   pinned sha256 of driver/Compiler.v, no params/ClightAt.v is committed, and a changed source, a
#   missing or twice-matched anchor, a rule that does not apply and a file from another source
#   are refused; `gen OUT.v` reads $COMPCERT_TREE, and .gitignore names both paths (15 cases).
# certificate: tests/check_certificate.sh, certify --emit-certificate on
#   BridgeWide.grow (a module without certify_codegen): exit 0, the file imports
#   LeanCodegen.Tactic.Codegen.Certify and BridgeWide alone (the constants of certify's own run
#   replaced by their values) and elaborates in a fresh consumer, and it is published with its
#   manifest (the file's sha256, the request, the module's source and .olean, the tool, the
#   consumer's result); then a run at the same directory that also requests BridgeWide.one (refused)
#   exits 1 and leaves neither the certificate nor the manifest, nor a staged file.  Then
#   four checks, one per part of check_certificate.sh, each at its own work directory:
#   certificate (its cases written and failed), certificate-entry (entry: a row of the fragment),
#   certificate-calls (calls: the calls form) and certificate-module (module and module-pin: the
#   module form and its committed row).
# concurrent: tests/check_concurrent.sh, two runs of certify --emit-certificate
#   on one tag at one directory at once (twin/TwinA.lean and twin/TwinB.lean define Twin.value
#   differently): each run stages in its own .staging/<pid>-<nonce>, every update of the
#   directory holds the flock of <directory>/.lock, each published certificate has the sha256 of
#   its own run's consumer record (scenarios together, ordered), and changed staged bytes are
#   refused at the publication while the other run's certificate and manifest stay (tamper).
# entries: tests/check_entries.py, the entries of the default requests against the Lean names of
#   the last run.sh all.  It needs that run's output directory build/bridge/certify (entries.txt,
#   entries/BridgeCertifyEntries.lean, log/certify-*.log; compose/run.sh runs this script after
#   run.sh all): without build/bridge/certify/entries.txt it is not run, its NOT RUN line says
#   so, and it is never counted as a pass.
# box-status: tests/check_box_status.py, the Box files' compile
#   status (params/rowgen.py's ATTEMPTS): regen-check at params/ exits 0 with 0 diff lines; each
#   t4q1 ReleaseBox file names its job's attempt and its stop before check_sound;
#   with no attempt record the text says no Rocq compile was tried and regen-check exits 1; a
#   changed, unrecorded, other-export, passed or unreadable log is refused (no Lean, no Rocq).
# module-row: tests/check_module_row.py, the record of the certify row
#   of the module form (module/certs.txt): LeanCodegenTest.Codegen.Calls.usePick, which calls pick
#   twice, its entry certificate (the route EntryCheck.Route.module, runs by EntryCheck.check_sound),
#   its pin and the copy of its certify log; a changed byte of the certificate or the log, an extra
#   file, a missing row and a certificate of the calls form's check are refused (no Lean, no Rocq);
#   tests/check_certificate.sh's module-pin regenerates the certificate and compares it.
# boxc-reuse: tests/check_boxc_reuse.sh, params/boxc.sh's reuse of an
#   fe stage by a row job on a fixture with every compile stubbed: with BOXC_C0=job a hit (the same
#   manifest) runs no C0, ALL or C4 step, makes no root and takes the fe stage's ALL and C4 byte for
#   byte; a miss (one certify bridge module changed) builds both; with C0 from the compose the same;
#   a tree that is not the compose's commit but for params/, tests/ and *.md is refused
#   (no Lean, no Rocq, no CompCert).
#
# Groups and CERTIFY_TESTS_JOBS (SPEED P2).  The checks run in groups, each in its own
#   subshell (its own variables and exit, and its own stop of set -e) with its own .olean directory
#   build/bridge/certify/tests/olean/<group> on the search path of its certify and lean runs, its
#   own logs and bridge directories (named after its checks, as above) and its own result file:
#   stale (stale, then environment, which changes the .olean of BridgeStale in turn), forged, wide
#   (wide, wide-float, partial, unpublished, unlockable and unlockable-certificate, at one .olean of
#   BridgeWide), private, generate (after wide and private: it reads their logs), private-forged,
#   rejected, axiom, unit, wordsize, wordsize-parts, wordsize-unit, wordsize-docs (after wordsize:
#   it reads its bridge module and .olean), certificate, certificate-entry, certificate-calls,
#   certificate-module (the four parts of check_certificate.sh, which share no file, SPEED
#   P3), concurrent, and each check without Lean (measure to entries).  CERTIFY_TESTS_JOBS=<n> (1 to
#   8, default 1): at 1 the groups run one after the other in this order; at n a pool runs up to n
#   certify runs at once (concurrent counts 2, as it runs two), the longest groups first (the times
#   of a run at 4 jobs, below).  At every n the lines of
#   each group (build/bridge/certify/tests/pool/<group>.out) are printed in this order, so the lines
#   (TIME_ aside), the files and the exit status are those of a run at 1.  A group that stops (an
#   .olean that does not compile, or set -e) prints its lines and the line FAIL <group>: the group
#   stopped ..., counted as a failure; the other groups still run.
set -eu

root=$(cd "$(dirname "$0")/../../../.." && pwd)
cd "$root"
certify=${1:-$root/.lake/build/bin/certify}
tests=$root/audit/bridge/certify/tests
work=$root/build/bridge/certify/tests
pool_jobs=${CERTIFY_TESTS_JOBS:-1}
case $pool_jobs in [1-8]) ;; *) echo "certify/tests/run.sh: CERTIFY_TESTS_JOBS=$pool_jobs, not 1 to 8"; exit 1 ;; esac
rm -rf "$work"
mkdir -p "$work/olean" "$work/pool"
lean_path=$(lake env printenv LEAN_PATH)
# pass <case>, fail <case> <reason>: the PASS or FAIL line, and the result in the file $result of the
# running group (the last line counts the results of every group).
pass() { echo "PASS $1"; echo "pass $1" >> "$result"; }
fail() { echo "FAIL $1: $2"; echo "fail $1" >> "$result"; }

# run <name> <directory> <arguments>...: certify in <directory> with the .olean directory $ol of
# the running group on the search path; the exit code in $code, the output in $work/<name>.log.
run() {
  name=$1
  directory=$2
  shift 2
  code=0
  (cd "$directory" && LEAN_PATH="$ol:$lean_path" \
    /usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB "$certify" "$@") > "$work/$name.log" 2>&1 || code=$?
  echo "$name: exit $code, $(grep '^TIME_' "$work/$name.log" | tail -1)"
  grep '^bridge \|^certify --bridge\|^wrote ' "$work/$name.log" || true
}

# olean <directory> <module>: the .olean of <directory>/<module>.lean in the group's $ol.
olean() {
  LEAN_PATH="$lean_path" lean -R "$1" -o "$ol/$2.olean" "$1/$2.lean" > "$work/olean-$2.log" 2>&1 ||
    { cat "$work/olean-$2.log"; echo "the .olean of $1/$2.lean: FAILED"; exit 1; }
}

# stages <log> <module>: the stage lines of the log in their order, and the number of those
# before the write that say the module is not written yet.
stages() {
  awk -v m="$2" '
    /^check of / { s = "check" } /^bridge summary: / { s = "summary" } /^bridge module: / { s = "transfer" }
    index($0, "axiom check of " m ": ") == 1 { s = "axioms" } /^wrote / { s = "wrote" } /^published: / { s = "published" }
    s != "" { printf "%s ", s; if (s != "wrote" && s != "published" && $0 ~ /; (checked, )?(transferred, )?the module is not written yet$/) n++; s = "" }
    END { printf "%d\n", n }' "$1"
}

# unlockable_certificate <part> <exit> <read-only directory>: the reason that part <part> fails,
# or nothing.
unlockable_certificate() {
  log=$work/unlockable-certificate-$1.log
  lines=$(grep -c '^certify --bridge: .*; BridgeCertify[.]BridgeWide is not written$' "$log" || true)
  if [ "$2" -ne 1 ]; then
    echo "($1): exit $2, not 1"
  elif [ "$lines" -ne 1 ]; then
    echo "($1): $lines lines certify --bridge: <error>; BridgeCertify.BridgeWide is not written, not 1"
  elif ! grep '^certify --bridge: ' "$log" | grep -qF "$3/.lock"; then
    echo "($1): the failure line does not name $3/.lock"
  elif grep -q 'uncaught exception' "$log"; then
    echo "($1): an uncaught exception"
  elif grep -q '^bridge ' "$log"; then
    echo "($1): a bridge line (bridge module: or another): the run did not stop before the checks"
  elif [ -n "$(ls -A "$3")" ]; then
    echo "($1): a file is left in the read-only directory: $(ls -A "$3" | tr '\n' ' ')"
  fi
}

# The groups (start, below): each runs in its own subshell, with its own .olean directory $ol and
# result file $result.

g_stale() {
  olean "$tests/stale/v0" BridgeStale
  run stale "$tests/stale/v1" --bridge BridgeStale.value uint32:3 --bridge-dir "$work/stale" BridgeStale
  if [ "$code" -eq 0 ]; then
    fail stale "exit 0: the bridge module states the run of BridgeStale.value of the stale .olean"
  elif ! grep -q '^bridge BridgeStale.value: refused: at the .olean of BridgeStale: .*the first BridgeStale[.]value' \
      "$work/stale.log"; then
    fail stale "no refusal naming BridgeStale.value of the stale .olean"
  elif [ -e "$work/stale/BridgeCertify" ]; then
    fail stale "a bridge module is written"
  else
    pass stale
  fi

  # environment: the .olean of stale/v1/BridgeStale.lean replaces the stale one, and
  # certify --bridge BridgeStale.value uint32:3 writes the bridge module (exit 0); then that .olean
  # is replaced by a file that is no .olean, the next run fails at the environment step
  # (Bridge.moduleEnvironment does not import), exits non-zero and leaves no bridge module of the
  # first run (Bridge.invalidate runs before every step).
  olean "$tests/stale/v1" BridgeStale
  run written "$tests/stale/v1" --bridge BridgeStale.value uint32:3 --bridge-dir "$work/environment" BridgeStale
  written_code=$code
  echo "no .olean" > "$ol/BridgeStale.olean"
  run environment "$tests/stale/v1" --bridge BridgeStale.value uint32:3 --bridge-dir "$work/environment" BridgeStale
  if [ "$written_code" -ne 0 ] || ! grep -q '^wrote BridgeCertify.BridgeStale to ' "$work/written.log"; then
    fail environment "the first run did not write the bridge module (exit $written_code)"
  elif [ "$code" -eq 0 ]; then
    fail environment "exit 0 at an .olean that does not import"
  elif ! grep -q '^certify --bridge: the .olean of BridgeStale does not import' "$work/environment.log"; then
    fail environment "no failure at the environment step"
  elif [ -e "$work/environment/BridgeCertify/BridgeStale.olean" ] ||
      [ -n "$(find "$work/environment/BridgeCertify" -maxdepth 1 -name 'BridgeStale.olean.*.part')" ]; then
    fail environment "the bridge module of the first run is left in place"
  else
    pass environment
  fi
}

g_forged() {
  olean "$tests/forged" BridgeForged
  run forged "$tests/forged" --bridge BridgeForged.value uint32:3 --bridge-dir "$work/forged" BridgeForged
  if grep -q '^bridge BridgeForged.value: every argument of .*word [^,]*[^0-9]7[^0-9]' "$work/forged.log"; then
    fail forged "the bridge states the word 7 of the forged return theorem"
  elif grep -q '^bridge BridgeForged.value: refused: ' "$work/forged.log" && [ "$code" -ne 0 ] &&
      [ ! -f "$work/forged/BridgeCertify/BridgeForged.olean" ]; then
    pass forged
  elif [ "$code" -eq 0 ] &&
      grep -q '^bridge BridgeForged.value: every argument of .*word fun a => [^,]*BridgeForged[.]value a' \
        "$work/forged.log"; then
    pass forged
  else
    fail forged "neither refused with a reason nor the word 0 (exit $code)"
  fi
}

g_wide() {
  olean "$tests/wide" BridgeWide
  run wide "$tests/wide" --bridge BridgeWide.mix uint64:4294967298 --bridge BridgeWide.grow uint32:7 \
    --bridge BridgeWide.pick uint8:1 --bridge-dir "$work/wide" BridgeWide
  wide_missing=
  # the word is pretty-printed over several lines: its pattern is matched on the joined log
  tr '\n' ' ' < "$work/wide.log" > "$work/wide.joined"
  for g in mix grow pick; do
    # pick returns lean_object *, printed (CType.struct <lean_object> { }).pointer { }
    if [ $g = pick ]; then word='[^,]*taggedWord [^,]*BridgeWide[.]pick a[^,]*'
      type='[^,]*CType[.]struct [^,]*[.]pointer ' typename='a pointer type'
    else word="[^,]*BridgeWide[.]$g a[^,]*" type='[^,]*CType[.]long ' typename=CType.long; fi
    grep -q "bridge BridgeWide[.]$g: every argument of [^,]*, word fun a => [^,]*Word64[.]toInt [^,]*IntSize[.]i32 [^,]*Signedness[.]signed $word, $type" \
      "$work/wide.joined" || wide_missing="$wide_missing [$g: the word Word64.toInt .i32 .signed of $g a at $typename]"
    # The entry at the point, the C call and the int of the low 32 bits of the result
    case $g in
      mix) call='(uint64_t)4294967298u' int=7 ;;
      grow) call='(uint32_t)7' int=7 ;;
      pick) call='(uint8_t)1' int=81 ;;
    esac
    for line in "^bridge BridgeWide[.]$g: entry [A-Za-z0-9_]*BridgeWide_$g[(]$call[)] $int: Entry[.]Runs at BridgeWide[.]$g[.]codegen[.]bridge[.]pointArguments, " \
        "^kernel checked BridgeWide[.]$g[.]codegen[.]bridge[.]converted " \
        "^kernel checked BridgeWide[.]$g[.]codegen[.]bridge[.]runs " \
        "^kernel checked BridgeWide[.]$g[.]codegen[.]bridge[.]runsAtPoint " \
        "^check of BridgeWide[.]$g at the [.]olean of BridgeWide"; do
      grep -q "$line" "$work/wide.log" || wide_missing="$wide_missing [$line]"
    done
  done
  grep -q '^kernel checked BridgeWide[.]pick[.]codegen[.]bridge[.]value ' "$work/wide.log" ||
    wide_missing="$wide_missing [the premise value of pick]"
  if [ "$code" -ne 0 ]; then
    fail wide "exit $code"
  elif [ -n "$wide_missing" ]; then
    fail wide "missing lines:$wide_missing"
  elif grep -q '^bridge BridgeWide[.][a-z]*: not exported: ' "$work/wide.log"; then
    fail wide "a request is not exported"
  elif ! grep -q '^bridge summary: 3 bridged, 0 refused; each bridged request with the Rocq entry at the point; ' \
      "$work/wide.log"; then
    fail wide "the summary does not count the three requests with the Rocq entry"
  elif ! grep -q '^wrote BridgeCertify.BridgeWide to ' "$work/wide.log"; then
    fail wide "no bridge module written"
  else
    pass wide
  fi
  run wide-float "$tests/wide" --bridge BridgeWide.one uint32:1 --bridge-dir "$work/wide-float" BridgeWide
  if [ "$code" -eq 0 ]; then
    fail wide-float "exit 0"
  elif ! grep -q '^bridge BridgeWide[.]one: refused: ' "$work/wide-float.log"; then
    fail wide-float "no refusal of the Float result with a reason"
  elif [ -e "$work/wide-float/BridgeCertify" ]; then
    fail wide-float "a bridge module is written"
  else
    pass wide-float
  fi
  run partial "$tests/wide" --bridge BridgeWide.grow uint32:7 --bridge BridgeWide.one uint32:1 \
    --bridge-dir "$work/partial" BridgeWide
  printf 'import BridgePartial.BridgeWide\n#check @BridgeWide.grow.codegen.bridge.runs\n' \
    > "$work/partial-import.lean"
  imported=0
  LEAN_PATH="$work/partial:$ol:$lean_path" lean "$work/partial-import.lean" \
    > "$work/partial-import.log" 2>&1 || imported=$?
  partial_stages=$(stages "$work/partial.log" BridgePartial.BridgeWide)
  if [ "$code" -ne 1 ]; then
    fail partial "exit $code, not 1"
  elif ! grep -q '^bridge BridgeWide[.]one: refused: ' "$work/partial.log"; then
    fail partial "no refusal of BridgeWide.one with a reason"
  elif ! grep -q '^check of BridgeWide[.]grow at the [.]olean of BridgeWide' "$work/partial.log"; then
    fail partial "no check of BridgeWide.grow at the .olean"
  elif ! grep -q '^bridge summary: 1 bridged, 1 refused (BridgeWide[.]one); ' "$work/partial.log"; then
    fail partial "the summary does not count 1 bridged and 1 refused"
  elif ! grep -q '^wrote BridgePartial.BridgeWide to ' "$work/partial.log" ||
      [ ! -f "$work/partial/BridgePartial/BridgeWide.olean" ]; then
    fail partial "the partial module of the bridged request is not written"
  elif [ -e "$work/partial/BridgeCertify/BridgeWide.olean" ]; then
    fail partial "a partial run wrote the complete module BridgeCertify/BridgeWide.olean"
  elif ! grep -q '^certify --bridge: 1 of the 2 requests refused; BridgePartial[.]BridgeWide is written with the 1 bridged ones$' \
      "$work/partial.log"; then
    fail partial "no line saying that the partial module is written with the bridged request"
  elif ! grep '^bridge theorems: ' "$work/partial.log" | grep -q 'BridgeWide[.]grow[.]codegen[.]bridge[.]runs' ||
      grep '^bridge theorems: ' "$work/partial.log" | grep -q 'BridgeWide[.]one[.]'; then
    fail partial "the bridge theorems are not grow's alone"
  elif ! grep -qx 'published: BridgeWide[.]grow in BridgePartial[.]BridgeWide' "$work/partial.log"; then
    fail partial "no line saying that BridgeWide.grow alone is published"
  elif [ "$partial_stages" != "check summary transfer axioms wrote published 4" ]; then
    fail partial "the stage lines are \"$partial_stages\", not check summary transfer axioms wrote published with 4 saying the module is not written yet"
  elif [ "$imported" -ne 0 ]; then
    head -20 "$work/partial-import.log"
    fail partial "the written module does not import with BridgeWide.grow.codegen.bridge.runs (exit $imported)"
  else
    pass partial
  fi

  # unpublished: the write fails after every check (a read-only bridge directory whose .lock is
  # writable, so that the lock is taken); the log of the run up to the transfer and the axiom check,
  # and nothing written.
  mkdir -p "$work/unpublished"
  : > "$work/unpublished/.lock"
  chmod 555 "$work/unpublished"
  writable=0
  if touch "$work/unpublished/probe" 2> /dev/null; then rm -f "$work/unpublished/probe"; writable=1; fi
  run unpublished "$tests/wide" --bridge BridgeWide.grow uint32:7 --bridge-dir "$work/unpublished" BridgeWide
  chmod 755 "$work/unpublished"
  unpublished_stages=$(stages "$work/unpublished.log" BridgeCertify.BridgeWide)
  if [ "$writable" -ne 0 ]; then
    fail unpublished "the read-only directory is writable (run as root?): the write cannot fail"
  elif [ "$code" -ne 1 ]; then
    fail unpublished "exit $code, not 1"
  elif ! grep -q '^bridge module: imports BridgeWide, ' "$work/unpublished.log"; then
    fail unpublished "no transfer line"
  elif [ "$unpublished_stages" != "check summary transfer axioms 4" ]; then
    fail unpublished "the stage lines are \"$unpublished_stages\", not check summary transfer axioms with 4 saying the module is not written yet"
  elif ! grep -q '^certify --bridge: .*; BridgeCertify[.]BridgeWide is not written$' "$work/unpublished.log"; then
    fail unpublished "no one line certify --bridge: <error>; BridgeCertify.BridgeWide is not written"
  elif [ -n "$(ls -A "$work/unpublished" | grep -vx '[.]lock')" ]; then
    fail unpublished "a file is left in the bridge directory: $(ls -A "$work/unpublished" | grep -vx '[.]lock' | tr '\n' ' ')"
  else
    pass unpublished
  fi

  # unlockable: a read-only bridge directory without .lock, so the lock of Bridge.withLock
  # cannot be opened: certify's main stops at Bridge.invalidate, before any check, with the one
  # failure line, and nothing is written.
  mkdir -p "$work/unlockable"
  chmod 555 "$work/unlockable"
  writable=0
  if touch "$work/unlockable/probe" 2> /dev/null; then rm -f "$work/unlockable/probe"; writable=1; fi
  run unlockable "$tests/wide" --bridge BridgeWide.grow uint32:7 --bridge-dir "$work/unlockable" BridgeWide
  chmod 755 "$work/unlockable"
  unlockable_lines=$(grep -c '^certify --bridge: .*; BridgeCertify[.]BridgeWide is not written$' "$work/unlockable.log" || true)
  if [ "$writable" -ne 0 ]; then
    fail unlockable "the read-only directory is writable (run as root?): the lock cannot fail"
  elif [ "$code" -ne 1 ]; then
    fail unlockable "exit $code, not 1"
  elif [ "$unlockable_lines" -ne 1 ]; then
    fail unlockable "$unlockable_lines lines certify --bridge: <error>; BridgeCertify.BridgeWide is not written, not 1"
  elif grep -q 'uncaught exception' "$work/unlockable.log"; then
    fail unlockable "an uncaught exception"
  elif grep -q '^bridge ' "$work/unlockable.log"; then
    fail unlockable "a bridge line (bridge module: or another): the run did not stop before the checks"
  elif [ -n "$(ls -A "$work/unlockable")" ]; then
    fail unlockable "a file is left in the bridge directory: $(ls -A "$work/unlockable" | tr '\n' ' ')"
  else
    pass unlockable
  fi

  # unlockable-certificate: with --emit-certificate, one directory read-only without .lock
  # and an output of an earlier run in the other: certify's main tries both removals, stops before
  # any check with the one failure line, and leaves no earlier output. (a) the certificate
  # directory is read-only; (b) the bridge directory is.
  u=$work/unlockable-certificate
  mkdir -p "$u/a/bridge/BridgeCertify" "$u/a/certificate" "$u/b/bridge" "$u/b/certificate"
  : > "$u/a/bridge/BridgeCertify/BridgeWide.olean"
  for extension in lean entry.lean json; do : > "$u/b/certificate/BridgeWide_2e_grow.$extension"; done
  chmod 555 "$u/a/certificate" "$u/b/bridge"
  writable=0
  for directory in "$u/a/certificate" "$u/b/bridge"; do
    if touch "$directory/probe" 2> /dev/null; then rm -f "$directory/probe"; writable=1; fi
  done
  run unlockable-certificate-a "$tests/wide" --bridge BridgeWide.grow uint32:7 --bridge-dir "$u/a/bridge" \
    --emit-certificate "$u/a/certificate" BridgeWide
  code_a=$code
  run unlockable-certificate-b "$tests/wide" --bridge BridgeWide.grow uint32:7 --bridge-dir "$u/b/bridge" \
    --emit-certificate "$u/b/certificate" BridgeWide
  code_b=$code
  chmod 755 "$u/a/certificate" "$u/b/bridge"
  reason=$(unlockable_certificate a "$code_a" "$u/a/certificate")
  [ -n "$reason" ] || reason=$(unlockable_certificate b "$code_b" "$u/b/bridge")
  if [ "$writable" -ne 0 ]; then
    fail unlockable-certificate "a read-only directory is writable (run as root?): the lock cannot fail"
  elif [ -n "$reason" ]; then
    fail unlockable-certificate "$reason"
  elif [ -n "$(find "$u/a/bridge" -type f ! -name .lock)" ]; then
    fail unlockable-certificate "(a): an earlier output is left in the bridge directory: $(find "$u/a/bridge" -type f ! -name .lock | tr '\n' ' ')"
  elif [ -n "$(ls -A "$u/b/certificate" | grep -vx '[.]lock')" ]; then
    fail unlockable-certificate "(b): an earlier output is left in the certificate directory: $(ls -A "$u/b/certificate" | grep -vx '[.]lock' | tr '\n' ' ')"
  else
    pass unlockable-certificate
  fi
}

g_private() {
  olean "$tests/private" BridgePrivate
  run private "$tests/private" --bridge BridgePrivate.half uint32:6 --bridge-dir "$work/private" BridgePrivate
  if [ "$code" -ne 0 ]; then
    fail private "exit $code"
  elif ! grep -q '^kernel checked BridgePrivate[.]half[.]codegen[.]bridge[.]runs ' "$work/private.log"; then
    fail private "no kernel check of BridgePrivate.half.codegen.bridge.runs"
  elif ! grep -q '^kernel checked BridgePrivate[.]half[.]codegen[.]bridge[.]pointResult_eq ' "$work/private.log"; then
    fail private "no kernel check of BridgePrivate.half.codegen.bridge.pointResult_eq"
  elif ! grep -q '^kernel checked BridgePrivate[.]half[.]codegen[.]bridge[.]runsAtPoint ' "$work/private.log"; then
    fail private "no kernel check of BridgePrivate.half.codegen.bridge.runsAtPoint"
  elif ! grep -q '^bridge BridgePrivate[.]half: entry [A-Za-z0-9_]*BridgePrivate_half[(](uint32_t)6[)] 3: Entry[.]Runs at BridgePrivate[.]half[.]codegen[.]bridge[.]pointArguments, ' \
      "$work/private.log"; then
    fail private "no entry line with the C call at (uint32_t)6 and the int 3"
  elif ! grep -q '^bridge BridgePrivate[.]half: \(tier 1\|calls\): ' "$work/private.log"; then
    fail private "no tier line"
  elif ! grep -q '^bridge summary: 1 bridged, 0 refused; each bridged request with the Rocq entry at the point; ' \
      "$work/private.log"; then
    fail private "the summary does not count the entry at the point"
  elif ! grep -q '^wrote BridgeCertify.BridgePrivate to ' "$work/private.log"; then
    fail private "no bridge module written"
  else
    pass private
  fi
}

# generate.py on the logs of wide and private (the layout of run.sh's work directory).
g_generate() {
  mkdir -p "$work/generate/log"
  cp "$work/wide.log" "$work/generate/log/certify-BridgeWide.log"
  cp "$work/private.log" "$work/generate/log/certify-BridgePrivate.log"
  code=0
  python3 audit/bridge/certify/generate.py "$work/generate" entry_runs_arguments \
    BridgeWide BridgeWide.grow uint32:7 BridgeWide BridgeWide.pick uint8:1 \
    BridgePrivate BridgePrivate.half uint32:6 > "$work/generate.log" 2>&1 || code=$?
  cat "$work/generate.log"
  # the roots of the export: the line before the redirection to step.ndjson
  roots=" $(grep -B1 '^  > "$work/out/step.ndjson" 2> ' "$work/generate/compose.sh" | head -1) "
  generate_missing=
  for g in BridgeWide.grow:Certify1_grow BridgeWide.pick:Certify2_pick BridgePrivate.half:Certify3_half; do
    for c in "${g%%:*}.codegen.bridge.Runs" "${g%%:*}.codegen.bridge.word" "${g%%:*}.codegen.bridge.pointWord" \
        "BridgeCertifyEntry.${g#*:}_Runs"; do
      echo "$roots" | grep -q " $c " || generate_missing="$generate_missing [$c not a root]"
    done
  done
  for m in BridgePrivate BridgeWide; do
    grep -q '^python3 audit/bridge/certify/evidence.py bind --name certify ' "$work/generate/compose.sh" &&
      grep -q -- "--olean BridgeCertify.$m=\"\$root/build/bridge/certify/lean/BridgeCertify/$m.olean\"" \
        "$work/generate/compose.sh" || generate_missing="$generate_missing [no evidence.py bind of BridgeCertify.$m]"
  done
  ! grep -q 'codegen[._]bridge[._]\(size\|signedness\|attr\)\b' "$work/generate/compose.sh" "$work/generate/rocq/"*.v ||
    generate_missing="$generate_missing [a return type field asked for]"
  if [ "$code" -ne 0 ]; then
    fail generate "exit $code"
  elif [ "$(cd "$work/generate/rocq" && ls Certify*.v | tr '\n' ' ')" != "Certify1_grow.v Certify2_pick.v Certify3_half.v " ]; then
    fail generate "the Rocq instances are not one per row: $(ls "$work/generate/rocq" | tr '\n' ' ')"
  elif [ "$(cat "$work/generate/rocq/bind.txt")" != "BridgeWide.grow.codegen.bridge.runs BridgeWide.grow.codegen.bridge.Runs BridgeCertify.BridgeWide
BridgeCertifyEntry.Certify1_grow_runs BridgeCertifyEntry.Certify1_grow_Runs BridgeCertifyEntries
BridgeWide.pick.codegen.bridge.runs BridgeWide.pick.codegen.bridge.Runs BridgeCertify.BridgeWide
BridgeCertifyEntry.Certify2_pick_runs BridgeCertifyEntry.Certify2_pick_Runs BridgeCertifyEntries
BridgePrivate.half.codegen.bridge.runs BridgePrivate.half.codegen.bridge.Runs BridgeCertify.BridgePrivate
BridgeCertifyEntry.Certify3_half_runs BridgeCertifyEntry.Certify3_half_Runs BridgeCertifyEntries" ]; then
    fail generate "the bind pairs are not two per row: $(tr '\n' ';' < "$work/generate/rocq/bind.txt")"
  elif [ "$(cut -d' ' -f2 "$work/generate/entries.txt" | tr '\n' ' ')" != "BridgeWide.grow BridgeWide.pick BridgePrivate.half " ]; then
    fail generate "the entries are not one per row: $(cut -d' ' -f2 "$work/generate/entries.txt" | tr '\n' ' ')"
  elif ! grep -q '^entry BridgeWide[.]grow: BridgeCertifyEntry[.]Certify1_grow [A-Za-z0-9_]*BridgeWide_grow[(](uint32_t)7[)] 7 ' "$work/generate.log" ||
      ! grep -q '^entry BridgeWide[.]pick: BridgeCertifyEntry[.]Certify2_pick [A-Za-z0-9_]*BridgeWide_pick[(](uint8_t)1[)] 81 ' "$work/generate.log"; then
    fail generate "no entry line of grow (7) and pick (81)"
  elif [ -n "$generate_missing" ]; then
    fail generate "$generate_missing"
  else
    pass generate
  fi
}

g_private_forged() {
  olean "$tests/private" BridgePrivateForged
  run private-forged "$tests/private" --bridge BridgePrivateForged.secret uint32:3 \
    --bridge BridgePrivateForged.other uint32:3 --bridge-dir "$work/private-forged" BridgePrivateForged
  if [ "$code" -eq 0 ]; then
    fail private-forged "exit 0"
  elif ! grep -q '^bridge BridgePrivateForged[.]secret: refused: BridgePrivateForged[.]secret is not certified: V (validation): .*BridgePrivateForged[.]secret[.]codegen[.]total' \
      "$work/private-forged.log"; then
    fail private-forged "no refusal of secret in phase V naming its forged total"
  elif ! grep -q '^bridge BridgePrivateForged[.]other: refused: BridgePrivateForged[.]other is not certified: V (validation): .*BridgePrivateForged[.]other[.]codegen[.]total exists but is private' \
      "$work/private-forged.log"; then
    fail private-forged "no refusal of other's certificate under a foreign private prefix"
  elif [ -e "$work/private-forged/BridgeCertify" ]; then
    fail private-forged "a bridge module is written"
  else
    pass private-forged
  fi
}

g_rejected() {
  forged=LeanCodegen.Tactic.ForgedTests
  run rejected "$root/tests" --bridge $forged.increment uint32:5 --bridge-dir "$work/rejected" \
    LeanCodegenTest.Codegen.Forged
  if [ "$code" -eq 0 ]; then
    fail rejected "exit 0"
  elif ! grep -q "^bridge $forged.increment: refused: $forged.increment is not certified: V (validation): " \
      "$work/rejected.log"; then
    fail rejected "no refusal with the reason of the verdict"
  elif [ -e "$work/rejected/BridgeCertify" ]; then
    fail rejected "a bridge module is written"
  else
    pass rejected
  fi
}

g_axiom() {
  forged=LeanCodegen.Tactic.ForgedTests
  run axiom "$root/tests" --bridge $forged.assumed uint32:5 --bridge $forged.source uint32:5 \
    --bridge-dir "$work/axiom" LeanCodegenTest.Codegen.Forged
  if [ "$code" -eq 0 ]; then
    fail axiom "exit 0"
  elif ! grep -q "^bridge $forged.assumed: refused: $forged.assumed is not certified: V (validation): .*bogus" \
      "$work/axiom.log"; then
    fail axiom "no refusal of assumed with the reason of the verdict"
  elif ! grep -q "^bridge $forged.source: refused: at the .olean of LeanCodegenTest.Codegen.Forged: .*the kinds or the values differ" \
      "$work/axiom.log"; then
    fail axiom "no refusal of source at the .olean (its forged certificates)"
  elif [ -e "$work/axiom/BridgeCertify" ]; then
    fail axiom "a bridge module is written"
  else
    pass axiom
  fi
}

g_unit() {
  code=0
  timeout 900 lake env lean tests/LeanCodegenTest/CompCert/Bridge.lean > "$work/unit.log" 2>&1 || code=$?
  if [ "$code" -eq 0 ]; then pass unit; else head -20 "$work/unit.log"; fail unit "exit $code"; fi
}

# wordsize: certify --bridge on BridgeWordSize.ret (Random.sample05, a USize
# result) and BridgeWordSize.arg (Random.sample29, a USize argument compared with 4294967295) of
# wordsize/BridgeWordSize.lean, whose values at the point the kernel does not reduce
# (System.Platform.numBits is opaque).
g_wordsize() {
  olean "$tests/wordsize" BridgeWordSize
  run wordsize "$tests/wordsize" --bridge BridgeWordSize.ret uint32:0,uint8:0 \
    --bridge BridgeWordSize.arg usize:0,usize:0 --bridge-dir "$work/wordsize" BridgeWordSize
  wordsize_missing=
  for g in ret arg; do
    case $g in
      ret) call='(uint32_t)0,(uint8_t)0' int=200 ;;
      arg) call='(size_t)0,(size_t)0' int=1 ;;
    esac
    for line in "^bridge BridgeWordSize[.]$g: entry [A-Za-z0-9_]*BridgeWordSize_$g[(]$call[)] $int: Entry[.]Runs at BridgeWordSize[.]$g[.]codegen[.]bridge[.]pointArguments, " \
        "^kernel checked BridgeWordSize[.]$g[.]codegen[.]bridge[.]runs " \
        "^kernel checked BridgeWordSize[.]$g[.]codegen[.]bridge[.]pointResult_eq " \
        "^kernel checked BridgeWordSize[.]$g[.]codegen[.]bridge[.]runsAtPoint "; do
      grep -q "$line" "$work/wordsize.log" || wordsize_missing="$wordsize_missing [$line]"
    done
  done
  if [ "$code" -ne 0 ]; then
    fail wordsize "exit $code"
  elif [ -n "$wordsize_missing" ]; then
    fail wordsize "missing lines:$wordsize_missing"
  elif grep -q '^bridge BridgeWordSize[.][a-z]*: \(refused\|not exported\): ' "$work/wordsize.log"; then
    fail wordsize "a request is refused or not exported"
  elif ! grep -q '^bridge summary: 2 bridged, 0 refused; each bridged request with the Rocq entry at the point; ' \
      "$work/wordsize.log"; then
    fail wordsize "the summary does not count the two requests with the Rocq entry"
  elif ! grep -q '^wrote BridgeCertify.BridgeWordSize to ' "$work/wordsize.log"; then
    fail wordsize "no bridge module written"
  else
    pass wordsize
  fi
}

# wordsize-parts: certify --bridge on BridgeWordSizeParts.parts
# (RandomSeed9.sample25, 0) and BridgeWordSizeParts.nested (RandomSeed9.sample66, 199) of
# wordsize/BridgeWordSizeParts.lean, whose values natValue finds by its second search (arithValue?).
g_wordsize_parts() {
  olean "$tests/wordsize" BridgeWordSizeParts
  run wordsize-parts "$tests/wordsize" --bridge BridgeWordSizeParts.parts uint16:0 \
    --bridge BridgeWordSizeParts.nested usize:0,usize:0 --bridge-dir "$work/wordsize-parts" BridgeWordSizeParts
  parts_missing=
  for g in parts nested; do
    case $g in
      parts) call='(uint16_t)0' int=0 ;;
      nested) call='(size_t)0,(size_t)0' int=199 ;;
    esac
    for line in "^bridge BridgeWordSizeParts[.]$g: entry [A-Za-z0-9_]*BridgeWordSizeParts_$g[(]$call[)] $int: Entry[.]Runs at BridgeWordSizeParts[.]$g[.]codegen[.]bridge[.]pointArguments, " \
        "^kernel checked BridgeWordSizeParts[.]$g[.]codegen[.]bridge[.]runs " \
        "^kernel checked BridgeWordSizeParts[.]$g[.]codegen[.]bridge[.]pointResult_eq " \
        "^kernel checked BridgeWordSizeParts[.]$g[.]codegen[.]bridge[.]runsAtPoint "; do
      grep -q "$line" "$work/wordsize-parts.log" || parts_missing="$parts_missing [$line]"
    done
  done
  if [ "$code" -ne 0 ]; then
    fail wordsize-parts "exit $code"
  elif [ -n "$parts_missing" ]; then
    fail wordsize-parts "missing lines:$parts_missing"
  elif grep -q '^bridge BridgeWordSizeParts[.][a-z]*: \(refused\|not exported\): ' "$work/wordsize-parts.log"; then
    fail wordsize-parts "a request is refused or not exported"
  elif ! grep -q '^bridge summary: 2 bridged, 0 refused; each bridged request with the Rocq entry at the point; ' \
      "$work/wordsize-parts.log"; then
    fail wordsize-parts "the summary does not count the two requests with the Rocq entry"
  else
    pass wordsize-parts
  fi
}

# wordsize-unit: natValue and scalarValue at the platform word size
# (wordsize/WordSizeUnit.lean, #guard_msgs).
g_wordsize_unit() {
  code=0
  timeout 900 lake env lean audit/bridge/certify/tests/wordsize/WordSizeUnit.lean > "$work/wordsize-unit.log" 2>&1 ||
    code=$?
  if [ "$code" -eq 0 ]; then pass wordsize-unit; else head -20 "$work/wordsize-unit.log"; fail wordsize-unit "exit $code"; fi
}

# wordsize-docs: the docstrings of the six literals at the point of the
# module wordsize wrote, against the kernel's reduction (wordsize/WordSizeDocs.lean).
g_wordsize_docs() {
  code=0
  LEAN_PATH="$work/wordsize:$work/olean/wordsize:$lean_path" timeout 900 \
    lean audit/bridge/certify/tests/wordsize/WordSizeDocs.lean > "$work/wordsize-docs.log" 2>&1 || code=$?
  docs_log=$work/wordsize-docs.log
  docs_lines=$(grep -c ': kernel reduction [a-z]*: ' "$docs_log" || true)
  docs_reduced=$(grep -c ': kernel reduction true: The literal that the kernel reduces `' "$docs_log" || true)
  docs_theorem=$(grep -c ': kernel reduction false: The literal that `[^`]*` is equal to by a theorem, not by the kernel.s reduction: .*System[.]Platform[.]numBits_eq' "$docs_log" || true)
  if [ "$code" -ne 0 ]; then
    head -20 "$docs_log"; fail wordsize-docs "exit $code"
  elif [ "$docs_lines" -ne 6 ]; then
    fail wordsize-docs "$docs_lines lines of the six literals"
  elif [ $((docs_reduced + docs_theorem)) -ne 6 ]; then
    grep ': kernel reduction [a-z]*: ' "$docs_log" | cut -c1-300
    fail wordsize-docs "$docs_reduced reduced and $docs_theorem by a theorem agree with the kernel, of 6"
  elif [ "$docs_reduced" -eq 0 ] || [ "$docs_theorem" -eq 0 ]; then
    fail wordsize-docs "only one kind ($docs_reduced reduced, $docs_theorem by a theorem)"
  else
    pass wordsize-docs
  fi
}

# certificate: tests/check_certificate.sh, certify --emit-certificate on
# BridgeWide.grow published with its manifest after a fresh consumer elaborates it, then a failing
# run at the same directory that leaves neither the certificate nor the manifest.  Then
# a group for each part of check_certificate.sh (they share no file), each at its own
# work directory $work/<check>, log $work/<check>.log: certificate (the cases written and failed),
# certificate-entry, certificate-calls and certificate-module (the cases module and module-pin).
# certificate_part <check> <part>: check_certificate.sh's part <part>, the check <check>.
certificate_part() {
  code=0
  LEAN_PATH="$lean_path" sh "$tests/check_certificate.sh" "$certify" "$work/$1" "$2" \
    > "$work/$1.log" 2>&1 || code=$?
  if [ "$code" -eq 0 ]; then pass "$1"; else cat "$work/$1.log"; fail "$1" "exit $code"; fi
}
g_certificate() { certificate_part certificate written; }
g_certificate_entry() { certificate_part certificate-entry entry; }
g_certificate_calls() { certificate_part certificate-calls calls; }
g_certificate_module() { certificate_part certificate-module module; }

# concurrent: tests/check_concurrent.sh, two certify --emit-certificate runs on
# Twin.value of twin/TwinA.lean and twin/TwinB.lean at the same directory at once: each published
# certificate matches its own run's consumer record, and a run whose staged bytes changed after its
# consumer checked them is refused without removing the other run's publication.
g_concurrent() {
  code=0
  LEAN_PATH="$lean_path" sh "$tests/check_concurrent.sh" "$certify" "$work/concurrent" \
    > "$work/concurrent.log" 2>&1 || code=$?
  if [ "$code" -eq 0 ]; then pass concurrent; else cat "$work/concurrent.log"; fail concurrent "exit $code"; fi
}

# The generality measure's summary (measure/test_summary.py): a truncated points file, overlapping
# batches, a refusal against a failure to complete, a checked request against a published one.
g_measure() {
  code=0
  python3 audit/bridge/certify/measure/test_summary.py > "$work/measure.log" 2>&1 || code=$?
  if [ "$code" -eq 0 ]; then pass measure; else cat "$work/measure.log"; fail measure "exit $code"; fi
}

# CERTIFY_JOBS (run.sh's certify stage in a scratch tree with stubs, tests/jobs.sh).
g_jobs() {
  code=0
  sh audit/bridge/certify/tests/jobs.sh "$work/jobs" > "$work/jobs.log" 2>&1 || code=$?
  if [ "$code" -eq 0 ]; then pass jobs; else cat "$work/jobs.log"; fail jobs "exit $code"; fi
}

# The release record (release.py on scratch trees of c5.sh's row files, tests/check_release.py).
g_release() {
  code=0
  python3 audit/bridge/certify/tests/check_release.py "$work/release" > "$work/release.log" 2>&1 || code=$?
  if [ "$code" -eq 0 ]; then pass release; else cat "$work/release.log"; fail release "exit $code"; fi
}

# The release record's admitted-call form (release.py, ADM, tests/check_release_adm.py).
g_release_adm() {
  code=0
  python3 audit/bridge/certify/tests/check_release_adm.py "$work/release-adm" > "$work/release-adm.log" 2>&1 || code=$?
  if [ "$code" -eq 0 ]; then pass release-adm; else cat "$work/release-adm.log"; fail release-adm "exit $code"; fi
}

# The satisfiability witness from compiled evidence (release.py adm_witness, --witness;
# tests/check_release_witness.py).
g_release_witness() {
  code=0
  python3 audit/bridge/certify/tests/check_release_witness.py "$work/release-witness" > "$work/release-witness.log" 2>&1 || code=$?
  if [ "$code" -eq 0 ]; then pass release-witness; else cat "$work/release-witness.log"; fail release-witness "exit $code"; fi
}

# The front-end phase of the row compose (generate.py --frontend, tests/check_frontend.py).
g_frontend() {
  code=0
  python3 audit/bridge/certify/tests/check_frontend.py "$work/frontend" > "$work/frontend.log" 2>&1 || code=$?
  if [ "$code" -eq 0 ]; then pass frontend; else cat "$work/frontend.log"; fail frontend "exit $code"; fi
}

# The release batch (rows.py select, summary and refusal on a scratch work directory, and
# compose.sh's assumption loop on stub logs, tests/check_rows.py).
g_rows() {
  code=0
  python3 audit/bridge/certify/tests/check_rows.py "$work/rows" > "$work/rows.log" 2>&1 || code=$?
  if [ "$code" -eq 0 ]; then pass rows; else cat "$work/rows.log"; fail rows "exit $code"; fi
}

# The tail of ImportStep.v (compose/import_tail.sh on a fixture export, tests/check_import_tail.py).
g_import_tail() {
  code=0
  python3 audit/bridge/certify/tests/check_import_tail.py "$work/import-tail" > "$work/import-tail.log" 2>&1 || code=$?
  if [ "$code" -eq 0 ]; then pass import-tail; else cat "$work/import-tail.log"; fail import-tail "exit $code"; fi
}

# The instance at large literals (generate.py's text at uint64:4294967298 and uint32:4294967295 and at
# small points, tests/check_literal.py): one text at every value of the point, the
# field equations eq_refl of the literal constants (no Rocq).
g_literal() {
  code=0
  python3 audit/bridge/certify/tests/check_literal.py > "$work/literal.log" 2>&1 || code=$?
  if [ "$code" -eq 0 ]; then pass literal; else cat "$work/literal.log"; fail literal "exit $code"; fi
}

# c5's chain lemma at large UInt64 literals (the Entry file of c5.sh's text, plain and C5_ADM=1,
# tests/check_c5chain.py): the binary rewrite of each Lean numeral before
# vm_compute, no unary lazy of uint64_of_lean (no Rocq).
g_c5chain() {
  code=0
  python3 audit/bridge/certify/tests/check_c5chain.py > "$work/c5chain.log" 2>&1 || code=$?
  if [ "$code" -eq 0 ]; then pass c5chain; else cat "$work/c5chain.log"; fail c5chain "exit $code"; fi
}

# c4's numeral abstraction (tests/check_c4num.py): one section variable per
# distinct binary UInt64 numeral of the input, each substituted with its own value (no Rocq).
g_c4num() {
  code=0
  python3 audit/bridge/certify/tests/check_c4num.py > "$work/c4num.log" 2>&1 || code=$?
  if [ "$code" -eq 0 ]; then pass c4num; else cat "$work/c4num.log"; fail c4num "exit $code"; fi
}

# The expected int of a certify row (release.py's expected_int, audit/bridge/certify/expected.py,
# tests/check_signed.py, ROWS): one signed-result policy in c5.sh, c5-wrong-row.sh
# and release.py, and a mixed table (negative, zero, positive and malformed rows) whose
# well-formed rows go on (no Rocq).
g_signed() {
  code=0
  python3 audit/bridge/certify/tests/check_signed.py > "$work/signed.log" 2>&1 || code=$?
  if [ "$code" -eq 0 ]; then pass signed; else cat "$work/signed.log"; fail signed "exit $code"; fi
}

# The functor generator (params/functorize.py, tests/check_functorize.py): the
# split of a repeated Section on a synthetic file pair (no CompCert file, no Rocq).
g_functorize() {
  code=0
  python3 audit/bridge/certify/tests/check_functorize.py > "$work/functorize.log" 2>&1 || code=$?
  if [ "$code" -eq 0 ]; then pass functorize; else cat "$work/functorize.log"; fail functorize "exit $code"; fi
}

# ClightAt.v generated from CompCert's driver/Compiler.v (params/clightat.py,
# tests/check_clightat.py): anchors, rules and the provenance check (no Rocq).
g_clightat() {
  code=0
  python3 audit/bridge/certify/tests/check_clightat.py > "$work/clightat.log" 2>&1 || code=$?
  if [ "$code" -eq 0 ]; then pass clightat; else cat "$work/clightat.log"; fail clightat "exit $code"; fi
}

# The gate stage of AsmBridge.v and params/rows (params/check-asmbridge.sh, tests/check_asmbridge.py):
# its assumption check fails on an unlisted name, a Parameter in a NOPARAM log,
# a missing log or name, on synthetic logs (no Rocq).
g_asmbridge() {
  code=0
  python3 audit/bridge/certify/tests/check_asmbridge.py > "$work/asmbridge.log" 2>&1 || code=$?
  if [ "$code" -eq 0 ]; then pass asmbridge; else cat "$work/asmbridge.log"; fail asmbridge "exit $code"; fi
}

# The Box files' compile status (params/rowgen.py's ATTEMPTS, tests/check_box_status.py):
# every generated file is the generator's output at the tree (regen-check, fail
# mode), and the status names the record of each Rocq compile attempt, or that none was tried.
g_box_status() {
  code=0
  TMPDIR=$work python3 audit/bridge/certify/tests/check_box_status.py > "$work/box-status.log" 2>&1 || code=$?
  if [ "$code" -eq 0 ]; then pass box-status; else cat "$work/box-status.log"; fail box-status "exit $code"; fi
}

# The record of the certify row of the module form (module/certs.txt, tests/check_module_row.py),
# in fail mode.
g_module_row() {
  code=0
  TMPDIR=$work python3 audit/bridge/certify/tests/check_module_row.py > "$work/module-row.log" 2>&1 || code=$?
  if [ "$code" -eq 0 ]; then pass module-row; else cat "$work/module-row.log"; fail module-row "exit $code"; fi
}

# params/boxc.sh's reuse of an fe stage (BOXC_FE) by a row job, on a stubbed fixture
# (tests/check_boxc_reuse.sh): a hit goes straight to the fe stage's
# ALL and C4, a miss builds them, with C0 in the job and from the compose; a tree not at the compose's
# commit (but for the job's own files) is refused.
g_boxc_reuse() {
  code=0
  TMPDIR=$work bash audit/bridge/certify/tests/check_boxc_reuse.sh > "$work/boxc-reuse.log" 2>&1 || code=$?
  if [ "$code" -eq 0 ]; then pass boxc-reuse; else cat "$work/boxc-reuse.log"; fail boxc-reuse "exit $code"; fi
}

# The oracle keys of the recorder (params/record-params.py, tests/check_record_params.py):
# more_likely, regalloc and enumerate_aux as tables keyed by their arguments, on synthetic
# records, and the OCaml key function against CompilerParams.v's (no CompCert file, no Rocq).
g_record_params() {
  code=0
  python3 audit/bridge/certify/tests/check_record_params.py > "$work/record-params.log" 2>&1 || code=$?
  if [ "$code" -eq 0 ]; then pass record-params; else cat "$work/record-params.log"; fail record-params "exit $code"; fi
}

# The entries of the default requests (audit/bridge/certify/entries.txt, the input of
# audit/bridge/frontend/c5.sh) against the Lean names that run.sh all generated (check_entries.py).
# It needs the output directory of a run.sh all (header, entries).
g_entries() {
  code=0
  if [ ! -f build/bridge/certify/entries.txt ]; then
    echo "NOT RUN entries: it needs the output directory build/bridge/certify of a run.sh all (no build/bridge/certify/entries.txt); not counted as a pass"
    echo "notrun entries" >> "$result"
  else
    python3 audit/bridge/certify/tests/check_entries.py > "$work/entries.log" 2>&1 || code=$?
    if [ "$code" -eq 0 ]; then pass entries; else cat "$work/entries.log"; fail entries "exit $code"; fi
  fi
}

# The groups in the order of their lines (the order of the checks above), and the order in which a
# pool starts them: the longest first (a run at 4 jobs: wide
# 473 s, concurrent 363 s, and of the one certificate group then (1085 s) the cases module 388 s,
# written and failed 259 s, entry 211 s and calls 155 s; a serial run: stale 128 s,
# axiom 89 s, rejected 84 s, the others under a minute), a group that reads another's files right
# after that one.
groups="stale forged wide private generate private_forged rejected axiom unit wordsize wordsize_parts
  wordsize_unit wordsize_docs certificate certificate_entry certificate_calls certificate_module
  concurrent measure jobs release release_adm release_witness frontend rows import_tail literal
  c5chain c4num signed functorize clightat asmbridge box_status module_row boxc_reuse
  record_params entries"
pool_order="wide certificate_module concurrent certificate certificate_entry certificate_calls stale
  axiom rejected forged private generate wordsize wordsize_docs wordsize_parts private_forged
  release jobs asmbridge unit wordsize_unit measure release_adm release_witness frontend rows
  import_tail literal c5chain c4num signed functorize clightat box_status module_row
  boxc_reuse record_params entries"
[ "$(printf '%s\n' $groups | sort)" = "$(printf '%s\n' $pool_order | sort)" ] ||
  { echo "certify/tests/run.sh: the pool order does not have the groups"; exit 1; }

# after <group>: the groups that end before <group> starts (it reads their files).
after() {
  case $1 in
    generate) echo "wide private" ;;
    wordsize_docs) echo wordsize ;;
  esac
}
# weight <group>: the certify runs of <group> at once (at most CERTIFY_TESTS_JOBS).
weight() {
  case $1 in concurrent) w=2 ;; *) w=1 ;; esac
  [ "$w" -le "$pool_jobs" ] || w=$pool_jobs
  echo "$w"
}
# ended <group>: whether <group> has ended (its exit status is written).
ended() { [ -f "$work/pool/$1.code" ]; }
# ready <group>: whether every group that <group> comes after has ended.
ready() {
  for d in $(after "$1"); do ended "$d" || return 1; done
  return 0
}
# load: the weight of the started groups that have not ended.
load() {
  n=0
  for s in $started; do ended "$s" || n=$((n + $(weight "$s"))); done
  echo "$n"
}
# start <group>: g_<group> in the background, in a subshell under set -e, with its .olean directory
# $ol and result file $result; its lines in $work/pool/<group>.out, its exit status in
# $work/pool/<group>.code (written last, by a rename).
start() {
  (
    set +e
    (
      set -e
      ol=$work/olean/$1
      result=$work/pool/$1.result
      mkdir -p "$ol"
      : > "$result"
      "g_$1"
    ) > "$work/pool/$1.out" 2>&1
    echo "$?" > "$work/pool/$1.code.part"
    mv "$work/pool/$1.code.part" "$work/pool/$1.code"
  ) &
  started="$started $1"
}
# show <group>: the lines of an ended group and its results in the counts (a group with no result
# file stopped before its first check: its exit status says so).
passed=0 failed=0 notrun=0
show() {
  cat "$work/pool/$1.out"
  passed=$((passed + $(cat "$work/pool/$1.result" 2> /dev/null | grep -c '^pass ' || true)))
  failed=$((failed + $(cat "$work/pool/$1.result" 2> /dev/null | grep -c '^fail ' || true)))
  notrun=$((notrun + $(cat "$work/pool/$1.result" 2> /dev/null | grep -c '^notrun ' || true)))
  group_code=$(cat "$work/pool/$1.code")
  if [ "$group_code" -ne 0 ]; then
    echo "FAIL $1: the group stopped at exit $group_code after the lines above (work files: $work)"
    failed=$((failed + 1))
  fi
}

started=""
if [ "$pool_jobs" -eq 1 ]; then
  for g in $groups; do
    start "$g"
    wait
    show "$g"
  done
else
  pending=$pool_order
  while [ -n "$pending" ]; do
    next=""
    for g in $pending; do
      if ready "$g" && [ $(($(load) + $(weight "$g"))) -le "$pool_jobs" ]; then next=$g; break; fi
    done
    if [ -z "$next" ]; then sleep 1; continue; fi
    start "$next"
    rest=""
    for g in $pending; do [ "$g" = "$next" ] || rest="$rest $g"; done
    pending=$rest
  done
  wait
  for g in $groups; do show "$g"; done
fi

echo "certify --bridge regressions: $passed passed, $failed failed, $notrun not run"
[ "$failed" -eq 0 ] && [ "$notrun" -eq 0 ]
