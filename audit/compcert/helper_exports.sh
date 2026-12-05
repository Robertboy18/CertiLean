#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# D1, the export equality (audit/compcert/README.md, "D1"): that the bodies of
# audit/compcert/HelperBodies.v and HelperAlloc.v (both files) are the lean.h helpers that ccomp
# compiles in the eight exports below, after CompCert's SimplLocals.
#
#   COMPCERT_TREE=/path/to/compcert-3.18 audit/compcert/helper_exports.sh <DIR>
#
# <DIR> is a directory where HelperBodies.v was compiled with "-R <DIR> Bridge" (compose/run.sh's
# build/compose).  The script runs `lake env lean audit/bridge/frontend/EmitFiles.lean`, which
# writes build/frontend/c/{ToneOf,ExitSeven,EmptyByte,CallChain,WrapOf}.c, writes the C0 wrappers {ToneOf,ExitSeven}Wrap.c
# (the include form of their run lines in audit/bridge/frontend/wrap-run.sh, by wrap-main.py --include with the
# stock ccomp at the flags below, as diff-asm.sh writes them) and WrapOfWrap.c (wrap-main.py --include at
# WrapOf.c, which has no main, with the entry lean_unbox(lean_ctor_get(<wrapOf>((uint32_t) 7), 0)): the C
# text of WrapOfEntryStatement.lean's wrapOfFieldMain at the word 7, so that the export has a main and
# WrapOfInternalize.wrapof_export_route is stated at it) and CallChainWrap.c (wrap-main.py
# --include at CallChain.c, which has no main, with the entry
# lean_unbox(lean_ctor_get(<top>((uint8_t) 7), 0)): the C text of CallChainEntryStatement.lean's topFieldMain
# at the byte 7, after a check that CallChain.c declares top at uint8_t), and exports each of the eight with
#
#   ccomp-cert -S -fno-cse -fno-redundancy -DNDEBUG -DLEAN_COMPCERT -I <fixtures> -I <include>
#              -export-clight Export<X>.v <X>.c
#
# (the pinned flags of audit/bridge/frontend/diff-asm.sh, whose exports C4 compares;
# <include> = the toolchain's lean include tree with audit/compcert/lean_is_scalar_adapted.patch).
# audit/compcert/helper_exports.py then lists the lean.h helpers of each export (its functions
# named after a static inline function of the patched lean.h) and writes Check<X>.v: for each
# helper with a body in HelperBodies.v, HelperAlloc.v or HelperArith.v, SimplLocals.transf_function of the export's function is
# OK of that body at the export's identifiers and at SimplLocals.add_debug_params, by
# vm_compute in both cases of Compopts.debug; and the export's lean_object and lean_ctor_object
# composites satisfy obj_layout and ctor_layout, and lean_ctor_object has the size
# HelperAlloc.alloc_ctor_meets takes (export_ctor_size).  It fails if a helper has no body, or
# if the counts are not 26 helpers (168 occurrences), all with a body.  The script compiles audit/compcert/HelperExports.v
# (debug_ok_simpl: HelperBodies.debug_ok at SimplLocals.add_debug_params; sset_debug_l2i and
# sset_debug_ptr: HelperBodies.sets_l2i and sets_ptr at SimplLocals.Sset_debug; all with and
# without -g), the exports and the Check files, and checks the Print Assumptions of the three
# lemmas and of each Check<X>.helper_bodies in fail mode
# (audit/bridge/scripts/check_assumptions.py) against
# audit/bridge/compose/trusted-assumptions.txt, the one list of trusted names (it lists
# Compopts.debug, the Parameter that SimplLocals.transf_function reads; this script adds no
# name to it): an assumption outside the list fails the script, which names it.
# audit/compcert/helper_exports_trust_test.sh tests that step (--check-assumptions NAME LOG,
# the check of one Print Assumptions log).  Output in build/helper-exports; exit 1 on any
# failure.
#
#   COMPCERT_TREE=/path/to/compcert-3.18 audit/compcert/helper_exports.sh --ctor <DIR>
#
# (after the run above, with Bridge.HelperCtor compiled in <DIR>; compose/run.sh runs it)
# writes Ctor<X>.v for each of the eight exports: alloc_ctor_export_on, the
# lean_alloc_ctor of the export after SimplLocals.transf_program meets the field
# alloc_init_sem ctor_spec (HelperCtor.alloc_ctor_chain_on at the export's callees, found in the
# export by computation and carried over SimplLocals, at Check<X>.v's equalities, composites and
# size), given the three externals of its body at external_functions_sem with mi_malloc only at
# the sizes mi_malloc_size_ok accepts (HelperCtor.alloc_ctor_externals_on, K48), its corollary
# alloc_ctor_export_ext at the unrestricted three (HelperCtor.alloc_ctor_externals, K38;
# HelperCtor.alloc_ctor_externals_on_of), and alloc_ctor_export at the helper record;
# it compiles them and checks each Print Assumptions in fail mode against the same list.
#
#   COMPCERT_TREE=/path/to/compcert-3.18 audit/compcert/helper_exports.sh --adm <DIR>
#
# (after --ctor, with Bridge.CallsAdmitted compiled in <DIR>; compose/run.sh runs it)
# writes Adm<X>.v for each of the eight exports: export_check, by
# vm_compute in both cases of Compopts.debug, at the export after SimplLocals: distinct names,
# and the program with lean_alloc_ctor's body replaced by the external (CallsAdmitted.ext_prog
# at the one-entry table) passes CallsAdmitted.prog_ok ctor_adm; export_internalize_on,
# InternalizeOn.internalize_on at that program pair at Clight's semantics2
# (CallsAdmitted.ext_internalize_on at CallsAdmitted.ctor_bodies and Ctor<X>.alloc_ctor_export),
# given the helper and runtime records and extcall_properties at lean_alloc_ctor; and
# export_route, the export before SimplLocals with the external lean_alloc_ctor simulated by
# the assembly of every compilation of the export (Compiler.transf_clight_program prog = OK asm;
# CallsAdmitted.ext_route, from CompCert's own proofs, ClightBackendSemantics.simpl_correct and
# back_correct), given the helper and runtime records (extcall_properties at lean_alloc_ctor
# from CompCert's Events.external_functions_properties).  It compiles them and checks each Print Assumptions in fail mode: export_check
# and export_internalize_on against the same list, export_route, which applies CompCert's
# proofs, against that list and audit/bridge/frontend/compiler-statement.txt together
# (trusted-compiled.txt in the output directory, as compose/run.sh's log/trusted-compiled.txt).
#
#   COMPCERT_TREE=/path/to/compcert-3.18 audit/compcert/helper_exports.sh --rows <DIR> [<C DIR>]
#
# (after --adm, with its .vo files in <DIR>; compose/run.sh runs it last) the steps above at each row <module> <function> <constant> <ENTRY> <exit> of
# audit/bridge/certify/entries.txt (CERT's table of the certify rows), with <S> the last
# component of <constant>: <C DIR>/<S>.c (default build/frontend/c, where
# audit/bridge/frontend/EmitRows.lean writes it), its include form <S>Wrap.c at the row's
# ENTRY (wrap-main.py --include, as for WrapOfWrap.c), the export, the helper list
# (helper_exports.py --rows: no count pin; a helper without a body fails the row), Check<S>Wrap,
# Ctor<S>Wrap and Adm<S>Wrap, at a row with helpers of HelperArith.v's family Arith<S>Wrap
# (helper_exports.py: HelperArith.arith_meets at each of them), and the Print Assumptions of
# helper_bodies, alloc_ctor_export, export_check, export_internalize_on, export_route and
# arith_export in fail mode.  It prints one line per
# row: passed, failed with its first failing step (the FAILED line of its log), or not reached
# (no <S>.c), and a total; output in build/helper-exports-rows.  A failed or unreached row does
# not fail the script; a missing table or an input of the steps above does.
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
trusted=$root/audit/bridge/compose/trusted-assumptions.txt
# check_pa NAME LOG OUT [LIST]: check_assumptions.py in fail mode on LOG, the Print Assumptions
# of NAME, against LIST (default: the central list), with its report in OUT.  On an assumption
# outside the list it prints the report and a line naming each such assumption, and returns 1.
check_pa() {
  cp_list=${4:-$trusted}
  python3 "$root/audit/bridge/scripts/check_assumptions.py" "$cp_list" "$2" fail > "$3" 2>&1 && return 0
  cat "$3"
  bad=$(sed -n '/^  alias /d; s/^  //p' "$3" | tr '\n' ' ' | sed 's/ $//')
  if [ "$cp_list" = "$trusted" ]; then cp_what=audit/bridge/compose/trusted-assumptions.txt
  else cp_what="$cp_list (audit/bridge/compose/trusted-assumptions.txt and audit/bridge/frontend/compiler-statement.txt)"; fi
  echo "helper_exports.sh: assumption check of $1: FAILED, not in $cp_what: ${bad:-(no name parsed; the report above)}"
  return 1
}
if [ "${1:-}" = --check-assumptions ]; then
  pa_out=$(mktemp)
  if check_pa "${2:?usage: helper_exports.sh --check-assumptions NAME LOG}" "${3:?usage: helper_exports.sh --check-assumptions NAME LOG}" "$pa_out"; then
    cat "$pa_out"; rm -f "$pa_out"; exit 0
  fi
  rm -f "$pa_out"; exit 1
fi
ctor=
if [ "${1:-}" = --ctor ]; then ctor=1; shift; fi
adm=
if [ "${1:-}" = --adm ]; then adm=1; shift; fi
rows=
if [ "${1:-}" = --rows ]; then rows=1; shift; fi
bridge=$(cd "${1:?usage: helper_exports.sh [--ctor|--adm|--rows] <directory with Bridge.HelperBodies compiled> [<C directory>]}" && pwd)
cd "$root"
# COMPCERT_ENV (optional): a shell script that puts CompCert 3.18 and its Rocq on PATH.
env_script=${COMPCERT_ENV:-}
# shellcheck disable=SC1090
if [ -n "$env_script" ]; then . "$env_script"; fi
cert=${CCOMP_CERT:?set CCOMP_CERT to the ccomp-cert binary of a CompCert 3.18 source tree}
tree=${COMPCERT_TREE:?set COMPCERT_TREE to a built CompCert 3.18 source tree}
hx=$root/build/helper-exports
out=$hx
[ -z "$rows" ] || out=$hx-rows
mods="ToneOf ExitSeven EmptyByte WrapOf ToneOfWrap ExitSevenWrap WrapOfWrap CallChainWrap"
# the entry of WrapOfWrap.c: wrapOfFieldMain's C text at the word 7
wrapof_entry="lean_unbox(lean_ctor_get(lp_leanCodegen_LeanCodegen_EndToEnd_WrapOf_wrapOf((uint32_t) 7), 0))"
# the entry of CallChainWrap.c: CallChainEntryStatement.lean's topFieldMain's C text at
# the byte 7, and the declaration of top in CallChain.c that it calls (its argument a uint8_t)
callchain_entry="lean_unbox(lean_ctor_get(lp_leanCodegen_LeanCodegen_EndToEnd_CallChain_top((uint8_t) 7), 0))"
callchain_top="LEAN_EXPORT lean_object* lp_leanCodegen_LeanCodegen_EndToEnd_CallChain_top(uint8_t);"
[ -x "$cert" ] || { echo "helper_exports.sh: $cert missing (audit/bridge/frontend/build-ccomp-cert.sh)"; exit 1; }
for v in HelperBodies HelperAlloc HelperArith; do
  [ -f "$bridge/$v.vo" ] || { echo "helper_exports.sh: no $bridge/$v.vo"; exit 1; }
done
[ -f "$tree/export/Clightdefs.vo" ] || { echo "helper_exports.sh: no $tree/export/Clightdefs.vo"; exit 1; }
includes="-R $bridge Bridge -R $out HelperExports"
for dir in lib common x86_64 x86 backend cfrontend driver cparser export; do
  includes="$includes -R $tree/$dir compcert.$dir"
done
includes="$includes -R $tree/flocq Flocq -R $tree/MenhirLib MenhirLib"
compile() {
  # shellcheck disable=SC2086
  rocq compile -test-mode -w -register-all $includes "$1.v" > "$1.log" 2>&1 ||
    { tail -20 "$1.log"; echo "helper_exports.sh: rocq $1: FAILED (log: $out/$1.log)"; exit 1; }
}
# check_names M.T...: the Print Assumptions of each HelperExports.M.T in fail mode (check_pa):
# export_route, which applies CompCert's proofs (CallsAdmitted.ext_route), against the central
# list and audit/bridge/frontend/compiler-statement.txt together (trusted-compiled.txt, written
# here), every other theorem against the central list alone.
check_names() {
  cat "$trusted" "$root/audit/bridge/frontend/compiler-statement.txt" > trusted-compiled.txt
  for t in "$@"; do
    m=${t%%.*} n=${t#*.} pa=PA_${m}_$n
    printf 'Require HelperExports.%s.\nCheck HelperExports.%s.\nPrint Assumptions HelperExports.%s.\n' "$m" "$t" "$t" > "$pa.v"
    compile "$pa"
    if [ "$n" = export_route ]; then
      check_pa "$t" "$pa.log" "assumptions-${m}_$n.txt" "$PWD/trusted-compiled.txt" || exit 1
    else
      check_pa "$t" "$pa.log" "assumptions-${m}_$n.txt" || exit 1
    fi
  done
}
# write_ctor X: Ctor<X>.v in the current directory (--ctor, --rows).
write_ctor() {
  sed "s/@X@/$1/g" > "Ctor$1.v" <<'EOF'
(* Generated by audit/compcert/helper_exports.sh --ctor from Export@X@.v and Check@X@.v: do not edit. *)
From compcert Require Import Coqlib Maps Errors AST Values Memory Globalenvs Events Ctypes Clight.
From compcert Require Import Clightdefs SimplLocals.
Require Import Bridge.Internalize Bridge.HelperBodies Bridge.HelperCtor.
Require Bridge.LeanRuntimeContracts Bridge.LeanRuntimeHelpers.
Require Import HelperExports.HelperExports HelperExports.Export@X@ HelperExports.Check@X@.

(** The [lean_alloc_ctor] of ccomp's export of @X@ after SimplLocals meets the field
    [alloc_init_sem ctor_spec] at every symbol environment, in the export's global environment
    after SimplLocals, given the three true externals of its body at [external_functions_sem]
    with [mi_malloc] only at the sizes [mi_malloc_size_ok] accepts, the sizes the body passes it
    (HelperCtor.v's [alloc_ctor_externals_on], K48; [alloc_ctor_chain_on]). *)
Theorem alloc_ctor_export_on: forall tp, SimplLocals.transf_program prog = OK tp ->
  alloc_ctor_externals_on external_functions_sem ->
  exists f, found (globalenv tp) _lean_alloc_ctor (Internal f) /\
  forall se, body_meets function_entry2
    (LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se) f (globalenv tp).
Proof.
  intros tp T R3.
  pose proof (found_simpl _ _ _ _ T export_lean_alloc_ctor _lean_alloc_ctor ltac:(found_src)) as F0.
  pose proof (found_simpl _ _ _ _ T export_lean_usize_mul_checked _lean_usize_mul_checked ltac:(found_src)).
  pose proof (found_simpl _ _ _ _ T export_lean_usize_add_checked _lean_usize_add_checked ltac:(found_src)).
  pose proof (found_simpl _ _ _ _ T export_lean_alloc_ctor_memory _lean_alloc_ctor_memory ltac:(found_src)).
  pose proof (found_simpl _ _ _ _ T export_lean_align _lean_align ltac:(found_src)).
  pose proof (found_simpl _ _ _ _ T export_lean_alloc_small_object _lean_alloc_small_object ltac:(found_src)).
  pose proof (found_simpl _ _ _ _ T export_lean_set_st_header _lean_set_st_header ltac:(found_src)).
  pose proof (found_simpl _ _ _ _ T export_lean_internal_set_rc _lean_internal_set_rc ltac:(found_src)).
  eexists. split; [exact F0|].
  eapply alloc_ctor_chain_on; try eassumption.
  all: first [ apply debug_ok_simpl | apply sset_debug_l2i | eapply sset_debug_ptr; reflexivity
    | apply found_simpl_ext with (1 := T); found_src
    | unfold obj_layout; rewrite (cenv_simpl _ _ T); exact export_obj_layout
    | rewrite (cenv_simpl _ _ T); exact export_ctor_size
    | discriminate | repeat constructor; simpl; intuition discriminate ].
Qed.

(** The [lean_alloc_ctor] of ccomp's export of @X@ after SimplLocals meets the field
    [alloc_init_sem ctor_spec] at every symbol environment, in the export's global environment
    after SimplLocals, given the three true externals of its body at [external_functions_sem]
    (HelperCtor.v's [alloc_ctor_externals], K38): [alloc_ctor_export_on] at
    [alloc_ctor_externals_on_of]. *)
Theorem alloc_ctor_export_ext: forall tp, SimplLocals.transf_program prog = OK tp ->
  alloc_ctor_externals external_functions_sem ->
  exists f, found (globalenv tp) _lean_alloc_ctor (Internal f) /\
  forall se, body_meets function_entry2
    (LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se) f (globalenv tp).
Proof. intros tp T R3. exact (alloc_ctor_export_on tp T (alloc_ctor_externals_on_of _ R3)). Qed.

(** [alloc_ctor_export_ext] given the helper record at [external_functions_sem]
    ([alloc_ctor_externals_of]). *)
Theorem alloc_ctor_export: forall tp, SimplLocals.transf_program prog = OK tp ->
  forall init_run mark_run io_error,
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  exists f, found (globalenv tp) _lean_alloc_ctor (Internal f) /\
  forall se, body_meets function_entry2
    (LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se) f (globalenv tp).
Proof.
  intros tp T init_run mark_run io_error R.
  exact (alloc_ctor_export_ext tp T (alloc_ctor_externals_of _ _ _ _ R)).
Qed.
EOF
}
# write_adm X: Adm<X>.v in the current directory (--adm, --rows).
write_adm() {
  sed "s/@X@/$1/g" > "Adm$1.v" <<'EOF'
(* Generated by audit/compcert/helper_exports.sh --adm from Export@X@.v and Ctor@X@.v: do not edit. *)
From compcert Require Import Coqlib Maps Errors AST Values Memory Globalenvs Events Smallstep Ctypes Clight.
From compcert Require SimplLocals Asm Compiler.
Require Import Bridge.Internalize.
Require Bridge.HelperCtor Bridge.CallsAdmitted Bridge.LeanRuntimeContracts
  Bridge.LeanRuntimeHelpers.
Require Import HelperExports.Export@X@.
Require HelperExports.Ctor@X@.

(** The check at ccomp's export of @X@ after SimplLocals ([tp]), by evaluation ([vm_compute],
    in both cases of SimplLocals' debug flag, the one application [d tt] that evaluation leaves:
    the match below backtracks to the next such subterm if a case fails): the definitions
    have distinct names, and the program
    with [lean_alloc_ctor]'s body replaced by the external [CallsAdmitted.ctor_ef] at the
    body's type passes [prog_ok ctor_adm]. *)
Lemma export_check: forall tp, SimplLocals.transf_program prog = OK tp ->
  match (prog_defmap tp) ! _lean_alloc_ctor with
  | Some (Gfun (Internal f)) =>
      proj_sumbool (list_norepet_dec ident_eq (prog_defs_names tp)) &&
      CallsAdmitted.prog_ok CallsAdmitted.ctor_adm
        (CallsAdmitted.ext_prog ((_lean_alloc_ctor, CallsAdmitted.ext_fd CallsAdmitted.ctor_ef f) :: nil) tp)
  | _ => false
  end = true.
Proof.
  intros tp T. vm_compute in T. injection T as <-.
  match goal with |- context [?d tt] => destruct (d tt); vm_compute; reflexivity end.
Qed.

(** [internalize_on] at ccomp's export of @X@ after SimplLocals ([tp]): the program with the
    external [lean_alloc_ctor] in place of the export's body passes [prog_ok ctor_adm], and its
    [Clight.semantics2] is simulated by [Clight.semantics2 tp].  [CallsAdmitted.ext_internalize_on]
    at [Ctor@X@.alloc_ctor_export] and [export_check].  Premises: the helper and runtime records
    at [external_functions_sem] and [extcall_properties] at [lean_alloc_ctor].  One program. *)
Theorem export_internalize_on: forall tp, SimplLocals.transf_program prog = OK tp ->
  forall init_run mark_run io_error,
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  LeanRuntimeContracts.LeanRuntimeContracts external_functions_sem ->
  extcall_properties (external_functions_sem "lean_alloc_ctor" LeanRuntimeContracts.sig_alloc_ctor)
    LeanRuntimeContracts.sig_alloc_ctor ->
  exists f, (prog_defmap tp) ! _lean_alloc_ctor = Some (Gfun (Internal f)) /\
  let q := CallsAdmitted.ext_prog ((_lean_alloc_ctor, CallsAdmitted.ext_fd CallsAdmitted.ctor_ef f) :: nil) tp in
  CallsAdmitted.prog_ok CallsAdmitted.ctor_adm q = true /\
  forward_simulation (Clight.semantics2 q) (Clight.semantics2 tp).
Proof.
  intros tp T init_run mark_run io_error Rh Rc EP.
  destruct (Ctor@X@.alloc_ctor_export tp T init_run mark_run io_error Rh) as (f & (b & S & P) & BM).
  assert (DM: (prog_defmap tp) ! _lean_alloc_ctor = Some (Gfun (Internal f))).
  { apply Genv.find_def_symbol. exists b. split; [exact S|]. apply Genv.find_funct_ptr_iff. exact P. }
  pose proof (export_check tp T) as C. rewrite DM in C. cbv beta iota in C.
  apply andb_prop in C. destruct C as (NR & OK).
  exists f. split; [exact DM|]. intros q. split; [exact OK|].
  apply (CallsAdmitted.ext_internalize_on CallsAdmitted.ctor_adm); [|exact OK].
  apply CallsAdmitted.ctor_bodies; [exact Rc | exact EP | | exact DM | exact BM].
  destruct (list_norepet_dec ident_eq (prog_defs_names tp)); [assumption | discriminate NR].
Qed.

(** ccomp's export of @X@ ([prog], before SimplLocals) with [lean_alloc_ctor]'s body replaced
    by the external [CallsAdmitted.ctor_ef] is simulated by the assembly [asm] of every
    compilation of the export ([Compiler.transf_clight_program prog = OK asm]; the export after
    SimplLocals, [tp], has the real body, exact final memory).  [CallsAdmitted.ext_route] at
    [export_internalize_on], from CompCert's own proofs at the export's compilation.  Premises:
    the helper and runtime records at [external_functions_sem]; [export_internalize_on]'s
    [extcall_properties] at [lean_alloc_ctor] is CompCert's
    [Events.external_functions_properties].  One program. *)
Theorem export_route: forall tp, SimplLocals.transf_program prog = OK tp ->
  forall init_run mark_run io_error,
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  LeanRuntimeContracts.LeanRuntimeContracts external_functions_sem ->
  exists f, (prog_defmap tp) ! _lean_alloc_ctor = Some (Gfun (Internal f)) /\
  forall asm, Compiler.transf_clight_program prog = OK asm ->
  forward_simulation
    (Clight.semantics1 (CallsAdmitted.ext_prog ((_lean_alloc_ctor, CallsAdmitted.ext_fd CallsAdmitted.ctor_ef f) :: nil) prog))
    (Asm.semantics asm).
Proof.
  intros tp T init_run mark_run io_error Rh Rc.
  destruct (export_internalize_on tp T init_run mark_run io_error Rh Rc
    (external_functions_properties _ _)) as (f & DM & _ & I).
  exists f. split; [exact DM|]. intros asm C.
  exact (CallsAdmitted.ext_route _ prog tp asm (CallsAdmitted.ctor_ext_only _ f) T I C).
Qed.
EOF
}
if [ -n "$ctor" ]; then
  [ -f "$bridge/HelperCtor.vo" ] || { echo "helper_exports.sh --ctor: no $bridge/HelperCtor.vo"; exit 1; }
  cd "$out"
  names=
  for x in $mods; do
    [ -f "Check$x.vo" ] || { echo "helper_exports.sh --ctor: no $out/Check$x.vo (run helper_exports.sh first)"; exit 1; }
    write_ctor "$x"
    compile "Ctor$x"
    names="$names Ctor$x.alloc_ctor_export_on Ctor$x.alloc_ctor_export_ext Ctor$x.alloc_ctor_export"
  done
  check_names $names
  echo "helper_exports.sh --ctor: ok, alloc_ctor_export_on (K48: the three true externals of its body, mi_malloc at the sizes mi_malloc_size_ok accepts), alloc_ctor_export_ext (K38) and alloc_ctor_export (the helper record) of $(echo $mods | wc -w) exports ($mods), lean_alloc_ctor after SimplLocals meets the field alloc_init_sem ctor_spec; $(echo $names | wc -w) theorems in fail mode against compose/trusted-assumptions.txt"
  exit 0
fi

if [ -n "$adm" ]; then
  [ -f "$bridge/CallsAdmitted.vo" ] || { echo "helper_exports.sh --adm: no $bridge/CallsAdmitted.vo"; exit 1; }
  cd "$out"
  names=
  for x in $mods; do
    [ -f "Ctor$x.vo" ] || { echo "helper_exports.sh --adm: no $out/Ctor$x.vo (run helper_exports.sh --ctor first)"; exit 1; }
    write_adm "$x"
    compile "Adm$x"
    names="$names Adm$x.export_check Adm$x.export_internalize_on Adm$x.export_route"
  done
  check_names $names
  echo "helper_exports.sh --adm: ok, export_check, export_internalize_on and export_route of $(echo $mods | wc -w) exports ($mods): after SimplLocals, the program with the external lean_alloc_ctor passes prog_ok ctor_adm and is simulated by the export (internalize_on), and the export with the external is simulated by the assembly of every compilation of the export (ext_route, CompCert's proofs); $(echo $names | wc -w) theorems in fail mode against compose/trusted-assumptions.txt (export_route: and frontend/compiler-statement.txt)"
  exit 0
fi
if [ -n "$rows" ]; then
  for v in HelperCtor CallsAdmitted; do
    [ -f "$bridge/$v.vo" ] || { echo "helper_exports.sh --rows: no $bridge/$v.vo"; exit 1; }
  done
  [ -f "$hx/include/lean/lean.h" ] || { echo "helper_exports.sh --rows: no $hx/include (run helper_exports.sh first)"; exit 1; }
  csrc=$(cd "${2:-$root/build/frontend/c}" 2>/dev/null && pwd) || csrc=${2:-$root/build/frontend/c}
  table=$root/audit/bridge/certify/entries.txt
  [ -s "$table" ] || { echo "helper_exports.sh --rows: no $table"; exit 1; }
  stock=${CCOMP:?set CCOMP to the CompCert 3.18 ccomp binary}
  flags="-fno-cse -fno-redundancy -DNDEBUG -DLEAN_COMPCERT -I $root/audit/fixtures/compcert-include -I $hx/include"
  rm -rf "$out"
  mkdir -p "$out"
  cp audit/compcert/HelperExports.v "$out/"
  cd "$out"
  compile HelperExports
  grep -v '^#' "$table" | awk 'NF > 0' > rows.txt
  n=0 passed= failed= open=
  while read -r r_mod r_fn r_const r_entry r_exit; do
    n=$((n + 1)) s=${r_const##*.}
    x=${s}Wrap
    if [ ! -f "$csrc/$s.c" ]; then
      echo "row $n ($r_mod $r_fn): not reached: no $csrc/$s.c (audit/bridge/frontend/EmitRows.lean writes it from the bridge module of certify --bridge)"
      open="$open #$n"; continue
    fi
    rc=0
    (
      cp "$csrc/$s.c" .
      python3 "$root/audit/bridge/frontend/wrap-main.py" --include "$stock" "$flags" "$s.c" "$r_entry" > "$x.c" 2> "wrap-$x.err" ||
        { cat "wrap-$x.err"; echo "helper_exports.sh --rows: wrap-main.py --include $s.c at $r_entry: FAILED"; exit 1; }
      # shellcheck disable=SC2086
      "$cert" -S $flags -export-clight "Export$x.v" "$x.c" -o "$x.s" > "export-$x.log" 2>&1 && [ -f "Export$x.v" ] ||
        { cat "export-$x.log"; echo "helper_exports.sh --rows: ccomp-cert -export-clight $x.c: FAILED"; exit 1; }
      python3 "$root/audit/compcert/helper_exports.py" --rows "$hx/include/lean/lean.h" . "$x" > "table-$x.txt" ||
        { cat "table-$x.txt"; echo "helper_exports.sh --rows: helper list of $x: FAILED ($(sed -n 's/^FAILED: //p' "table-$x.txt" | head -1))"; exit 1; }
      cat "table-$x.txt"
      compile "Export$x"; compile "Check$x"
      write_ctor "$x"; compile "Ctor$x"
      write_adm "$x"; compile "Adm$x"
      # Arith<X>.v (helper_exports.py, a row with helpers of HelperArith.v's family):
      # arith_export, HelperArith.arith_meets at each of them in the export after SimplLocals
      arith=
      if [ -f "Arith$x.v" ]; then compile "Arith$x"; arith="Arith$x.arith_export"; fi
      # shellcheck disable=SC2086
      check_names "Check$x.helper_bodies" "Ctor$x.alloc_ctor_export" "Adm$x.export_check" \
        "Adm$x.export_internalize_on" "Adm$x.export_route" $arith
    ) < /dev/null > "row-$n.log" 2>&1 || rc=$?
    if [ "$rc" = 0 ]; then
      echo "row $n ($r_mod $r_fn): passed: $x ($(head -1 "table-$x.txt" | sed "s/^$x: //")): Check$x.helper_bodies, Ctor$x.alloc_ctor_export, Adm$x.export_check, export_internalize_on and export_route$([ -f "Arith$x.vo" ] && echo ", Arith$x.arith_export") in fail mode"
      passed="$passed #$n"
    else
      echo "row $n ($r_mod $r_fn): failed: $(grep -m 1 'FAILED' "row-$n.log" | cut -c1-400) (log: $out/row-$n.log)"
      failed="$failed #$n"
    fi
  done < rows.txt
  echo "helper_exports.sh --rows: $n rows of audit/bridge/certify/entries.txt (C files from $csrc): passed $(echo $passed | wc -w):${passed:- none}; failed $(echo $failed | wc -w):${failed:- none}; not reached $(echo $open | wc -w):${open:- none}"
  exit 0
fi
lake env lean audit/bridge/frontend/EmitFiles.lean > /dev/null
rm -rf "$out"
mkdir -p "$out/include"
cp -R "$(lean --print-prefix)/include/lean" "$out/include/lean"
patch -s -p3 -d "$out/include" < audit/compcert/lean_is_scalar_adapted.patch
c=$root/build/frontend/c
cp "$c/ToneOf.c" "$c/ExitSeven.c" "$c/EmptyByte.c" "$c/WrapOf.c" "$c/CallChain.c" audit/compcert/HelperExports.v "$out/"
flags="-fno-cse -fno-redundancy -DNDEBUG -DLEAN_COMPCERT -I $root/audit/fixtures/compcert-include -I $out/include"
stock=${CCOMP:?set CCOMP to the CompCert 3.18 ccomp binary}
sed -n 's/^run \(ToneOf\|ExitSeven\) [0-9][0-9]*\( "\(.*\)"\)\{0,1\}$/\1 \3/p' audit/bridge/frontend/wrap-run.sh > "$out/runs.txt"
while read -r w_run w_entry; do
  if [ -n "$w_entry" ]; then set -- "$w_entry"; else set --; fi
  python3 audit/bridge/frontend/wrap-main.py --include "$stock" "$flags" "$c/$w_run.c" "$@" > "$out/${w_run}Wrap.c" ||
    { echo "helper_exports.sh: wrap-main.py --include fails on $c/$w_run.c"; exit 1; }
done < "$out/runs.txt"
for w in ToneOfWrap ExitSevenWrap; do
  [ -s "$out/$w.c" ] || { echo "helper_exports.sh: no run line of wrap-run.sh wrote $w.c"; exit 1; }
done
python3 audit/bridge/frontend/wrap-main.py --include "$stock" "$flags" "$c/WrapOf.c" "$wrapof_entry" > "$out/WrapOfWrap.c" ||
  { echo "helper_exports.sh: wrap-main.py --include fails on $c/WrapOf.c"; exit 1; }
grep -qxF "$callchain_top" "$c/CallChain.c" ||
  { echo "helper_exports.sh: $c/CallChain.c does not declare top as the entry calls it: no line $callchain_top"; exit 1; }
python3 audit/bridge/frontend/wrap-main.py --include "$stock" "$flags" "$c/CallChain.c" "$callchain_entry" > "$out/CallChainWrap.c" ||
  { echo "helper_exports.sh: wrap-main.py --include fails on $c/CallChain.c"; exit 1; }
cd "$out"
for x in $mods; do
  # shellcheck disable=SC2086
  "$cert" -S $flags -export-clight "Export$x.v" "$x.c" -o "$x.s" > "export-$x.log" 2>&1 && [ -f "Export$x.v" ] ||
    { cat "export-$x.log"; echo "helper_exports.sh: ccomp-cert -export-clight $x.c: FAILED"; exit 1; }
done
python3 "$root/audit/compcert/helper_exports.py" "$out/include/lean/lean.h" "$out" $mods > table.txt ||
  { cat table.txt; echo "helper_exports.sh: helper list: FAILED"; exit 1; }
cat table.txt

compile HelperExports
for x in $mods; do compile "Export$x"; compile "Check$x"; done

names="HelperExports.debug_ok_simpl HelperExports.sset_debug_l2i HelperExports.sset_debug_ptr"
for x in $mods; do names="$names Check$x.helper_bodies"; done
check_names $names
echo "helper_exports.sh: ok, $(tail -1 table.txt | sed 's/^total: //'), each equal to its body in HelperBodies.v or HelperAlloc.v after SimplLocals, the composites as HelperBodies.v states them; $(echo $names | wc -w) theorems in fail mode against compose/trusted-assumptions.txt"
