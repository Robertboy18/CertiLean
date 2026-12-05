# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# The ClightEq/LeanIdent block of compose/run.sh.  Sourced by run.sh at $root
# with run.sh's variables and its pa_check; it runs in $root/$work and leaves the cwd there.
cd "$root/$work" || exit 1
# audit/bridge/rocq/ClightEq.v and LeanIdent.v, compiled early in the
# first loop above, are the one copies of the bridge's boolean decisions on Clight syntax and of
# Lean's identifiers of source names.  ClightEq.v: the decisions of equality (dec_b, dec_b_ok,
# unop_eq, binop_eq, member_eq) that HelperSetters.v below and the front end's
# FrontendCompare.v, Temps.v, Cenv.v, Globals.v and Tags.v use; membership of an identifier in a list
# (in_b, in_b_iff: BridgeCheck.v, EntryCheck.v, the front end's Temps.v and Locals.v); the alignment of initializers (init_data_list_aligned_b,
# init_data_list_aligned_b_sound, init_data_alignment_pos: Initial.v and the front end's
# TransportCheck.v) and the initializer check of Genv.init_mem
# (globals_init_b, init_data_symbols_b and their soundness lemmas init_mem_of_globals_init_b and
# init_data_symbols_b_sound: Initial.v, BridgeCheck.v, EntryCheck.v, EmptyByteCompose.v and the
# front end's TransportCheck.v, whose init_ok_b is globals_init_b at a program's definitions).
# LeanIdent.v: lean_source_ident, which EntryCompose.v, the front end's FrontendCompare.v and entry/EntryInitialState.v
# use.  The block fails if one of these names is defined again in a bridge or compcert file, and checks each theorem of ClightEq.v in fail mode against compose/trusted-assumptions.txt.
ce_expect="dec_b_ok in_b_iff init_data_alignment_pos init_data_list_aligned_b_sound init_data_symbols_b_sound init_mem_of_globals_init_b"
ce_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/rocq/ClightEq.v)
[ "$(echo $ce_names)" = "$ce_expect" ] ||
  { echo "ClightEq: expected the theorems $ce_expect, found: $(echo $ce_names)"; exit 1; }
ce_dups=$(cd "$root" && grep -l -E '^(Definition|Fixpoint|Lemma|Theorem) (dec_b|dec_b_ok|unop_eq|binop_eq|member_eq|in_b|in_b_iff|init_data_list_aligned_b|init_data_list_aligned_b_sound|init_data_alignment_pos|init_data_symbols_b|init_data_symbols_b_sound|globals_init_b|init_mem_of_globals_init_b|lean_append_bits|lean_fold_chars|lean_source_ident)\b' \
  audit/bridge/rocq/*.v audit/bridge/compose/*.v audit/bridge/frontend/rocq/*.v audit/bridge/entry/*.v audit/compcert/*.v |
  grep -v -x -e audit/bridge/rocq/ClightEq.v -e audit/bridge/rocq/LeanIdent.v || true)
[ -z "$ce_dups" ] || { echo "ClightEq/LeanIdent: a second copy in: $(echo $ce_dups)"; exit 1; }
for ce in $ce_expect; do
  pa_check fail ClightEq "$ce" "ClightEq_$ce" 1 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
ce_counts=$(for ce in $ce_expect; do
  printf '%s %s, ' "$ce" "$(sed -n '1s/^[^:]*: \([0-9]*\) assumptions.*/\1/p' "log/assumptions-ClightEq_$ce.txt")"; done)
echo "decisions as booleans: ok, one copy each; the theorems of ClightEq.v in fail mode, assumptions: ${ce_counts%, }"
