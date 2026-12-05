# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# K38 at a model of the runtime, sourced by run.sh
# after compose/semk-at.sh; HelperCtor.vo (the HelperCtor block of run.sh) is in $work.
#   1. clightgen of audit/runtime/alloc-model/alloc_model.c, a single-threaded C model of
#      lean_alloc_small_object_core, mi_malloc and lean_inc_heartbeat over CompCert's malloc
#      (EF_malloc), into $work/AllocModelC.v; the file must define the three functions;
#      the file includes the pinned lean.h, and clightgen's front
#      end gives each definition lean.h's prototype type (lean_alloc_small_object_core returns
#      lean.h's lean_object *, lean.h:502);
#   2. rocq compile in fail mode (-test-mode, every warning an error) of AllocModelC.v and
#      audit/compcert/AllocModel.v (alloc_ctor_externals_model: K38 at model_sem, the runs of the
#      model's Clight functions; alloc_ctor_externals_of_model_on: K38 at every semantics that
#      contains those runs at the calls K38 asks about, model_linked_on (the core
#      at a positive multiple of 8 of at most MI_SMALL_SIZE_MAX, the heartbeat, mi_malloc from
#      lean_object_size on; CompCert memory, trace and result only, the runtime's other state in
#      no relation); alloc_ctor_externals_of_model: its corollary at the stronger model_linked;
#      model_linked_on_satisfiable and model_linked_satisfiable: each at one semantics that meets
#      extcall_properties at every name and signature; model_linked_on_counter: model_linked_on
#      and extcall_properties at a runtime whose private state is the heartbeat counter;
#      at K48 (HelperCtor.alloc_ctor_externals_on, K38 with its
#      mi_malloc field at the sizes lean.h:517 passes only; in HelperCtor.v, with
#      the chain under it, HelperCtor.alloc_ctor_chain_on), alloc_ctor_externals_on_of_model_ctor
#      (from model_linked_ctor, model_linked_on at those calls), model_linked_ctor_counter and
#      alloc_ctor_externals_on_satisfiable (each with extcall_properties at every name and
#      signature)), and alloc_ctor_externals_at (K38 at the model's runs in
#      every Clight global environment whose malloc is EF_malloc, back to every caller continuation,
#      malloc_at; alloc_ctor_externals_model is its instance at model_ge and Kstop);
#   3. Print Assumptions in fail mode against log/trusted-compiled.txt of every Theorem,
#      Lemma and Corollary of AllocModel.v.
# Uses run.sh's root, work, tree, includes, time_cmd and pa_check; restores includes and the cwd
# to $root.
cd "$root/$work" || exit 1
am_includes0=$includes
includes="-Q $plugin/src LeanImport -I $plugin/src -R . Bridge"
for am_dir in lib common x86_64 x86 backend cfrontend driver cparser export; do
  includes="$includes -R $tree/$am_dir compcert.$am_dir"
done
includes="$includes -R $tree/flocq Flocq -R $tree/MenhirLib MenhirLib"
[ -f HelperCtor.vo ] || { echo "K38 at the runtime model: $work/HelperCtor.vo is missing"; exit 1; }
cp ../../audit/runtime/alloc-model/alloc_model.c ../../audit/compcert/AllocModel.v . || exit 1
# alloc_model.c includes lean.h of the pinned Lean (lean --print-prefix at
# the root's lean-toolchain, as helper_exports.sh copies it; LEAN_MIMALLOC from its config.h), at
# helper_exports.sh's -D and -I flags but the export's lean_is_scalar patch (which changes no
# declaration that the model uses); clightgen rejects a definition whose type differs from
# lean.h's prototype of the same name, so the three definitions have lean.h's types
am_lean=$(cd "$root" && lean --print-prefix)/include
[ -f "$am_lean/lean/lean.h" ] || { echo "K38 at the runtime model: no lean.h under $am_lean"; exit 1; }
"$tree/clightgen" -DNDEBUG -DLEAN_COMPCERT -I "$root/audit/fixtures/compcert-include" -I "$am_lean" \
  -o AllocModelC.v alloc_model.c > log/clightgen-alloc-model.txt 2>&1 ||
  { cat log/clightgen-alloc-model.txt; echo "clightgen alloc_model.c: FAILED"; exit 1; }
for am_f in f_lean_alloc_small_object_core f_mi_malloc f_lean_inc_heartbeat; do
  grep -q "^Definition $am_f := " AllocModelC.v ||
    { echo "K38 at the runtime model: AllocModelC.v does not define $am_f"; exit 1; }
done
for am_f in AllocModelC AllocModel; do
  # shellcheck disable=SC2086
  $time_cmd rocq compile -test-mode -w -register-all $includes $am_f.v > log/$am_f.log 2>&1 ||
    { echo "rocq $am_f: FAILED (log: $work/log/$am_f.log)"; tail -30 log/$am_f.log; exit 1; }
  echo "rocq $am_f: ok, $(tail -1 log/$am_f.log)"
done
# a name may end in ' (cast_ll_inv'); its log key spells the prime _prime (a pattern that stops
# at the prime would check cast_ll_inv twice and cast_ll_inv' never)
# a name in a top-level Module (such as the texts the statement gate keeps) is qualified by it,
# M.name, with the log key AllocModel_M_name
am_names=$(awk '/^Module [A-Za-z0-9_]+\.$/ { am_m = $2 } /^End [A-Za-z0-9_]+\.$/ { am_m = "" }
  match($0, /^(Theorem|Lemma|Corollary) [A-Za-z0-9_'"'"']+/) { am_s = substr($0, 1, RLENGTH); sub(/^[A-Za-z]+ /, "", am_s); print am_m am_s }' AllocModel.v)
[ "$(echo "$am_names" | sort | uniq -d)" = "" ] || { echo "K38 at the runtime model: a theorem name of AllocModel.v occurs twice: $(echo "$am_names" | sort | uniq -d | tr '\n' ' ')"; exit 1; }
for am_n in $am_names; do
  # against log/trusted-compiled.txt, as semk-at.sh: the Mem.store lemmas use CompCert's Axioms.proof_irr
  am_k=${am_n//\'/_prime}
  pa_check fail AllocModel "$am_n" "AllocModel_${am_k//./_}" 1 log/trusted-compiled.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
includes=$am_includes0
echo "K38 at the runtime model: ok, clightgen of audit/runtime/alloc-model/alloc_model.c and AllocModel.v in fail mode; alloc_ctor_externals_model (K38 at model_sem, the model's Clight runs), alloc_ctor_externals_of_model_on (K38 at every semantics containing them at the calls K38 asks about, model_linked_on), alloc_ctor_externals_of_model (its corollary at model_linked), model_linked_on_satisfiable, model_linked_satisfiable and model_linked_on_counter; K48 (HelperCtor.alloc_ctor_externals_on, mi_malloc at lean.h:517's sizes) from model_linked_ctor (alloc_ctor_externals_on_of_model_ctor), model_linked_ctor_counter and alloc_ctor_externals_on_satisfiable; alloc_ctor_externals_at (K38 at the model's runs in every global environment whose malloc is EF_malloc, every caller continuation); K49 at lean.h:518 (null_branch_stops: the NULL branch reaches the panic, where a run stops; model_at_null_branch and model_mi_never_null: the model's mi_malloc returns a valid pointer, at which the test steps on) and null_branch_satisfiable; alloc_model.c at lean.h's types (it includes the pinned lean.h; the core returns lean_object *, lean.h:502); core_back_at, mi_back_at and hb_back_at (each run of the three bodies from Kstop, at every global environment whose malloc is EF_malloc for the core and mi_malloc, has the outcome of its specification), mi_back and hb_back their instances at model_ge; $(echo $am_names | wc -w) theorems in fail mode with 0 assumptions not in log/trusted-compiled.txt (assumptions:$(for am_n in alloc_ctor_externals_at alloc_ctor_externals_model alloc_ctor_externals_of_model_on alloc_ctor_externals_of_model model_linked_on_satisfiable model_linked_satisfiable model_linked_on_counter alloc_ctor_externals_on_of_model_ctor model_linked_ctor_counter alloc_ctor_externals_on_satisfiable null_branch_stops model_at_null_branch model_mi_never_null null_branch_satisfiable core_back_at mi_back_at hb_back_at; do printf ' %s %s' "$am_n" "$(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-AllocModel_$am_n.txt" | tail -1)"; done))"
cd "$root" || exit 1
