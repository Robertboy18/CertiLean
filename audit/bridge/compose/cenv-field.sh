# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# The composite extension block (CenvExt.v) and the field read block (FieldWord.v
# and AllocRead.v) of compose/run.sh.  Sourced by run.sh at $root with run.sh's
# variables ($work, $includes, $fe_dir, $time_cmd) and its pa_check; it runs in $root/$work and
# leaves the cwd there.
cd "$root/$work" || exit 1
# audit/bridge/compose/CenvExt.v, the extension of a
# program's composite environment.  cenv_extends and agree_on; the size positions of Clight
# (size_ids, binop_ids, fun_size_ids); sizeof_agree, alignof_agree, alignof_blockcopy_agree,
# sem_binary_operation_agree, field_offset_ext and union_field_offset_ext (every environment
# pair); the boolean ext_cond with ext_cond_sound; extend_with (cq with composites and
# definitions appended) with extend_with_fields and the corollaries at every program and
# extension; lean_extend, cq with lean.h's composites and the setters' callees appended (a
# function of cq); ext_check_sound and lean_extend_premises (every program); and at the tone
# entry's translation tone_ext_check (ext_check by evaluation, setters_cond included),
# tone_setters_internal and tone_extension_satisfiable (the non-vacuity of ext_check).  It
# needs SetterMain.v, ExportSetters.v, CheckSetters.v and KeepOpt.v, helper-exports and the
# front end.  Every Theorem, Lemma and Corollary of the file is checked in fail mode against
# compose/trusted-assumptions.txt.
cd "$root/$work"
cp ../../audit/bridge/compose/CenvExt.v .
cext_includes0=$includes
includes="$includes -R $root/build/helper-exports HelperExports -R $fe_dir Frontend"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes CenvExt.v > log/CenvExt.log 2>&1 ||
  { echo "rocq CenvExt: FAILED (log: $work/log/CenvExt.log)"; tail -20 log/CenvExt.log; exit 1; }
echo "rocq CenvExt: ok, $(tail -1 log/CenvExt.log)"
cext_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/CenvExt.v)
for name in ext_cond_sound sizeof_agree alignof_agree field_offset_ext extend_with_fields ext_check_sound lean_extend_premises tone_ext_check tone_setters_internal tone_extension_satisfiable; do
  case " $(echo $cext_names) " in *" $name "*) ;; *) echo "composite extension: no theorem $name in CenvExt.v (found: $(echo $cext_names))"; exit 1 ;; esac
done
cext_counts=""
for name in $cext_names; do
  pa_check fail CenvExt "$name" "CenvExt_$name" 1 ../../audit/bridge/compose/trusted-assumptions.txt || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
for name in $cext_names; do
  cext_counts="$cext_counts $name $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-CenvExt_$name.txt" | tail -1)"
done
includes=$cext_includes0
echo "composite extension: ok, ext_cond_sound, the agreement lemmas (sizeof, alignof, alignof_blockcopy, sem_binary_operation where the environments agree at the size positions; field offsets where the environment extends a consistent one), extend_with_fields and lean_extend_premises at every program, and at the tone entry's translation ext_check by evaluation with setters_cond (k_of cq) (lean_extend cq) and the nine setters internal (tone_setters_internal, tone_extension_satisfiable); $(echo $cext_names | wc -w) theorems of CenvExt.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (assumptions:$cext_counts)"

# After the gate above.  audit/bridge/rocq/FieldWord.v: the field
# entry's read (uint32_t)(*a >> 1) of a boxed scalar word, through a uint64_t * or a char *
# (every program, environment and memory).  audit/bridge/rocq/AllocRead.v: that read at the
# object lean_alloc_ctor returns after lean_ctor_set (alloc_set_load, alloc_set_word_read,
# alloc_set_byte_read) and WrapOf.wrapOf's instances (wrapOf_word_read, wrapOf_byte_read); and
# the Lean side of lean_alloc_ctor at ContractEntry's contract runtime of
# record_table, the premise of HelperAccess.alloc_ctor_call_compcert there (record_alloc_ctor_lean),
# and that theorem at that runtime with the premise discharged (record_alloc_ctor_call).
# It needs HelperAccess.v, HelperAlloc.v and ContractEntry.v (above).  Every Theorem, Lemma
# and Corollary of both, record_alloc_ctor_call included, is checked in fail mode against
# compose/trusted-assumptions.txt (Print Assumptions by pa_check).
cd "$root/$work"
for f in FieldWord AllocRead; do
  # shellcheck disable=SC2086
  $time_cmd rocq compile -test-mode -w -register-all $includes "$f.v" > "log/$f.log" 2>&1 ||
    { echo "rocq $f: FAILED (log: $work/log/$f.log)"; tail -20 "log/$f.log"; exit 1; }
  echo "rocq $f: ok, $(tail -1 "log/$f.log")"
done
read_names="$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/FieldWord:\2/p' ../../audit/bridge/rocq/FieldWord.v)
  $(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/AllocRead:\2/p' ../../audit/bridge/rocq/AllocRead.v)"
for fn in $read_names; do
  pa_check fail "${fn%%:*}" "${fn#*:}" "${fn%%:*}_${fn#*:}" 1 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
echo "field read (B): ok, $(echo $read_names | wc -w) theorems of FieldWord.v and AllocRead.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt ($(echo $read_names))"
