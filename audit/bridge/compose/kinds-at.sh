# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# Row D1 at one program: audit/bridge/compose/KindsAt.v.  Sourced
# by run.sh at $root right after the SatisfiableK block (Satisfiable.vo, SemK.vo, SemKWrapOf.vo,
# CallsAdmitted.vo, HelperCtor.vo and HelperBodies.vo in $work; Frontend.Internalize and Frontend.Kinds in
# $fe_dir; HelperExports.ExportWrapOfWrap and CheckWrapOfWrap in $root/build/helper-exports).
# contracts_at: Kinds.contracts with its upper bound over a semantics (Satisfiable.meets_at); contracts_at_use:
# at external_functions_sem it is Kinds.contracts; replaced_ext_prog: the replaced pairs of a program with a
# table's externals put in; box_meets_at: ES's row of lean_box_uint32 meets the contract box_uint32_out;
# box_contracts_at and kinds_contracts_satisfiable: at ccomp's export of WrapOfWrap.c after SimplLocals with
# lean_box_uint32 external (one replaced helper), check_kinds computed and contracts_at at ES inits, every
# inits.  A satisfiability instance at one program (non-vacuity), not a discharge; no other file uses
# Kinds.contracts.  Every Theorem, Lemma and Corollary of the file is checked in fail mode against
# compose/trusted-assumptions.txt.  Uses run.sh's root, work, includes, fe_dir, time_cmd and pa_check;
# restores includes and leaves the cwd at $root/$work.
cd "$root/$work" || exit 1
cp ../../audit/bridge/compose/KindsAt.v . || exit 1
ka_includes0=$includes
includes="$includes -R $root/build/helper-exports HelperExports -R $fe_dir Frontend"
# shellcheck disable=SC2086
$time_cmd rocq compile -test-mode -w -register-all $includes KindsAt.v > log/KindsAt.log 2>&1 ||
  { echo "rocq KindsAt: FAILED (log: $work/log/KindsAt.log)"; tail -30 log/KindsAt.log; exit 1; }
echo "rocq KindsAt: ok, $(tail -1 log/KindsAt.log)"
ka_names=$(sed -n 's/^\(Theorem\|Lemma\|Corollary\) \([A-Za-z0-9_]*\).*/\2/p' ../../audit/bridge/compose/KindsAt.v)
for name in contracts_at_use replaced_ext_prog box_meets_at box_contracts_at kinds_contracts_satisfiable; do
  case " $(echo $ka_names) " in *" $name "*) ;; *) echo "kinds contracts at one program: no theorem $name in KindsAt.v (found: $(echo $ka_names))"; exit 1 ;; esac
done
for name in $ka_names; do
  pa_check fail KindsAt "$name" "KindsAt_$name" 1 || exit 1
done
[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1
ka_counts=""
for name in $ka_names; do
  ka_counts="$ka_counts $name $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-KindsAt_$name.txt" | tail -1)"
done
includes=$ka_includes0
echo "kinds contracts at one program (row D1): ok, contracts_at (Kinds.contracts over a semantics) and contracts_at_use, kinds_contracts_satisfiable (one replaced helper, lean_box_uint32, at ccomp's export of WrapOfWrap.c after SimplLocals: check_kinds and contracts_at at ES inits, every inits; one program, not a discharge); $(echo $ka_names | wc -w) theorems of KindsAt.v in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (assumptions:$ka_counts)"
