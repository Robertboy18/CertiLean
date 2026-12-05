# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# The bridge fragment block of compose/run.sh.  Sourced by run.sh at $root
# with run.sh's variables ($work, $includes, the base includes of the first compile loop); it
# runs in $root/$work and leaves the cwd there.
cd "$root/$work" || exit 1
# The bridge fragment at lean.h's float getters in fail
# mode.  cast_float_free (rocq/Scalar.v) holds at the identity casts
# cast_case_f2f and cast_case_s2s; cast_eq_float_free and
# cast_agree_float_free (rocq/EvalExpr.v) are the agreement of Scalar.cast with
# sem_cast at every float-free cast; cast_float_free_same: classify_cast t t
# is float free at every t; cast_float_free_b_sound (rocq/FragmentCheck.v):
# the boolean of the checker; stmt_fragment_return_same and
# stmt_fragment_ctor_get (rocq/Layout.v): the Clight body of the scalar field
# getters of lean.h (lean_ctor_get_float at double, lean_ctor_get_float32 at
# float) is in stmt_fragment at every result type.  Each is checked against
# compose/trusted-assumptions.txt.
b_names="EvalExpr:cast_eq_float_free EvalExpr:cast_agree_float_free EvalExpr:cast_float_free_same
  FragmentCheck:cast_float_free_b_sound Layout:stmt_fragment_return_same Layout:stmt_fragment_ctor_get"
b_counts=""
for fn in $b_names; do
  file=${fn%%:*}; name=${fn#*:}; pa="PA_${file}_$name"
  printf 'Require Bridge.%s.\nCheck Bridge.%s.%s.\nPrint Assumptions Bridge.%s.%s.\n' "$file" "$file" "$name" "$file" "$name" > "$pa.v"
  # shellcheck disable=SC2086
  rocq compile -test-mode -w -register-all $includes "$pa.v" > "log/$pa.log" 2>&1 ||
    { echo "rocq $pa: FAILED"; cat "log/$pa.log"; exit 1; }
  python3 ../../audit/bridge/scripts/check_assumptions.py --locate-queries ../../audit/bridge/compose/trusted-assumptions.txt \
    "log/$pa.log" "$file" > "LOC_${file}_$name.v"
  : > "log/LOC_${file}_$name.log"
  if grep -q '^Locate ' "LOC_${file}_$name.v"; then
    # shellcheck disable=SC2086
    rocq compile -test-mode -w -register-all $includes "LOC_${file}_$name.v" > "log/LOC_${file}_$name.log" 2>&1 ||
      { echo "rocq LOC_${file}_$name: FAILED"; cat "log/LOC_${file}_$name.log"; exit 1; }
  fi
  if ! python3 ../../audit/bridge/scripts/check_assumptions.py ../../audit/bridge/compose/trusted-assumptions.txt \
      "log/$pa.log" fail "log/LOC_${file}_$name.log" > "log/assumptions-${file}_$name.txt"; then
    cat "log/assumptions-${file}_$name.txt"; echo "assumption check: FAILED at $file.$name"; exit 1
  fi
  b_counts="$b_counts $name $(sed -n 's/.*: \([0-9]*\) assumptions, .*/\1/p' "log/assumptions-${file}_$name.txt" | tail -1)"
done
echo "bridge fragment (B5): ok, $(echo $b_names | wc -w) theorems in fail mode with 0 assumptions not in compose/trusted-assumptions.txt (assumptions:$b_counts)"
