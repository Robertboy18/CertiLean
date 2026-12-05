# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# The tail of ../rocq/ImportStep.v, sourced by run.sh here after it has
# filled in the split lines.  The last import of ImportStep.v, `Lean Import "<export>" L.` (from
# the line L of LeanCodegen.RuntimeLimits.lean64._proof_1 to the end), is split again at every
# checked replacement (patches 0009 and 0011) of ../roots/lists.sh whose constant the export
# declares after line L: ../uint/split.py writes the import of the export with each
# replacement's file loaded just before its constant's line, under the same 30 s Line Timeout,
# and import_tail puts that import, from line L on, in place of the last import.  The constants
# come from the certified rows of a batch (certify --bridge's roots, appended after the base
# roots, all after line L): UInt64.ofNatLT, USize.size_le and USize.toUInt64._proof_1 from a
# UInt64 or USize argument (the import stops at UInt64.ofNatLT, at its Lean Line
# Timeout), and the other Init constants whose Lean check compares a literal with 2 ^ 32 or
# 2 ^ 64, which the unary Nat of rocq-lean-import does not finish.  The replacement files
# (../uint, ../roots, ../lcnf) must be in the directory of ImportStep.v.
#
#   import_tail EXPORT IMPORTSTEP_V: rewrites IMPORTSTEP_V and sets $tail_checked (the registered
#   constant of each replacement loaded, which the log must show used) and $tail_at (one line
#   "NAME LINE" per split point, split.py's output).
import_tail() {
  it_export=$1 it_v=$2
  it_dir=$(dirname "$it_v")
  it_from=$(sed -n 's/^Lean Import "[^"]*" \([0-9][0-9]*\)\.$/\1/p' "$it_v")
  [ "$(echo "$it_from" | wc -w)" -eq 1 ] ||
    { echo "import_tail: $it_v: expected one import to the end of the export, found: $it_from"; return 1; }
  case $- in *f*) it_glob=0 ;; *) it_glob=1; set -f ;; esac
  declared=$(python3 audit/bridge/scripts/ndjson_names.py "$it_export" | awk -v l="$it_from" '$1 > l { print $3 }')
  has() { echo "$declared" | grep -qxF "$1"; }
  . audit/bridge/roots/lists.sh
  # the _sparseCasesOn replacements over CType that the tail declares, read from the export
  # (../roots/lists.sh poly_export), written beside IMPORTSTEP_V
  printf '%s\n' "$declared" > "$it_dir/ImportStepTail.names"
  poly_export "$it_export" "$it_dir" "$it_dir/ImportStepTail.names" 2> "$it_dir/ImportStepTail.poly" ||
    { [ "$it_glob" = 1 ] && set +f; echo "import_tail: gen_sparse.py poly failed: $(cat "$it_dir/ImportStepTail.poly")"; return 1; }
  roots_pairs
  tail_checked=""
  for a in $pairs; do
    case $a in @*) continue ;; esac
    n=${a%%=*} f=${a#*=}
    case $f in *:*) tail_checked="$tail_checked ${f#*:}" ;; *) tail_checked="$tail_checked $(echo "$n" | tr . _)_checked" ;; esac
  done
  # shellcheck disable=SC2086
  tail_at=$(python3 audit/bridge/uint/split.py "$it_export" "$it_dir/ImportStepTail.v" Fail - $pairs) ||
    { [ "$it_glob" = 1 ] && set +f; echo "import_tail: split.py failed"; return 1; }
  [ "$it_glob" = 1 ] && set +f
  python3 - "$it_v" "$it_dir/ImportStepTail.v" "$it_from" <<'PY'
import re, sys
step_v, tail_v, start = sys.argv[1], sys.argv[2], sys.argv[3]
lines = open(step_v).read().split("\n")
last = [i for i, l in enumerate(lines) if re.fullmatch(r'Lean Import "[^"]*" %s\.' % start, l)]
tail = open(tail_v).read().rstrip("\n").split("\n")
first = next(i for i, l in enumerate(tail) if l.startswith("Lean Import "))
head = re.fullmatch(r'(Lean Import "[^"]*") 1( [0-9]+)?\.', tail[first])
if len(last) != 1 or not head or any(not l.startswith(("From LeanImport", "Set Lean ")) for l in tail[:first]):
    sys.exit("import_tail: unexpected ImportStep.v or split.py output")
if head.group(2) and int(head.group(2)) <= int(start):
    # split.py split the export before the tail (an instance declared upfront at an earlier constant's line)
    sys.exit("import_tail: split.py splits the export at line %s, before the tail's line %s" % (head.group(2).strip(), start))
tail[first] = "%s %s%s." % (head.group(1), start, head.group(2) or "")
lines[last[0]:last[0] + 1] = tail[first:]
open(step_v, "w").write("\n".join(lines))
PY
}
