#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# wrap-run-duplicate.sh: a wrapper with a duplicate symbol fails the link of wrap-run.sh
# .  wrap-run.sh links every wrapper with its function wrap_link (no
# --allow-multiple-definition; the link map checked), which `wrap-run.sh --link OBJ EXE [OBJECTS]`
# runs alone.  The test compiles six small objects with the installed ccomp into
# build/frontend/wrap-run-duplicate and links the five wrappers among them with that command:
#   dup     defines lean_c0_dup, which the object other.o linked beside it also defines: the link
#           must fail with lld's "duplicate symbol: lean_c0_dup";
#   strong  defines l_System_FilePath_extSeparator and uses the runtime's lean_dec_ref_cold, as
#           row 12's wrapper does, so the linker extracts libleanrt.a's object.cpp.o, then
#           libInit.a's IO.c.o.export (for lean_io_eprintln), then libInit.a's FilePath.c.o.export
#           (for l_System_FilePath_join), which defines the first too; the wrapper defines no
#           initializer of Init.System.FilePath, so it is not that module's row: the link must fail
#           with "duplicate symbol: l_System_FilePath_extSeparator";
#   common  the same with a tentative definition (a common symbol), which the member's definition
#           overrides with no message of the linker: the link itself succeeds, and the link map
#           check must fail and name the member as the provider;
#   use     the module's row (it defines Init.System.FilePath's initialize_ symbol) that calls
#           l_System_FilePath_join, which it does not define: the copy of the member provides it,
#           so the check must fail (that symbol of the row would run the toolchain's code);
#   row     the common case with the module's initialize_ symbol defined, so it is that module's
#           row (as certify row 12): the link takes the copy of the member with the 2 shared
#           symbols weak, extracted for l_System_FilePath_join, the check passes, the member itself
#           is not extracted, and the program, whose main returns 46 when the wrapper's initializer
#           is the one that runs, exits 46.
# It prints `wrap-run-duplicate: ok: ...` or `wrap-run-duplicate: FAIL: ...` and exits 0 or 1.
#
# Usage: sh audit/bridge/frontend/tests/wrap-run-duplicate.sh
set -u
root=$(cd "$(dirname "$0")/../../../.." && pwd)
cd "$root"
ccomp=${CCOMP:-ccomp}
t=build/frontend/wrap-run-duplicate
rm -rf "$t"; mkdir -p "$t"
failed=0
fail() { echo "wrap-run-duplicate: FAIL: $*"; failed=$((failed + 1)); }
cat > "$t/dup.c" <<'C'
int lean_c0_dup(void) { return 1; }
int main(void) { return lean_c0_dup(); }
C
cat > "$t/other.c" <<'C'
int lean_c0_dup(void) { return 2; }
C
cat > "$t/strong.c" <<'C'
void lean_dec_ref_cold(void *);
unsigned int l_System_FilePath_extSeparator = 46;
int main(int argc, char **argv) {
  if (argc > 1000) lean_dec_ref_cold(0);
  return (int) l_System_FilePath_extSeparator;
}
C
cat > "$t/common.c" <<'C'
void lean_dec_ref_cold(void *);
unsigned int l_System_FilePath_extSeparator;
int main(int argc, char **argv) {
  if (argc > 1000) lean_dec_ref_cold(0);
  l_System_FilePath_extSeparator = 46;
  return (int) l_System_FilePath_extSeparator;
}
C
cat > "$t/use.c" <<'C'
void *l_System_FilePath_join(void *, void *);
void *initialize_Init_System_FilePath(unsigned char builtin) { return 0; }
int main(int argc, char **argv) {
  if (argc > 1000) l_System_FilePath_join(0, 0);
  return initialize_Init_System_FilePath(1) == 0 ? 46 : 1;
}
C
cat > "$t/row.c" <<'C'
void lean_dec_ref_cold(void *);
unsigned int l_System_FilePath_extSeparator;
void *initialize_Init_System_FilePath(unsigned char builtin) { return 0; }
int main(int argc, char **argv) {
  if (argc > 1000) lean_dec_ref_cold(0);
  return initialize_Init_System_FilePath(1) == 0 ? 46 : 1;
}
C
for c in dup other strong common use row; do
  "$ccomp" -c "$t/$c.c" -o "$t/$c.o" > "$t/$c.cc.log" 2>&1 || { cat "$t/$c.cc.log"; fail "$ccomp does not compile $t/$c.c"; }
done
[ "$failed" -eq 0 ] || exit 1
nm "$t/common.o" | grep -q ' C l_System_FilePath_extSeparator$' ||
  fail "$t/common.o: l_System_FilePath_extSeparator is not a common symbol ($(nm "$t/common.o" | tr '\n' ';'))"
link() {  # link CASE [OBJECTS]: wrap-run.sh --link of CASE.o into CASE, its output in CASE.log
  l_case=$1; shift
  sh audit/bridge/frontend/wrap-run.sh --link "$t/$l_case.o" "$t/$l_case" "$@" > "$t/$l_case.log" 2>&1
}
if link dup "$t/other.o"; then
  fail "dup: the link of a wrapper that defines lean_c0_dup beside other.o, which defines it too, succeeds"
elif ! grep -q 'duplicate symbol: lean_c0_dup' "$t/dup.log"; then
  cat "$t/dup.log"; fail "dup: the link fails without lld's duplicate symbol: lean_c0_dup"
else
  echo "wrap-run-duplicate: ok: dup: $(grep -m 1 'duplicate symbol' "$t/dup.log")"
fi
if link strong; then
  fail "strong: the link of a wrapper that defines l_System_FilePath_extSeparator beside libInit.a's FilePath.c.o.export succeeds"
elif ! grep -q 'duplicate symbol: l_System_FilePath_extSeparator' "$t/strong.log"; then
  cat "$t/strong.log"; fail "strong: the link fails without lld's duplicate symbol: l_System_FilePath_extSeparator"
else
  echo "wrap-run-duplicate: ok: strong: $(grep -m 1 'duplicate symbol' "$t/strong.log")"
fi
if link common; then
  fail "common: the link map check accepts l_System_FilePath_extSeparator from another object ($(tail -n 1 "$t/common.log"))"
elif ! grep -q '^link map .*: FAIL: l_System_FilePath_extSeparator from .*libInit\.a(FilePath\.c\.o\.export)' "$t/common.log"; then
  cat "$t/common.log"; fail "common: no link map FAIL line naming libInit.a(FilePath.c.o.export) as the provider"
elif grep -q 'duplicate symbol' "$t/common.log"; then
  fail "common: the linker reports the duplicate itself, so the case does not test the map check"
else
  echo "wrap-run-duplicate: ok: common: the linker accepts it, the map check fails: $(grep -m 1 '^link map ' "$t/common.log" | sed 's/^link map [^ ]*: //')"
fi
if link use; then
  fail "use: the link map check accepts l_System_FilePath_join from the copy of the member ($(tail -n 1 "$t/use.log"))"
elif ! grep -q '^link map .*: FAIL: l_System_FilePath_join (used, not defined by use.o) from the copy ' "$t/use.log"; then
  cat "$t/use.log"; fail "use: no link map FAIL line for l_System_FilePath_join from the copy"
else
  echo "wrap-run-duplicate: ok: use: the map check fails: $(grep -m 1 '^link map ' "$t/use.log" | sed 's/^link map [^ ]*: //')"
fi
if ! link row; then
  cat "$t/row.log"; fail "row: the link of the module's row fails"
elif ! grep -q '^link map .*provided by it alone.*libInit\.a(FilePath\.c\.o\.export): 2 shared symbols weakened .* extracted for l_System_FilePath_join, the original not extracted$' "$t/row.log"; then
  cat "$t/row.log"; fail "row: the link map line is not the weakened copy extracted for l_System_FilePath_join"
else
  "$t/row" > /dev/null 2>&1; code=$?
  if [ "$code" -ne 46 ]; then
    fail "row: the program exits $code, not 46 (the wrapper's initializer)"
  else
    echo "wrap-run-duplicate: ok: row: exit 46: $(grep -m 1 '^link map ' "$t/row.log" | sed 's/^link map [^ ]*: //')"
  fi
fi
if [ "$failed" -eq 0 ]; then
  echo "wrap-run-duplicate: ok: 5 cases (dup, strong, common and use rejected, row linked by one definition)"
else
  echo "wrap-run-duplicate: FAIL: $failed of 5 cases"
fi
[ "$failed" -eq 0 ]
