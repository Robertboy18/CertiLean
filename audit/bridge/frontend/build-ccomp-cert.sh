#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# Build ccomp-cert: CompCert 3.18's ccomp with the option -export-clight (README.md of this
# directory), added by audit/bridge/frontend/apply-export-clight.py.
#
#   audit/bridge/frontend/build-ccomp-cert.sh
#
# STOCK (required) is the built stock tree, with its .vo files
# and its extraction; it is only read. CERT (required) is
# its copy: `cp -a STOCK CERT` when CERT does not exist. The repository holds no CompCert line
# (CompCert is under the INRIA Non-Commercial License), so there is no patch file: each of the
# two files that apply-export-clight.py edits (`apply-export-clight.py --files`) is copied from
# STOCK into a scratch directory, and the script adds our lines there at its anchors, after
# checking the file's sha256 against CompCert 3.18's release (and the result's sha256 after);
# the file replaces the file of CERT only when the bytes differ, so a rerun recompiles nothing.
# The edits are to OCaml files only; the script checks that every other source file of CERT
# (.ml, .mli, .mly, .mll and .v, the extraction included) has STOCK's bytes, and runs the
# second-stage Makefile only (`make -f Makefile.extr depend`, because driver/Driver.ml now uses
# export/ExportClight.ml, then `make -f Makefile.extr ccomp`): the extraction is not redone. It
# then installs
#
#   CERT/bin/ccomp-cert   the edited ccomp
#   CERT/bin/compcert.ini the installed configuration INI (required)
#                         with stdlib_path
#                         replaced by the absolute string the installed ccomp (INSTALLED,
#                         required) computes, as `ccomp -v`
#                         prints it (`<bin>/../share/../lib/compcert`, unnormalized), so that
#                         ccomp-cert reads the same configuration and passes the preprocessor
#                         the same -I string
#
# and prints the sha256 of both binaries. Needs the opam switch of CompCert 3.18 on PATH
# (COMPCERT_ENV, when set, names a script that sets it up). Exits non-zero on any failure.
set -eu

here=$(cd "$(dirname "$0")" && pwd)
stock=${STOCK:?set STOCK to a built CompCert 3.18 source tree}
cert=${CERT:?set CERT to the directory of the certified CompCert 3.18 tree}
ini=${INI:?set INI to the compcert.ini of an installed CompCert 3.18}
installed=${INSTALLED:?set INSTALLED to the ccomp binary of an installed CompCert 3.18}
env_script=${COMPCERT_ENV:-}
# shellcheck disable=SC1090
[ -f "$env_script" ] && . "$env_script"

[ -f "$stock/ccomp" ] || { echo "build-ccomp-cert.sh: $stock/ccomp missing (not a built tree)" >&2; exit 1; }
[ -f "$ini" ] || { echo "build-ccomp-cert.sh: $ini missing" >&2; exit 1; }
if [ ! -d "$cert" ]; then
  echo "copy $stock -> $cert"
  cp -a "$stock" "$cert"
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
files=$(python3 "$here/apply-export-clight.py" --files)
for file in $files; do
  mkdir -p "$work/tree/$(dirname "$file")"
  cp "$stock/$file" "$work/tree/$file"
done
python3 "$here/apply-export-clight.py" "$work/tree"
for file in $files; do
  if cmp -s "$work/tree/$file" "$cert/$file"; then
    echo "unchanged $file"
  else
    cp "$work/tree/$file" "$cert/$file"
    echo "edited $file"
  fi
done

# Every other OCaml source of CERT (the extraction included) and every .v file has the bytes of
# STOCK's, so apply-export-clight.py's lines are the only difference between the two compilers'
# sources.
for f in $files; do echo "./$f"; done > "$work/patched"
differ=0
for f in $(cd "$stock" && find . \( -name '*.ml' -o -name '*.mli' -o -name '*.mly' -o -name '*.mll' -o -name '*.v' \) -print | grep -vxF -f "$work/patched"); do
  cmp -s "$stock/$f" "$cert/$f" || { echo "differs from $stock: $f" >&2; differ=$((differ + 1)); }
done
[ "$differ" -eq 0 ] || { echo "build-ccomp-cert.sh: $differ source files differ from $stock" >&2; exit 1; }
echo "sources: only the edited files differ from $stock"

cd "$cert"
make -f Makefile.extr depend
make -j"${MAKE_JOBS:-4}" -f Makefile.extr ccomp
mkdir -p bin
cp ccomp bin/ccomp-cert
# the -I option that the installed ccomp gives the preprocessor is -I<stdlib_path>/include
printf 'int x;\n' > "$work/probe.c"
libdir=$("$installed" -v -E -o "$work/probe.i" "$work/probe.c" 2>&1 | sed -n 's|.* -I\([^ ]*\)/include .*|\1|p' | head -n 1)
[ -n "$libdir" ] && [ -d "$libdir/include" ] || { echo "build-ccomp-cert.sh: no stdlib_path from $installed -v" >&2; exit 1; }
sed "s|^stdlib_path=.*|stdlib_path=$libdir|" "$ini" > bin/compcert.ini
echo "stdlib_path of bin/compcert.ini: $libdir"
sha256sum "$stock/ccomp" bin/ccomp-cert
echo "built $cert/bin/ccomp-cert"
