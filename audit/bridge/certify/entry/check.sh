#!/bin/sh
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
# check.sh <olean directory> <tag>...: elaborates each entry certificate
# LeanCodegenEntryCertificate/<tag>.lean of this directory (mkentry.py; README.md of ..,
# "Entry certificates") in its own `lean` process, from the root of a tree whose library is built
# (`lake build`, LeanCodegen.EndToEnd.EntryCheck included), and writes its .olean under
# <olean directory> (the module LeanCodegenEntryCertificate.<tag>, which a consumer such as
# lean4export imports with <olean directory> on LEAN_PATH). ENTRY_LEAN_PATH, when set, is put first
# on the search path (oleans of a tree whose .lake is older). ENTRY_CERT_DIR, when set, replaces this
# directory as the one whose LeanCodegenEntryCertificate/<tag>.lean is read and as lean's --root
# (a row set's certificate files for params/box-export.sh's BOX_SET; set
# t4q1's are in the repository at ../t4/t4q1, set t4's are not). One line per file:
# "<tag>: exit <code>, <error count> error(s), TIME_<s>_s_MAXRSS_<KB>_KB"; exits 1 when one fails.
set -u
here=$(cd "$(dirname "$0")" && pwd)
src=${ENTRY_CERT_DIR:-$here}
out=$1; shift
mkdir -p "$out/LeanCodegenEntryCertificate"
status=0
for tag in "$@"; do
  log=$out/LeanCodegenEntryCertificate/$tag.log
  lake env sh -c "LEAN_PATH=${ENTRY_LEAN_PATH:+$ENTRY_LEAN_PATH:}\$LEAN_PATH \
    /usr/bin/time -f TIME_%e_s_MAXRSS_%M_KB lean --root='$src' \
    -o '$out/LeanCodegenEntryCertificate/$tag.olean' \
    '$src/LeanCodegenEntryCertificate/$tag.lean'" > "$log" 2>&1
  code=$?
  [ $code = 0 ] || status=1
  echo "$tag: exit $code, $(grep -c 'error' "$log") error(s), $(tail -1 "$log")"
done
exit $status
