#!/bin/sh
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# The instance of the short path at the entry program of tone
# (compose/ToneEntry.v) is built and checked by compose/run.sh, the one gate
# of the short path ("one gate"): it compiles the statement
# compose/ToneEntryStatement.lean, ToneEntry.v and the other short-path files,
# and checks the Print Assumptions of each short-path theorem in fail mode.  This
# wrapper runs it with the same variables (LEAN4EXPORT, LEAN_IMPORT,
# COMPCERT_TREE; audit/bridge/README.md cites this name).  Logs:
# build/compose/log/.
exec sh "$(dirname "$0")/run.sh" "$@"
