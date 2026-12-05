# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
#
# The assumption checks' pool, sourced by compose/run.sh right after its pa_check function, in
# run.sh's work directory build/compose, with run.sh's PA_JOBS.  It checks PA_JOBS, sets pa_jobs, pa_run,
# pa_n and pa_keys, and defines pa_spawn and pa_wait.
#
# The assumption checks' pool: with PA_JOBS=N (1 to 8, default 1) up
# to N pa_check calls run at once.  At N=1 pa_check runs each check in the caller, as before.  At
# N>1 pa_check starts the check (pa_spawn) in a background subshell, its output to
# log/pa-pool/KEY.out and its status (0 or 1) to log/pa-pool/KEY.rc, and returns 0; once N checks
# run it first waits for the oldest, and a KEY already started waits for all.  pa_wait waits for
# every started check, prints their output in start order up to the first failed one (a check that
# left no status was stopped and fails) and then returns 1, or returns 0 when none failed: the
# output and the first failure of a serial run.  Every group of pa_check calls (a loop of them, or
# one call) is followed by `[ "${pa_jobs:-1}" = 1 ] || pa_wait || exit 1` before any line that reads
# a check's logs, compiles or writes a file; a loop that reads the logs after its call is split into
# the loop of calls, the barrier and a second loop of the reads.  So a run checks the same theorems
# against the same lists at every N.
pa_jobs=${PA_JOBS:-1}
case $pa_jobs in
  [1-8]) ;;
  *) echo "run.sh: PA_JOBS is $pa_jobs, not one of 1 to 8"; exit 1 ;;
esac
pa_run="" pa_n=0 pa_keys=""
pa_spawn() {
  case " $pa_keys " in *" $4 "*) pa_wait || return 1 ;; esac
  while [ "$pa_n" -ge "$pa_jobs" ]; do
    pa_p=${pa_run%% *} pa_n=$((pa_n - 1))
    pa_run=${pa_run#"$pa_p"} && pa_run=${pa_run# }
    wait "$pa_p" || :
  done
  mkdir -p log/pa-pool && rm -f "log/pa-pool/$4.out" "log/pa-pool/$4.rc" || return 1
  (
    pa_bg=1
    if pa_check "$@" > "log/pa-pool/$4.out" 2>&1; then echo 0; else echo 1; fi > "log/pa-pool/$4.rc"
  ) &
  pa_run="${pa_run:+$pa_run }$!" pa_n=$((pa_n + 1)) pa_keys="$pa_keys $4"
}
pa_wait() {
  for pa_p in $pa_run; do wait "$pa_p" || :; done
  pa_run="" pa_n=0 pa_st=0
  for pa_k in $pa_keys; do
    cat "log/pa-pool/$pa_k.out" 2>/dev/null || :
    [ "$(cat "log/pa-pool/$pa_k.rc" 2>/dev/null)" = 0 ] && continue
    [ -s "log/pa-pool/$pa_k.rc" ] || echo "assumption check $pa_k: no exit status (the check was stopped)"
    pa_st=1; break
  done
  pa_keys=""
  return "$pa_st"
}
