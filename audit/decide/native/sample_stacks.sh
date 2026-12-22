#!/bin/bash
# sample_stacks.sh EVENTS OUT: once the wrapper has written its start event to EVENTS, take a stack
# sample of the Lean process every second (eu-stack) into OUT until the process ends.
events=$1; out=$2
while ! grep -q '"event":"start"' "$events" 2>/dev/null; do sleep 0.5; done
pid=$(pgrep -n -f "bin/lean -DElab.async=false .*nb-diag-")
: > "$out"
while kill -0 "$pid" 2>/dev/null; do
  echo "=== $(date +%s.%N)" >> "$out"
  eu-stack -p "$pid" -n 60 >> "$out" 2>/dev/null
  sleep 1
done
