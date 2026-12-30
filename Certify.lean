/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Main

/-!
# Entry point for the certification command

The command runs Lean metaprograms at execution time. A plain entry point initializes
both phases before calling them. A `module` entry point initializes only the runtime
phase, leaving options registered by metaprograms unavailable to the command.
-/

/-- The entry point of `lake exe certify`. -/
def main (args : List String) : IO UInt32 := do
  match CertiLeanCertify.parseArguments args {} with
  | some arguments => CertiLeanCertify.run arguments
  | none =>
      IO.eprintln "usage: lake exe certify [--against FILE] [--plan FILE] [--json] [--statements] [--strict] [--allow-axiom <name>]... \
        [--timings] [--world] [--members] [--ground] [--ground-batch <n>] [--blockers] \
        [--auxiliaries] [--large-recordings] [--functions FILE | --shard I/N | --shards I/N,J/N,...] [--publication-budget <n>] \
        [--linked-heartbeats <n>] [--cells-heartbeats <n>] [--kernel-heartbeats <n>] \
        [--package <Package>] <Module>"
      return 2
