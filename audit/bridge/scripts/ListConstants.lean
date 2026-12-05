/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import Lean

/-!
# Constants declared by a set of modules

`lake env lean --run audit/bridge/scripts/ListConstants.lean <Module> ...` prints,
one per line, the non-internal constants declared in the given modules.
`audit/bridge/run.sh` passes them to lean4export as the roots of an export.
-/

open Lean

/-- Print the non-internal constants declared in the given modules, one per line. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.toArray.map String.toName
  let env ← importModules (mods.map fun m => { module := m }) {}
  for (n, _) in env.constants.toList do
    if n.isInternal then continue
    match env.getModuleIdxFor? n with
    | some idx =>
      if mods.contains env.header.moduleNames[idx.toNat]! then IO.println n
    | none => pure ()
