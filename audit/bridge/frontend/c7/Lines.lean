/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegenCertify.Literals

/-!
# The lines `Literals.rejected` lists

`lake env lean --run audit/bridge/frontend/c7/Lines.lean FILE.c...` prints one line per file,
`FILE.c: n1 n2 ...`, the line numbers that `LeanCodegenCertify.Literals.rejected` lists for the
file (the literal objects that ccomp rejects by the description of that module).
`audit/bridge/frontend/c7.sh` compares the output with the lines ccomp rejects (`c7.py`).
-/

/-- Print the lines of each file of `args`; exit code 0. -/
def main (args : List String) : IO UInt32 := do
  for path in args do
    let lines := LeanCodegenCertify.Literals.rejected (← IO.FS.readFile path)
    IO.println s!"{path}: {" ".intercalate (lines.toList.map fun r => toString r.line)}"
  return 0
