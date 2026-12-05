/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.RocqExport
import LeanCodegen.Tactic.Codegen.Record

/-!
# The Rocq export of a call of a table function of `lean.h`

The generated C of `decEq8` compares two `UInt8` with `==`, a call of
`lean_uint8_dec_eq`, a function of the table `EmitC.UIntHeaderClight.definitions`.
The header of `RocqExport.config` (`Config.lp64InlineClosure`) does not define it,
but the lowering adds its table body to the unit (`ToClight.headerBodies`) and
lowers its prototype to no external function, so no call is unresolved
(`Program.unresolvedHeaderCallees`, which `RocqExport.assembled?` checks), and
`RocqExport.program?` of the recording of this module's `main` is a program.
-/

/-- `1` if the two `UInt8` are equal, else `0`; not inlined, so the generated
C calls `lean_uint8_dec_eq` with its arguments unknown. -/
@[noinline] def decEq8 (a b : UInt8) : UInt32 :=
  if a == b then 1 else 0

set_option compiler.extract_closed false in
/-- The process entry point: the exit code is `decEq8 3 200 = 0`. -/
def main : IO UInt32 :=
  pure (decEq8 3 200)

record_codegen main

/-- The kernel computes that `RocqExport.program?` exports the recording of `main`. -/
theorem program?_main_isSome :
    (LeanCodegen.EndToEnd.RocqExport.program? main.codegen.record).isSome = true := by
  decide +kernel
