/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Record
import CertiLean.Base.Kernel

/-!
# A module with a process entry point: `main : IO UInt32 := pure 7`

This module defines the root declaration `main : IO UInt32`, so the emitter
generates the process entry for it: `run_main`, the `lean_setup_args`
declaration and the operating-system `main`, which initializes the runtime and
this module (`initialize_certiLean_CertiLeanExamples_ExitSeven_Source`),
runs `_lean_main` and returns its `UInt32` result as the exit code.

Lean 4.37's code generator compiles `pure 7` to two impure declarations:

* `main._boxed_const_1`, the closed constant `box 7 : UInt32`; it has no
  parameters, so the module initializer computes and stores it;
* `main a`, which takes the erased world `a : lcVoid` (the C function
  `_lean_main()` has no parameter), reads that constant, increments it (the
  `inc` is marked persistent, and the emitted C has no increment), and returns
  the `EST.Out.ok` constructor around it.

`certilean_record main` records what the compiler and the emitter's preparation
compute for `emitCForDecls` on both declarations (`main.certified.record`), and
`recording` names it. `check_bridge recording` at the end of the file runs the
real compiler, preparation and emitter in this module's environment and fails
the build unless they compute the recorded declarations, environment answers
(among them `constantType? main = some (IO UInt32)`), closure-arity limit and C
text. The kernel-checked certificates in `CertiLeanExamples.ExitSeven.Certificate` are
stated over `recording`.
-/

/-- The process entry point whose generated C the certificates are about. -/
def main : IO UInt32 := pure 7

certilean_record main

namespace CertiLean.EndToEnd.ExitSeven

open Lean

/--
The run of `emitCForDecls Source #[main, main._boxed_const_1]` as a
`Recording`, built by `certilean_record main`.
-/
def recording : Recording := main.certified.record

check_bridge recording

end CertiLean.EndToEnd.ExitSeven
