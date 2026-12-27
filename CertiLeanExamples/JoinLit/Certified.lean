/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all CertiLean.Tactic.Certify.Reduction
import all CertiLeanExamples.JoinLit.Certificate
public import CertiLeanExamples.JoinLit.Certificate
public import CertiLean.Tactic.Certify.Certify

/-!
# `certilean joinLit` and the result of the call of `joinLit`

`certilean joinLit` certifies the generated C function of `joinLit` of
`CertiLeanExamples.JoinLit.Source`, an imported module: certify records it from that module's source,
checked against its build (`Tactic.Certify.Imported`), and proves `joinLit.certified.returns`, the
call of the function on the bytes of every `b : Bool` and `x : UInt8` returns the byte
`joinLit b x`, at every runtime interface. The checked program and the lowered function of
`CertiLeanExamples.JoinLit.Certificate` are certify's (`checked_eq` uses the assembly certificate),
so `returns`, stated over them, is a corollary of `joinLit.certified.returns`.
-/

@[expose] public section

namespace CertiLean.EndToEnd.JoinLit

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge (fvarId_eq_of_name_eq)
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

certilean joinLit

/-- The checked program is the program `certilean joinLit` builds. -/
theorem checked_eq : checked = joinLit.certified.program := by
  apply CheckedProgram.eq_of_input
  exact checked_input.trans ((Program.eq_assembled_of_assemble Config.lp64Facts.helpers_eq
    programCertificate.assemble_eq).trans (by kernel_rfl))

/-- The lowered function of `joinLit` is the function `certilean joinLit` builds. -/
theorem function_eq : lowered.function = joinLit.certified.function := by kernel_rfl

/--
**The call of `joinLit`'s generated C function returns `joinLit b x`.**

For every `b : Bool` and `x : UInt8`, `Returns` at the bytes `b.toUInt8` and `x` and the
result byte `joinLit b x`: for every runtime interface, memory and continuation, the call of
`lowered.function` on the 32-bit integers of `b.toUInt8` and `x` in the concrete Clight model
`clightModel checked runtime`, which jumps to the join point and runs the header's
`lean_uint8_dec_eq`, returns the 32-bit integer of the byte `joinLit b x`.
The returning state carries `continuation.callContinuation`, the given continuation without its
sequence, loop and switch frames.
-/
theorem returns (b : Bool) (x : UInt8) :
    Returns checked lowered.function [.uint8 b.toUInt8, .uint8 x] (.uint8 (joinLit b x)) := by
  rw [checked_eq, function_eq]
  exact joinLit.certified.returns b x

end CertiLean.EndToEnd.JoinLit
