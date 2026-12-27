/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all CertiLeanExamples.ShiftLoop.Execution
public import CertiLeanExamples.ShiftLoop.Execution
public import CertiLean.EndToEnd.Runtime.CallFree
public import CertiLean.Tactic.Certify.Certify

/-!
# `certilean shiftLoop` and the result of the call of `shiftLoop`

`certilean shiftLoop` certifies the generated C function of `shiftLoop` of
`CertiLeanExamples.ShiftLoop.Source`, an imported module: certify records it from that module's source,
checked against its build (`Tactic.Certify.Imported`), and proves
`shiftLoop.certified.returnsAtCalls`, the call of the function on the bytes of every `b : Bool` and
`x y : UInt8` returns the byte `shiftLoop b x y`, at the runtime interface `EndToEnd.dispatcher` and
every call continuation. The checked program and the lowered function of
`CertiLeanExamples.ShiftLoop.Certificate` are certify's (`checked_eq`, `function_eq`, by kernel evaluation),
and the body of the function calls no function (by `decide`), so by
`ReturnsAtCalls.returns_of_callFree` the call returns at every runtime interface: `returns`, stated
over the checked program and the lowered function, is a corollary of
`shiftLoop.certified.returnsAtCalls`.
-/

@[expose] public section

namespace CertiLean.EndToEnd.ShiftLoop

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

certilean shiftLoop

/-- The checked program is the program `certilean shiftLoop` builds. -/
theorem checked_eq : checked = shiftLoop.certified.program := by kernel_rfl

/-- The lowered function of `shiftLoop` is the function `certilean shiftLoop` builds. -/
theorem function_eq : lowered.function = shiftLoop.certified.function := by kernel_rfl

/--
**The call of `shiftLoop`'s generated C function returns `shiftLoop b x y`.**

For every `b : Bool` and `x y : UInt8`, `Returns` at the bytes `b.toUInt8`, `x` and `y` and
the result byte `shiftLoop b x y`: for every runtime interface, memory and continuation, the call
of `lowered.function` on the 32-bit integers of `b.toUInt8`, `x` and `y` in the concrete Clight
model `clightModel checked runtime`, which on `true` assigns `b` and `x` and jumps back to
`_start`, returns the 32-bit integer of the byte `shiftLoop b x y`. The returning state carries
`continuation.callContinuation`, the given continuation without its sequence, loop and switch
frames.
-/
theorem returns (b : Bool) (x y : UInt8) :
    Returns checked lowered.function [.uint8 b.toUInt8, .uint8 x, .uint8 y]
      (.uint8 (shiftLoop b x y)) := by
  -- the body calls no function: the self tail call is a jump to `_start`
  have callFree : lowered.function.body.callFree = true := by decide
  rw [function_eq] at callFree
  rw [checked_eq, function_eq]
  exact (shiftLoop.certified.returnsAtCalls (b, x, y)).returns_of_callFree callFree

end CertiLean.EndToEnd.ShiftLoop
