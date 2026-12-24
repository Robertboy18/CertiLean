/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanExamples.Examples.Cases

/-!
# From the definition `mixed` to Clight

`certilean mixed` adds `mixed.certified.returns` in `CertiLeanExamples.Examples.Cases`: for each way
through the `cases` blocks of the recorded impure body of `EndToEnd.Examples.mixed` (a `cases` on a
colour byte with a nested `cases` on a `Bool` byte in its first arm), the Clight function of the
program CompCert receives for `mixed` returns the value of that way. `mixed_clight` takes its
conjuncts for the four ways through the two `cases` blocks: it is about that Clight function and the
kernel constant `mixed`, with no premise.
-/

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd.Examples
open CertiLean.EndToEnd.ToneOf (Color)

namespace CertiLean.Source.Mixed

/-- The Clight function `mixed.certified.function` of `mixed.certified.program`, the program CompCert
receives for `mixed`, called on the bytes `c.tag` and `b.toUInt8`, returns `mixed c b`, where
`mixed` is the kernel constant. The returning state carries `continuation.callContinuation`, the
given continuation without its sequence, loop and switch frames. -/
theorem mixed_clight (runtime : Concrete.Runtime.Interface) (c : Color) (b : Bool)
    (initialMemory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel mixed.certified.program runtime)) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel mixed.certified.program runtime)
        (Clight1FunctionEntry mixed.certified.program runtime)
        (.calling (.internal mixed.certified.function)
          [.int c.tag.toUInt32, .int b.toUInt8.toUInt32] continuation initialMemory)
        traces (.returning (.int (mixed c b)) continuation.callContinuation finalMemory) :=
  match c, b with
  | .red, false => mixed.certified.returns.1 runtime initialMemory continuation
  | .red, true => mixed.certified.returns.2.1 runtime initialMemory continuation
  | .green, b => mixed.certified.returns.2.2.1 b.toUInt8 runtime initialMemory continuation
  | .blue, b => mixed.certified.returns.2.2.2 b.toUInt8 runtime initialMemory continuation

end CertiLean.Source.Mixed
