/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Examples.Cases

/-!
# From the definition `mixed` to Clight

`certify_codegen mixed` adds `mixed.codegen.returns` in `EndToEnd.Examples.Cases`: for each way
through the `cases` blocks of the recorded impure body of `EndToEnd.Examples.mixed` (a `cases` on a
colour byte with a nested `cases` on a `Bool` byte in its first arm), the Clight function of the
program CompCert receives for `mixed` returns the value of that way. `mixed_clight` takes its
conjuncts for the four ways through the two `cases` blocks: it is about that Clight function and the
kernel constant `mixed`, with no premise.
-/

open Lean Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EndToEnd.Examples

namespace LeanCodegen.Source.Mixed

/-- The Clight function `mixed.codegen.function` of `mixed.codegen.program`, the program CompCert
receives for `mixed`, called on the bytes `c.tag` and `b.toUInt8`, returns `mixed c b`, where
`mixed` is the kernel constant. The returning state carries `continuation.callContinuation`, the
given continuation without its sequence, loop and switch frames. -/
theorem mixed_clight (runtime : Concrete.Runtime.Interface) (c : Color) (b : Bool)
    (initialMemory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel mixed.codegen.program runtime)) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel mixed.codegen.program runtime)
        (Clight1FunctionEntry mixed.codegen.program runtime)
        (.calling (.internal mixed.codegen.function)
          [.int c.tag.toUInt32, .int b.toUInt8.toUInt32] continuation initialMemory)
        traces (.returning (.int (mixed c b)) continuation.callContinuation finalMemory) :=
  match c, b with
  | .red, false => mixed.codegen.returns.1 runtime initialMemory continuation
  | .red, true => mixed.codegen.returns.2.1 runtime initialMemory continuation
  | .green, b => mixed.codegen.returns.2.2.1 b.toUInt8 runtime initialMemory continuation
  | .blue, b => mixed.codegen.returns.2.2.2 b.toUInt8 runtime initialMemory continuation

end LeanCodegen.Source.Mixed
