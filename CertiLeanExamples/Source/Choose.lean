/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanExamples.Examples.Cases

/-!
# From the definition `choose` to Clight

`certilean choose` adds `choose.certified.returns` in `CertiLeanExamples.Examples.Cases`: for each way
through the `cases` blocks of the recorded impure body of `EndToEnd.Examples.choose` (a `cases` on
the `Bool` byte returning `x` or `y`), the Clight function that CertiLean lowers from the C it
emits for `choose` returns the value of that way, in CertiLean's model of CompCert 3.18 Clight
(the program is CertiLean's lowering, not CompCert's front end; TRUST, "C text to Clight"). `choose_clight` takes its conjuncts for the two arms, `b`
false and true: it is about that Clight function and the kernel constant `choose`, with no premise.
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

namespace CertiLean.Source.Choose

/-- The Clight function `choose.certified.function` of `choose.certified.program`, the program that
CertiLean lowers from the C it emits for `choose` (not CompCert's front end), called on the byte `b.toUInt8` and the words `x` and `y`, returns
`choose b x y`, where `choose` is the kernel constant. The returning state carries
`continuation.callContinuation`, the given continuation without its sequence, loop and switch
frames. -/
theorem choose_clight (runtime : Concrete.Runtime.Interface) (b : Bool) (x y : UInt32)
    (initialMemory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel choose.certified.program runtime)) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel choose.certified.program runtime)
        (Clight1FunctionEntry choose.certified.program runtime)
        (.calling (.internal choose.certified.function)
          [.int b.toUInt8.toUInt32, .int x, .int y] continuation initialMemory)
        traces (.returning (.int (choose b x y)) continuation.callContinuation finalMemory) :=
  match b with
  | false => choose.certified.returns.1 x y runtime initialMemory continuation
  | true => choose.certified.returns.2 x y runtime initialMemory continuation

end CertiLean.Source.Choose
