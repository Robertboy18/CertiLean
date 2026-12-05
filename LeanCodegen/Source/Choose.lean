/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Examples.Cases

/-!
# From the definition `choose` to Clight

`certify_codegen choose` adds `choose.codegen.returns` in `EndToEnd.Examples.Cases`: for each way
through the `cases` blocks of the recorded impure body of `EndToEnd.Examples.choose` (a `cases` on
the `Bool` byte returning `x` or `y`), the Clight function that LeanCodegen lowers from the C it
emits for `choose` returns the value of that way, in LeanCodegen's model of CompCert 3.18 Clight
(the program is LeanCodegen's lowering, not CompCert's front end; TRUST, "C text to Clight"). `choose_clight` takes its conjuncts for the two arms, `b`
false and true: it is about that Clight function and the kernel constant `choose`, with no premise.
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

namespace LeanCodegen.Source.Choose

/-- The Clight function `choose.codegen.function` of `choose.codegen.program`, the program that
LeanCodegen lowers from the C it emits for `choose` (not CompCert's front end), called on the byte `b.toUInt8` and the words `x` and `y`, returns
`choose b x y`, where `choose` is the kernel constant. The returning state carries
`continuation.callContinuation`, the given continuation without its sequence, loop and switch
frames. -/
theorem choose_clight (runtime : Concrete.Runtime.Interface) (b : Bool) (x y : UInt32)
    (initialMemory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel choose.codegen.program runtime)) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel choose.codegen.program runtime)
        (Clight1FunctionEntry choose.codegen.program runtime)
        (.calling (.internal choose.codegen.function)
          [.int b.toUInt8.toUInt32, .int x, .int y] continuation initialMemory)
        traces (.returning (.int (choose b x y)) continuation.callContinuation finalMemory) :=
  match b with
  | false => choose.codegen.returns.1 x y runtime initialMemory continuation
  | true => choose.codegen.returns.2 x y runtime initialMemory continuation

end LeanCodegen.Source.Choose
