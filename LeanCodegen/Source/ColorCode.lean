/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Examples.Cases

/-!
# From the definition `colorCode` to Clight

`certify_codegen colorCode` adds `colorCode.codegen.returns` in `EndToEnd.Examples.Cases`: for each
way through the `cases` blocks of the recorded impure body of `EndToEnd.Examples.colorCode` (a
`cases` on the colour byte whose alternatives bind and return a literal), the Clight function of the
program CompCert receives for `colorCode` returns the value of that way. `colorCode_clight` takes
its conjuncts for the three arms: it is about that Clight function and the kernel constant
`colorCode`, with no premise.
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

namespace LeanCodegen.Source.ColorCode

/-- The Clight function `colorCode.codegen.function` of `colorCode.codegen.program`, the program
CompCert receives for `colorCode`, called on the byte `c.tag`, returns `colorCode c`, where
`colorCode` is the kernel constant. The returning state carries `continuation.callContinuation`, the
given continuation without its sequence, loop and switch frames. -/
theorem colorCode_clight (runtime : Concrete.Runtime.Interface) (c : Color)
    (initialMemory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel colorCode.codegen.program runtime)) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel colorCode.codegen.program runtime)
        (Clight1FunctionEntry colorCode.codegen.program runtime)
        (.calling (.internal colorCode.codegen.function)
          [.int c.tag.toUInt32] continuation initialMemory)
        traces (.returning (.int (colorCode c)) continuation.callContinuation finalMemory) :=
  match c with
  | .red => colorCode.codegen.returns.1 runtime initialMemory continuation
  | .green => colorCode.codegen.returns.2.1 runtime initialMemory continuation
  | .blue => colorCode.codegen.returns.2.2 runtime initialMemory continuation

end LeanCodegen.Source.ColorCode
