/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Examples.Cases

/-!
# From the definition `pick` to Clight

`certify_codegen pick` adds `pick.codegen.returns` in `EndToEnd.Examples.Cases`: for each way
through the `cases` blocks of the recorded impure body of `EndToEnd.Examples.pick` (a `cases` on the
colour byte returning one of three words), the Clight function of the program CompCert receives for
`pick` returns the value of that way. `pick_clight` takes its conjuncts for the three arms: it is
about that Clight function and the kernel constant `pick`, with no premise.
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

namespace LeanCodegen.Source.Pick

/-- The Clight function `pick.codegen.function` of `pick.codegen.program`, the program CompCert
receives for `pick`, called on the byte `c.tag` and the words `x`, `y` and `z`, returns
`pick c x y z`, where `pick` is the kernel constant. The returning state carries
`continuation.callContinuation`, the given continuation without its sequence, loop and switch
frames. -/
theorem pick_clight (runtime : Concrete.Runtime.Interface) (c : Color) (x y z : UInt32)
    (initialMemory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel pick.codegen.program runtime)) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel pick.codegen.program runtime)
        (Clight1FunctionEntry pick.codegen.program runtime)
        (.calling (.internal pick.codegen.function)
          [.int c.tag.toUInt32, .int x, .int y, .int z] continuation initialMemory)
        traces (.returning (.int (pick c x y z)) continuation.callContinuation finalMemory) :=
  match c with
  | .red => pick.codegen.returns.1 x y z runtime initialMemory continuation
  | .green => pick.codegen.returns.2.1 x y z runtime initialMemory continuation
  | .blue => pick.codegen.returns.2.2 x y z runtime initialMemory continuation

end LeanCodegen.Source.Pick
