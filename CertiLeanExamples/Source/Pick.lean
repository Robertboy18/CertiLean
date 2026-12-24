/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanExamples.Examples.Cases

/-!
# From the definition `pick` to Clight

`certilean pick` adds `pick.certified.returns` in `CertiLeanExamples.Examples.Cases`: for each way
through the `cases` blocks of the recorded impure body of `EndToEnd.Examples.pick` (a `cases` on the
colour byte returning one of three words), the Clight function of the program CompCert receives for
`pick` returns the value of that way. `pick_clight` takes its conjuncts for the three arms: it is
about that Clight function and the kernel constant `pick`, with no premise.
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

namespace CertiLean.Source.Pick

/-- The Clight function `pick.certified.function` of `pick.certified.program`, the program CompCert
receives for `pick`, called on the byte `c.tag` and the words `x`, `y` and `z`, returns
`pick c x y z`, where `pick` is the kernel constant. The returning state carries
`continuation.callContinuation`, the given continuation without its sequence, loop and switch
frames. -/
theorem pick_clight (runtime : Concrete.Runtime.Interface) (c : Color) (x y z : UInt32)
    (initialMemory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel pick.certified.program runtime)) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel pick.certified.program runtime)
        (Clight1FunctionEntry pick.certified.program runtime)
        (.calling (.internal pick.certified.function)
          [.int c.tag.toUInt32, .int x, .int y, .int z] continuation initialMemory)
        traces (.returning (.int (pick c x y z)) continuation.callContinuation finalMemory) :=
  match c with
  | .red => pick.certified.returns.1 x y z runtime initialMemory continuation
  | .green => pick.certified.returns.2.1 x y z runtime initialMemory continuation
  | .blue => pick.certified.returns.2.2 x y z runtime initialMemory continuation

end CertiLean.Source.Pick
