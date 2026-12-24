/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanExamples.Examples.Cases

/-!
# From the definition `classify` to Clight

`certilean classify` adds `classify.certified.returns` in `CertiLeanExamples.Examples.Cases`: for each
way through the `cases` blocks of the recorded impure body of `EndToEnd.Examples.classify` (a
`cases` on a colour byte with a nested `cases` with a default alternative in its first arm), the
Clight function of the program CompCert receives for `classify` returns the value of that way.
`classify_clight` takes its conjuncts for the five ways through the two `cases` blocks, with the
default alternative taken for the tags `1` and `2` of `d`: it is about that Clight function and the
kernel constant `classify`, with no premise.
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

namespace CertiLean.Source.Classify

/-- The Clight function `classify.certified.function` of `classify.certified.program`, the program
CompCert receives for `classify`, called on the bytes `c.tag` and `d.tag` and the words `x` and `y`,
returns `classify c d x y`, where `classify` is the kernel constant. The returning state carries
`continuation.callContinuation`, the given continuation without its sequence, loop and switch
frames. -/
theorem classify_clight (runtime : Concrete.Runtime.Interface) (c d : Color) (x y : UInt32)
    (initialMemory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel classify.certified.program runtime)) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel classify.certified.program runtime)
        (Clight1FunctionEntry classify.certified.program runtime)
        (.calling (.internal classify.certified.function)
          [.int c.tag.toUInt32, .int d.tag.toUInt32, .int x, .int y] continuation initialMemory)
        traces (.returning (.int (classify c d x y)) continuation.callContinuation finalMemory) :=
  match c, d with
  | .red, .red => classify.certified.returns.1 x y runtime initialMemory continuation
  | .red, .green => classify.certified.returns.2.1 x y runtime initialMemory continuation
  | .red, .blue => classify.certified.returns.2.2.1 x y runtime initialMemory continuation
  | .green, d => classify.certified.returns.2.2.2.1 d.tag x y runtime initialMemory continuation
  | .blue, d => classify.certified.returns.2.2.2.2 d.tag x y runtime initialMemory continuation

end CertiLean.Source.Classify
