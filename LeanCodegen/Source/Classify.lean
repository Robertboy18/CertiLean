/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Examples.Cases

/-!
# From the definition `classify` to Clight

`certify_codegen classify` adds `classify.codegen.returns` in `EndToEnd.Examples.Cases`: for each
way through the `cases` blocks of the recorded impure body of `EndToEnd.Examples.classify` (a
`cases` on a colour byte with a nested `cases` with a default alternative in its first arm), the
Clight function of the program CompCert receives for `classify` returns the value of that way.
`classify_clight` takes its conjuncts for the five ways through the two `cases` blocks, with the
default alternative taken for the tags `1` and `2` of `d`: it is about that Clight function and the
kernel constant `classify`, with no premise.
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

namespace LeanCodegen.Source.Classify

/-- The Clight function `classify.codegen.function` of `classify.codegen.program`, the program
CompCert receives for `classify`, called on the bytes `c.tag` and `d.tag` and the words `x` and `y`,
returns `classify c d x y`, where `classify` is the kernel constant. The returning state carries
`continuation.callContinuation`, the given continuation without its sequence, loop and switch
frames. -/
theorem classify_clight (runtime : Concrete.Runtime.Interface) (c d : Color) (x y : UInt32)
    (initialMemory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel classify.codegen.program runtime)) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel classify.codegen.program runtime)
        (Clight1FunctionEntry classify.codegen.program runtime)
        (.calling (.internal classify.codegen.function)
          [.int c.tag.toUInt32, .int d.tag.toUInt32, .int x, .int y] continuation initialMemory)
        traces (.returning (.int (classify c d x y)) continuation.callContinuation finalMemory) :=
  match c, d with
  | .red, .red => classify.codegen.returns.1 x y runtime initialMemory continuation
  | .red, .green => classify.codegen.returns.2.1 x y runtime initialMemory continuation
  | .red, .blue => classify.codegen.returns.2.2.1 x y runtime initialMemory continuation
  | .green, d => classify.codegen.returns.2.2.2.1 d.tag x y runtime initialMemory continuation
  | .blue, d => classify.codegen.returns.2.2.2.2 d.tag x y runtime initialMemory continuation

end LeanCodegen.Source.Classify
