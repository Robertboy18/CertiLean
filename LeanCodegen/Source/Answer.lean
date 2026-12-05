/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Examples
import LeanCodegen.Source.Clight
import LeanCodegen.Source.Sx

/-!
# From the definition `answer` to Clight

The top half proves, through `Model.uint32_source` on the concrete model, that the recorded
impure body of `EndToEnd.Examples.answer` computes the kernel function `answer` in the closed
program. The bottom half is `answer.codegen.refines`, which `certify_codegen answer` adds in
`EndToEnd.Examples`: it holds for every primitive set whose literal primitive is the concrete
literal relation, which the closed model's is, so it applies to the closed model;
`returns_of_source` composes the two. `answer_clight` is about the Clight function of the
program CompCert receives and the kernel constant `answer`, with no premise.
-/

open Lean Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EndToEnd (entryState)
open LeanCodegen.EndToEnd.Examples

namespace LeanCodegen.Source.Answer

/-- The recorded program of `answer`. -/
noncomputable def program : List (Decl .impure) := [answer.codegen.input.declaration]

/-- The answer body meets its spec. -/
theorem step_answer :
    Step (Model.uint32Specs (fun n : UInt32 => [.scalar (.uint32 n)]) answer) program Model.prim
      (fun _ _ => False) answer.codegen.input.declaration :=
  Model.uint32_step answer.codegen.ready.value fun _ _ _ hinv _ => ⟨_, rfl, by sx_scalar⟩

/-- The closed model's primitives: `Model.prims` with the closed call relation of `program`. -/
noncomputable def closedPrims : Runtime.Primitives :=
  { Model.prims with call := closedCall program Model.prim Model.enter Model.leave }

/-- From the entry state of `answer.codegen.params` on `n`, the recorded body `answer.codegen.code`
runs in the closed model and returns the representation of `answer n`. -/
theorem answer_source (n : UInt32) :
    ∃ r s₁, Exec (Runtime.model closedPrims) JoinEnv.empty
        (entryState answer.codegen.params [.uint32 n]) answer.codegen.code (.returned r s₁) ∧
      r = .scalar (.uint32 (answer n)) :=
  Model.uint32_source (fun n : UInt32 => [.scalar (.uint32 n)]) answer answer.codegen.ready.value
    step_answer n Model.inv_empty trivial (s₀ := entryState answer.codegen.params [.uint32 n]) rfl

/-- The Clight function `answer.codegen.function` of `answer.codegen.program`, the program
CompCert receives for `answer`, called on `n`, returns `answer n`, where `answer` is the kernel
constant. The returning state carries `continuation.callContinuation`, the given continuation
without its sequence, loop and switch frames. -/
theorem answer_clight
    (runtime : LeanCodegen.CompCert.V318.Concrete.Runtime.Interface) (n : UInt32)
    (initialMemory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel answer.codegen.program runtime)) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel answer.codegen.program runtime)
        (Clight1FunctionEntry answer.codegen.program runtime)
        (.calling (.internal answer.codegen.function) [.int n] continuation initialMemory)
        traces (.returning (.int (answer n)) continuation.callContinuation finalMemory) :=
  returns_of_source (answer_source n) fun ids _ h =>
    answer.codegen.refines runtime closedPrims (fun _ _ _ _ h => h) ids [.uint32 n] rfl initialMemory
      continuation _ h

end LeanCodegen.Source.Answer
