/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Examples
import LeanCodegen.Source.Clight
import LeanCodegen.Source.Sx

/-!
# From the definition `identity` to Clight

The top half proves, through `Model.uint32_source` on the concrete model, that the recorded
impure body of `EndToEnd.Examples.identity` (`return x`) computes the kernel function
`identity` in the closed program. The bottom half is `identity.codegen.refines`, which
`certify_codegen identity` adds in `EndToEnd.Examples`: it holds for every primitive set, so it
applies to the closed model unchanged; `returns_of_source` composes the two. `identity_clight`
is about the Clight function of the program CompCert receives and the kernel constant
`identity`, with no premise; it is the statement of `identity.codegen.returns` with the result
read through the source semantics instead of from the body's text.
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

namespace LeanCodegen.Source.Identity

/-- The recorded program of `identity`. -/
noncomputable def program : List (Decl .impure) := [identity.codegen.input.declaration]

/-- The identity body meets its spec. -/
theorem step_identity :
    Step (Model.uint32Specs (fun n : UInt32 => [.scalar (.uint32 n)]) identity) program Model.prim
      (fun _ _ => False) identity.codegen.input.declaration :=
  Model.uint32_step identity.codegen.ready.value fun _ _ _ hinv _ => ⟨_, rfl, by sx_scalar⟩

/-- The closed model's primitives: `Model.prims` with the closed call relation of `program`. -/
noncomputable def closedPrims : Runtime.Primitives :=
  { Model.prims with call := closedCall program Model.prim Model.enter Model.leave }

/-- From the entry state of `identity.codegen.params` on `n`, the recorded body `identity.codegen.code`
runs in the closed model and returns the representation of `identity n`. -/
theorem identity_source (n : UInt32) :
    ∃ r s₁, Exec (Runtime.model closedPrims) JoinEnv.empty
        (entryState identity.codegen.params [.uint32 n]) identity.codegen.code (.returned r s₁) ∧
      r = .scalar (.uint32 (identity n)) :=
  Model.uint32_source (fun n : UInt32 => [.scalar (.uint32 n)]) identity identity.codegen.ready.value
    step_identity n Model.inv_empty trivial (s₀ := entryState identity.codegen.params [.uint32 n]) rfl

/-- The Clight function `identity.codegen.function` of `identity.codegen.program`, the program
CompCert receives for `identity`, called on `n`, returns `identity n`, where `identity` is the kernel
constant. The returning state carries `continuation.callContinuation`, the given continuation
without its sequence, loop and switch frames. -/
theorem identity_clight
    (runtime : LeanCodegen.CompCert.V318.Concrete.Runtime.Interface) (n : UInt32)
    (initialMemory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel identity.codegen.program runtime)) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel identity.codegen.program runtime)
        (Clight1FunctionEntry identity.codegen.program runtime)
        (.calling (.internal identity.codegen.function) [.int n] continuation initialMemory)
        traces (.returning (.int (identity n)) continuation.callContinuation finalMemory) :=
  returns_of_source (identity_source n) fun ids _ h =>
    identity.codegen.refines runtime closedPrims trivial ids [.uint32 n] rfl initialMemory
      continuation _ h

end LeanCodegen.Source.Identity
