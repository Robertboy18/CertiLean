/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanExamples.Examples
import CertiLean.EndToEnd.Clight
import CertiLean.Source.Sx

/-!
# From the definition `identity` to Clight

The top half proves, through `Model.uint32_source` on the concrete model, that the recorded
impure body of `EndToEnd.Examples.identity` (`return x`) computes the kernel function
`identity` in the closed program. The bottom half is `identity.certified.refines`, which
`certilean identity` adds in `CertiLeanExamples.Examples`: it holds for every primitive set, so it
applies to the closed model unchanged; `returns_of_source` composes the two. `identity_clight`
is about the Clight function of the program CompCert receives and the kernel constant
`identity`, with no premise; it is the statement of `identity.certified.returns` with the result
read through the source semantics instead of from the body's text.
-/

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd (entryState)
open CertiLean.EndToEnd.Examples

namespace CertiLean.Source.Identity

/-- The recorded program of `identity`. -/
noncomputable def program : List (Decl .impure) := [identity.certified.input.declaration]

/-- The identity body meets its spec. -/
theorem step_identity :
    Step (Model.uint32Specs (fun n : UInt32 => [.scalar (.uint32 n)]) identity) program Model.prim
      (fun _ _ => False) identity.certified.input.declaration :=
  Model.uint32_step identity.certified.ready.value fun _ _ _ hinv _ => ⟨_, rfl, by sx_scalar⟩

/-- From the entry state of `identity.certified.params` on `n`, the recorded body `identity.certified.code`
runs in the closed model and returns the representation of `identity n`. -/
theorem identity_source (n : UInt32) :
    ∃ r s₁, Exec (Runtime.model (closedPrims program)) JoinEnv.empty
        (entryState identity.certified.params [.uint32 n]) identity.certified.code (.returned r s₁) ∧
      r = .scalar (.uint32 (identity n)) :=
  Model.uint32_source (fun n : UInt32 => [.scalar (.uint32 n)]) identity identity.certified.ready.value
    step_identity n Model.inv_empty trivial (s₀ := entryState identity.certified.params [.uint32 n]) rfl

/-- The Clight function `identity.certified.function` of `identity.certified.program`, the program
CompCert receives for `identity`, called on `n`, returns `identity n`, where `identity` is the kernel
constant. The returning state carries `continuation.callContinuation`, the given continuation
without its sequence, loop and switch frames. -/
theorem identity_clight
    (runtime : CertiLean.CompCert.V318.Concrete.Runtime.Interface) (n : UInt32)
    (initialMemory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel identity.certified.program runtime)) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel identity.certified.program runtime)
        (Clight1FunctionEntry identity.certified.program runtime)
        (.calling (.internal identity.certified.function) [.int n] continuation initialMemory)
        traces (.returning (.int (identity n)) continuation.callContinuation finalMemory) :=
  returns_of_source (identity_source n) fun ids _ h =>
    identity.certified.refines runtime (closedPrims program) trivial ids [.uint32 n] rfl initialMemory
      continuation _ h

end CertiLean.Source.Identity
