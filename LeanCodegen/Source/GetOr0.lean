/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.GetOr0
import LeanCodegen.Source.Clight
import LeanCodegen.Source.Sx

/-!
# From the definition `getOr0` to Clight

The top half proves, through `Model.uint32_source` on the concrete model, that the recorded
impure body of `EndToEnd.GetOr0.getOr0` (a `cases` on the tag of an `Option UInt32` object: the
literal `0` for `none`; for `some n` the projection of field 0 and its `UInt32` unbox) computes
the kernel function `getOr0` in the closed program. The argument is `lean_box(0)` for `none` and
the address of an `Option.some` object for `some n`, held in the caller's heap (`OptionHeld`);
the unbox is `Runtime.UnboxEvaluation`, the boxing relation of `Model.prims`.
`returns_of_execution` composes the run with the bottom half's `EndToEnd.GetOr0.execution`:
`getOr0_clight` is about the Clight function of the program CompCert receives and the kernel
constant `getOr0`, with no premise.
-/

open Lean Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EndToEnd.GetOr0

namespace LeanCodegen.Source.GetOr0

/-- The recorded program of `getOr0`. -/
def program : List (Decl .impure) := [internalDeclaration]

/-- The body of `getOr0` meets its spec. -/
theorem step_getOr0 :
    Step (Model.uint32Specs optionArgs getOr0 OptionHeld) program Model.prim (fun _ _ => False)
      internalDeclaration :=
  Model.uint32_step value_eq fun o _ hheld _ _ => ⟨_, rfl, by
    cases o with
    | none => sx_scalar
    | some n =>
        apply wp_cases
        sx_read
        exact congrArg (Option.map (·.header.tag)) (hheld.2 0 _ rfl)
        rfl
        apply wp_let
        case he =>
          exact .objectProjection (by sx_read)
            (LeanCodegen.Runtime.ObjectProjection.constructor (hheld.2 0 _ rfl) rfl rfl)
        apply wp_let
        case he => exact .unbox (by sx_read) LeanCodegen.Runtime.UnboxEvaluation.uint32
        apply wp_return
        sx_read
        refine ⟨?_, by sx_grow, by assumption⟩
        rw [show n.toNat.toUInt32 = n from UInt32.ofNat_toNat]
        rfl⟩

/-- The closed model's primitives: `Model.prims` with the closed call relation of `program`. -/
def closedPrims : Runtime.Primitives :=
  { Model.prims with call := closedCall program Model.prim Model.enter Model.leave }

/-- From the bottom half's entry state, the recorded body runs in the closed model and returns
the representation of `getOr0 o`. -/
theorem getOr0_source (o : Option UInt32) :
    ∃ r s₁, Exec (Runtime.model closedPrims) JoinEnv.empty (entryState o) code
        (.returned r s₁) ∧ r = .scalar (.uint32 (getOr0 o)) :=
  Model.uint32_source optionArgs _ value_eq step_getOr0 o (inv_objectSource o)
    (Model.Grow.refl _) (s₀ := entryState o) (by cases o <;> rfl)

/-- The Clight function that CompCert's input program defines for `getOr0`, called on the C
representation of `o` (`lean_box(0)` for `none`, a fresh `Option.some` block for `some n`) in the
memory that holds it, returns `getOr0 o`, where `getOr0` is the kernel constant.
The returning state carries `continuation.callContinuation`, the given continuation without its
sequence, loop and switch frames. -/
theorem getOr0_clight (base : Concrete.Runtime.Interface) (o : Option UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (IsScalarRuntimeLayer.extend base))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked (IsScalarRuntimeLayer.extend base))
        (Clight1FunctionEntry checked (IsScalarRuntimeLayer.extend base))
        (.calling (.internal lowered.function) [(objectArgument initialMemory o).2] continuation
          (objectArgument initialMemory o).1)
        traces (.returning (.int (getOr0 o)) continuation.callContinuation finalMemory) :=
  returns_of_execution (getOr0_source o) fun h =>
    execution base closedPrims _
      ⟨fun _ _ _ _ h => h, ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩, rfl⟩
      o initialMemory continuation _ h

end LeanCodegen.Source.GetOr0
