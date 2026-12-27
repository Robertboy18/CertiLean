/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all CertiLeanExamples.IsSome
public import CertiLeanExamples.IsSome
public import CertiLean.EndToEnd.Clight
public import CertiLean.Source.Sx

/-!
# From the definition `isSome'` to Clight

The top half proves, through `Model.uint32_source` on the concrete model, that the recorded
impure body of `EndToEnd.IsSome.isSome'` (a `cases` on the tag of an `Option UInt32` object whose
alternatives bind and return a literal) computes the kernel function `isSome'` in the closed
program. The argument is `lean_box(0)` for `none` and the address of an `Option.some` object for
`some n`; the specification asks that the caller's heap contain that object (`OptionHeld`).
`returns_of_source` composes the run with the bottom half's `EndToEnd.IsSome.execution`:
`isSome_clight` is about the Clight function of the program CompCert receives and the kernel
constant `isSome'`, with no premise.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd.IsSome

namespace CertiLean.Source.IsSome

/-- The body of `isSome'` meets its spec. -/
theorem step_isSome :
    Step (Model.uint32Specs optionArgs isSome' OptionHeld) [internalDeclaration] Model.prim (fun _ _ => False)
      internalDeclaration :=
  Model.uint32_step value_eq fun o _ hholds hinv _ => ⟨_, rfl, by
    cases o with
    | none => sx_scalar
    | some n =>
        apply wp_cases
        sx_read
        exact congrArg (Option.map (·.header.tag)) (hholds.2 0 _ rfl)
        rfl
        sx_scalar⟩

/-- From the bottom half's entry state, the recorded body runs in the closed model and returns
the representation of `isSome' o`. -/
theorem isSome_source (o : Option UInt32) :
    ∃ r s₁, Exec (Runtime.model (closedPrims [internalDeclaration])) JoinEnv.empty (entryState o) code
        (.returned r s₁) ∧ r = .scalar (.uint32 (isSome' o)) :=
  Model.uint32_source optionArgs _ value_eq step_isSome o (inv_objectSource o)
    (Model.Grow.refl _) (s₀ := entryState o) (by cases o <;> rfl)

/-- The Clight function that CompCert's input program defines for `isSome'`, called on the C
representation of `o` (`lean_box(0)` for `none`, a fresh `Option.some` block for `some n`) in the
memory that holds it, returns `isSome' o`, where `isSome'` is the kernel constant.
The returning state carries `continuation.callContinuation`, the given continuation without its
sequence, loop and switch frames. -/
theorem isSome_clight (base : Concrete.Runtime.Interface) (o : Option UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (IsScalarRuntimeLayer.extend base))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked (IsScalarRuntimeLayer.extend base))
        (Clight1FunctionEntry checked (IsScalarRuntimeLayer.extend base))
        (.calling (.internal lowered.function) [(objectArgument initialMemory o).2] continuation
          (objectArgument initialMemory o).1)
        traces (.returning (.int (isSome' o)) continuation.callContinuation finalMemory) :=
  returns_of_source (isSome_source o) fun ids _ h =>
    execution base (closedPrims [internalDeclaration]) ids (fun _ _ _ _ h => h) o initialMemory continuation _ h

end CertiLean.Source.IsSome
