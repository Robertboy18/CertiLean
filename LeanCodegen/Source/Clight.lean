/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.ScalarRow
import LeanCodegen.Simulation.Concrete.RootEntry
import LeanCodegen.Source.Model

/-!
# From a top-half source run to a Clight call

The closed bottom-half examples (`EndToEnd.X.execution`) relate every source run of a recorded
body, from their entry state, to a run of the Clight function CompCert receives, through
`ResultRelation`. The top half supplies one source run, in the closed model of
the recorded program, that returns the representation of the kernel definition's value.
`returns_of_execution` composes the two, for every returned scalar: the Clight call returns the
Clight value of that scalar (`EndToEnd.scalarValue`); `returns_of_source` is the case of a
simulation for every choice of the projection-helper identifiers. Each
`Source.X.x_clight` theorem is this composition for one example; the `returns` theorems of
`EndToEnd.FlipLoop`, `ShiftLoop`, `JoinLit` and `ToneOf` are it at their `UInt8` and `UInt32`
results.

The `Option UInt32` examples pass `optionArgs o`, which points into the heap of
`(objectSource o).1`; their specifications ask that the caller's heap extend it (`OptionHeld`).
-/

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC

namespace LeanCodegen.Source

/-- The argument `o : Option UInt32` as source values: `lean_box(0)` for `none`, the address of
the `Option.some` object of `objectSource` for `some n`. -/
def optionArgs (o : Option UInt32) : List LeanCodegen.Runtime.Value := [(objectSource o).2]

/-- The heap of `s` holds the object of `o`: `s` extends the state of `objectSource o`. -/
def OptionHeld (s : LeanCodegen.Runtime.State) (o : Option UInt32) : Prop :=
  Model.Grow (objectSource o).1 s

/-- The state of `objectSource o` is valid. -/
theorem inv_objectSource (o : Option UInt32) : Model.Inv (objectSource o).1 := by
  cases o with
  | none => exact Model.inv_empty
  | some n => exact (Model.allocate_frame _ Model.inv_empty _).2.1

/-- A returned scalar is related only to a Clight return of its Clight value
(`EndToEnd.scalarValue`) to the return continuation of the relation. -/
theorem returning_of_resultRelation {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {returnContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {scalar : LeanCodegen.Runtime.Scalar}
    {s₁ : LeanCodegen.Runtime.State}
    {target : ClightSemantics.State (clightModel program runtime)}
    (h : ResultRelation program runtime primitives projectionIds
      returnContinuation targetLocals
      rootAllocation (.returned (.scalar scalar) s₁) target) :
    ∃ m, target = .returning (EndToEnd.scalarValue scalar) returnContinuation m := by
  cases target with
  | returning value k m =>
      obtain ⟨rfl, _, _, _, valueRelated⟩ := h
      obtain rfl := valueRelated.representation.target_unique
        (EndToEnd.valueRelation_scalarValue _ scalar)
      exact ⟨m, rfl⟩
  | _ => cases h

/-- A source run of `body` from `s₀` that returns the scalar `scalar`, and a bottom-half
simulation of every source run of `body` from `s₀` by the Clight call `call` (for the
projection-helper identifiers `projectionIds` and the return continuation
`returnContinuation`), give a Clight run of `call` that returns the Clight value of `scalar`
(`EndToEnd.scalarValue`) to `returnContinuation`. -/
theorem returns_of_execution {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {returnContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {entry : ClightSemantics.FunctionEntry (clightModel program runtime)}
    {call : ClightSemantics.State (clightModel program runtime)}
    {s₀ : LeanCodegen.Runtime.State} {body : Code .impure} {scalar : LeanCodegen.Runtime.Scalar}
    (source : ∃ r s₁, Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty s₀ body
      (.returned r s₁) ∧ r = .scalar scalar)
    (execution : ∀ {res : ExecResult (LeanCodegen.Runtime.model primitives)},
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty s₀ body res →
      ∃ entryLocals rootAllocation traces target,
        ClightSemantics.Steps (clightModel program runtime) entry call traces target ∧
        ResultRelation program runtime primitives projectionIds
          returnContinuation entryLocals
          rootAllocation res target) :
    ∃ traces m,
      ClightSemantics.Steps (clightModel program runtime) entry call traces
        (.returning (EndToEnd.scalarValue scalar) returnContinuation m) := by
  obtain ⟨r, s₁, hexec, rfl⟩ := source
  obtain ⟨_, _, traces, target, steps, related⟩ := execution hexec
  obtain ⟨m, rfl⟩ := returning_of_resultRelation related
  exact ⟨traces, m, steps⟩

/-- `returns_of_execution` for a bottom-half simulation that holds for every choice of the
projection-helper identifiers. -/
theorem returns_of_source {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {returnContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {entry : ClightSemantics.FunctionEntry (clightModel program runtime)}
    {call : ClightSemantics.State (clightModel program runtime)}
    {s₀ : LeanCodegen.Runtime.State} {body : Code .impure} {scalar : LeanCodegen.Runtime.Scalar}
    (source : ∃ r s₁, Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty s₀ body
      (.returned r s₁) ∧ r = .scalar scalar)
    (execution : ∀ (projectionIds : ProjectionHeaderClight.Identifiers)
      {res : ExecResult (LeanCodegen.Runtime.model primitives)},
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty s₀ body res →
      ∃ entryLocals rootAllocation traces target,
        ClightSemantics.Steps (clightModel program runtime) entry call traces target ∧
        ResultRelation program runtime primitives projectionIds
          returnContinuation entryLocals
          rootAllocation res target) :
    ∃ traces m,
      ClightSemantics.Steps (clightModel program runtime) entry call traces
        (.returning (EndToEnd.scalarValue scalar) returnContinuation m) :=
  returns_of_execution (projectionIds := ⟨.one, .one, .one, .one, .one, .one, .one, .one, .one,
    .one, .one, .one, .one, .one, .one, .one, .one, .one, .one, .one, .one, .one⟩) source
    (execution _)

end LeanCodegen.Source
