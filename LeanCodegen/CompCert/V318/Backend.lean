/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
SPDX-License-Identifier: LGPL-3.0-or-later
This file transcribes definitions of CompCert 3.18 (common/Smallstep.v),
Copyright Institut National de Recherche en Informatique et en Automatique (INRIA),
which INRIA distributes under the GNU Lesser General Public License 2.1 or later. This
file is distributed under the GNU Lesser General Public License 3.0 or later; see
LICENSES/LGPL-3.0-or-later.txt and NOTICE.
Authors: Robert Joseph George
-/

import LeanCodegen.CompCert.V318.Semantics.Steps

/-!
# Whole-program Clight semantics and termination

The trace algebra of the Lean Clight model, the mirrored pre-`SimplLocals`
whole-program semantics `clightSemantics`, its finite executions `Star`, and
`Terminates`, a complete finite execution from an initial state to a result.
`Terminates.ofClightSteps` packages a run of the Clight step relation.

The step from Clight to CompCert's assembly is proved in Rocq, not here. For
each closed program that `lake exe certify --compcert` exports, the generated
run file proves `leancodegen_asm_terminates` from CompCert's own
`Clight.semantics1` and `Compiler.transf_clight_program`.
-/
namespace LeanCodegen.CompCert.V318.BackendBridge

open LeanCodegen.CompCert.V318

/-- Observable traces form the concatenation algebra used by CompCert. -/
structure TraceAlgebra (Trace : Type) where
  empty : Trace
  append : Trace → Trace → Trace
  empty_append : ∀ trace, append empty trace = trace
  append_empty : ∀ trace, append trace empty = trace
  append_assoc :
    ∀ first second third,
      append (append first second) third =
        append first (append second third)

/-- Fold the per-transition traces retained by the Lean Clight relation. -/
def TraceAlgebra.concat
    {Trace : Type}
    (algebra : TraceAlgebra Trace) :
    List Trace → Trace
  | [] =>
      algebra.empty
  | trace :: traces =>
      algebra.append trace (algebra.concat traces)

/--
The trace algebra used for one concrete Clight model. Its identity is required
to be the same empty trace stored in `ClightSemantics.Model`.

`ClightTraceAlgebra.ofSubsingleton` (Simulation/Backend.lean) is the
instance for a model with at most one trace, such as `Concrete.clightModel`
under the dispatcher, whose trace type is `Unit`.
-/
structure ClightTraceAlgebra
    (model : ClightSemantics.Model)
    extends TraceAlgebra model.Trace where
  empty_eq : toTraceAlgebra.empty = model.emptyTrace

/-- A small-step whole-program semantics with observable traces and results. -/
structure Semantics (Trace Result : Type) where
  State : Type
  initial : State → Prop
  final : State → Result → Prop
  step : State → Trace → State → Prop

/--
Zero or more transitions, with both their count and concatenated trace
retained.
-/
inductive Star
    {Trace Result : Type}
    (algebra : TraceAlgebra Trace)
    (semantics : Semantics Trace Result) :
    Nat → semantics.State → Trace → semantics.State → Prop where
  | refl (state : semantics.State) :
      Star algebra semantics 0 state algebra.empty state
  | cons
      (head :
        semantics.step source headTrace middle)
      (tail :
        Star algebra semantics count middle tailTrace target) :
      Star algebra semantics (count + 1) source
        (algebra.append headTrace tailTrace) target

/-- The mirrored pre-`SimplLocals` Clight whole-program semantics. -/
def clightSemantics
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (program : Clight.ProgramInput) :
    Semantics model.Trace UInt32 where
  State :=
    ClightSemantics.State model
  initial :=
    ClightSemantics.InitialState model program
  final :=
    ClightSemantics.FinalState model
  step :=
    ClightSemantics.Step model functionEntry

/--
The existing checked-Clight multi-step derivation induces one accumulated
whole-program execution.
-/
theorem Star.ofClightSteps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {program : Clight.ProgramInput}
    (algebra : TraceAlgebra model.Trace)
    {source target : ClightSemantics.State model}
    {traces : List model.Trace}
    (execution :
      ClightSemantics.Steps model functionEntry source traces target) :
    Star algebra (clightSemantics model functionEntry program)
      traces.length source (algebra.concat traces) target := by
  induction execution with
  | refl state =>
      exact
        Star.refl
          (algebra := algebra)
          (semantics := clightSemantics model functionEntry program)
          state
  | cons head tail inductionHypothesis =>
      exact .cons head inductionHypothesis

/-- A complete finite execution from a program initial state to a result. -/
inductive Terminates
    {Trace Result : Type}
    (algebra : TraceAlgebra Trace)
    (semantics : Semantics Trace Result)
    (trace : Trace)
    (result : Result) : Prop where
  | intro
      (initialState finalState : semantics.State)
      (stepCount : Nat)
      (initial : semantics.initial initialState)
      (execution :
        Star algebra semantics stepCount initialState trace finalState)
      (final : semantics.final finalState result) :
      Terminates algebra semantics trace result

/--
Package an existing checked-Clight whole-program derivation as one terminating
behavior with its accumulated observable trace.
-/
theorem Terminates.ofClightSteps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {program : Clight.ProgramInput}
    (algebra : TraceAlgebra model.Trace)
    {initialState finalState : ClightSemantics.State model}
    {traces : List model.Trace}
    {result : UInt32}
    (initial :
      ClightSemantics.InitialState model program initialState)
    (execution :
      ClightSemantics.Steps model functionEntry
        initialState traces finalState)
    (final :
      ClightSemantics.FinalState model finalState result) :
    Terminates algebra (clightSemantics model functionEntry program)
      (algebra.concat traces) result :=
  .intro initialState finalState traces.length initial
    (Star.ofClightSteps algebra execution) final

end LeanCodegen.CompCert.V318.BackendBridge
