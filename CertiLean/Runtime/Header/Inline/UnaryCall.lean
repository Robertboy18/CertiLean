/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Laws

/-!
# Calls of a unary function

`UnaryCall program runtime symbol domain codomain argument result count` states that `program`
defines `symbol` as a function of the Clight type with parameter type `domain`, return type
`codomain` and the default calling convention, and that from every memory its call on `argument`
returns `result` in `count` silent steps of the CompCert 3.18 Clight1 semantics, for every call
continuation, keeping every existing block. It covers this one argument only.

`UnaryCall.statement`: given a `UnaryCall`, distinct definition names, a local environment that
does not bind `symbol`, and an argument expression that evaluates to `argument` at `domain` for
every temporary environment, the call statement of `symbol` on that expression steps to `skip` in
`count + 2` silent steps (the call, the run of the callee, the return), with `result` stored in the
optional destination temporary (`setOptionalTemp`), for every temporary environment and
continuation, keeping every existing block.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete

open ClightSemantics

/-- A unary symbol's ABI and its block-preserving run on one particular argument. -/
structure UnaryCall (program : CheckedProgram) (runtime : Runtime.Interface) (symbol : Clight.Ident)
    (domain codomain : Clight.CType) (argument result : Value) (count : Nat) : Prop where
  resolved : ∃ fundef, (symbol, .function fundef) ∈ program.input.definitions ∧
    fundefType fundef = .function [domain] codomain Clight.defaultCallingConvention ∧
    ∀ initial, ∃ final, initial.PreservesExistingBlocks final ∧ ∀ continuation,
      continuation.IsCall → Steps (clightModel program runtime)
        (FunctionEntry1 (clightModel program runtime) (allocator program runtime))
        (.calling fundef [argument] continuation initial) (List.replicate count runtime.emptyTrace)
        (.returning result continuation final)

/-- A call statement enters the resolved function and resumes the caller with its result. -/
theorem UnaryCall.statement {program : CheckedProgram} {runtime : Runtime.Interface}
    {symbol : Clight.Ident} {domain codomain : Clight.CType} {argument result : Value} {count : Nat}
    (run : UnaryCall program runtime symbol domain codomain argument result count)
    (names : (program.input.definitions.map Prod.fst).Nodup)
    {locals : LocalEnvironment (clightModel program runtime)} (unshadowed : locals.lookup symbol = none)
    (function : Clight.Function) (destination : Option Clight.Ident) (expression : Clight.Expr)
    (initial : Memory.State) (args : ∀ temps, EvalExprList (clightModel program runtime)
      locals temps initial [expression] [domain] [argument]) :
    ∃ final, initial.PreservesExistingBlocks final ∧ ∀ temps continuation,
      Steps (clightModel program runtime) (FunctionEntry1 (clightModel program runtime) (allocator program runtime))
        (.executing function (.call destination (.variable symbol (.function [domain] codomain
          Clight.defaultCallingConvention)) [expression]) continuation locals temps initial)
        (runtime.emptyTrace :: (List.replicate count runtime.emptyTrace ++ [runtime.emptyTrace]))
        (.executing function .skip continuation locals (setOptionalTemp destination result temps) final) := by
  obtain ⟨fundef, member, type, execute⟩ := run.resolved
  let resolution := (Laws.globalEnvironment program runtime initial).resolveFunctionMember names member locals unshadowed
  obtain ⟨final, preserved, subcall⟩ := execute initial
  refine ⟨final, preserved, fun temps continuation => .cons (.call (argumentTypes := [domain])
    (resultType := codomain) (convention := Clight.defaultCallingConvention) rfl
    (type ▸ resolution.evaluation temps) (args temps) resolution.findFunction type) ?_⟩
  exact (subcall (.call destination function locals temps continuation) trivial).trans (.single .returnState)

end CertiLean.CompCert.V318.Concrete
