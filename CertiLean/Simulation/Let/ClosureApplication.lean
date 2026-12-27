/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Call.Closure
public import CertiLean.Simulation.Locals.Declared

/-!
# Execution of the statement of a closure-application let

The emitter turns `let x := f y₁ … yₙ` with `n ≤ closureMaxArgs` into `x = lean_apply_n(f, y₁, …,
yₙ);` (`Direct.emitClosureApplication`), which CompCert's expression
simplification lowers to the call of the header's `lean_apply_n` into a fresh temporary followed
by the store of the temporary into the destination local
(`closureApplicationClightStatement`). In the generated function of `applyTo` of
`EndToEnd.PairWith` this is the first statement of the body.

* `closureApplicationClightStatement`: that statement, for the resolved header declaration of
  `lean_apply_n`, the destination local, the argument expressions and the fresh temporary;
* `ClosureApplicationLetExecution`: one run of it in a Clight model: the resolved helper, the
  evaluated arguments, the external call of `lean_apply_n` and the store of the converted result;
* `ClosureApplicationLetExecution.steps`: the run takes the statement to `skip` in eight steps
  whose only non-empty trace is the trace of the external call.
-/

@[expose] public section

namespace CertiLean.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318

/--
The checked Clight lowering of `x = lean_apply_n(f, y₁, …, yₙ);` for the resolved header
declaration `header` of `lean_apply_n`: the call of `header.identifier` at the function type of
`lean_apply_n` on `arguments` into the fresh temporary of `fresh`, then the store of that
temporary into the destination local of `destination`.
-/
def closureApplicationClightStatement
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {arity : ClosureApplicationHeaderClight.FixedArity}
    (header :
      ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate clightContext runtimeHeader
        arity)
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState declaration)
    (arguments : List Clight.Expr)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)) :
    Clight.Statement :=
  .sequence
    (.sequence .skip
      (.call (some fresh.identifier)
        (.variable header.identifier
          (ClosureApplicationHeaderClight.fixedFunctionType clightContext arity))
        arguments))
    (.assign
      (ToClight.localExpr destination.generatedLocal.binding)
      (.tempVariable fresh.identifier (RuntimeHeaderClight.objectPointerType clightContext)))

/--
One run of `closureApplicationClightStatement header destination arguments fresh` in the model
`model` from `initialMemory` to `finalMemory`: the helper `lean_apply_n` resolved from the
complete program (`FixedResolvedTarget`), the argument expressions evaluated and converted to its
`n + 1` object-pointer parameters, its external call returning `resultValue` in `callMemory` with
trace `trace`, and the store of the converted result into the block of the destination local.
-/
structure ClosureApplicationLetExecution
    {model : ClightSemantics.Model}
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {arity : ClosureApplicationHeaderClight.FixedArity}
    (header :
      ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate clightContext runtimeHeader
        arity)
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState declaration)
    (arguments : List Clight.Expr)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory) : Type where
  target :
    ClosureApplicationExecution.FixedResolvedTarget model targetLocals targetTemps initialMemory
      clightContext arity header
  argumentValues : List model.Value
  argumentEvaluation :
    ClightSemantics.EvalExprList model targetLocals targetTemps initialMemory arguments
      (List.replicate (arity.value + 1) (RuntimeHeaderClight.objectPointerType clightContext))
      argumentValues
  trace : model.Trace
  resultValue : model.Value
  callMemory : model.Memory
  externalCall :
    model.externalCall
      (ToClight.externalFunction clightContext
        (ClosureApplicationHeaderClight.fixedSpec clightContext arity).name
        (ToClight.externalSignature
          (ClosureApplicationHeaderClight.fixedSpec clightContext arity).arguments
          (ClosureApplicationHeaderClight.fixedSpec clightContext arity).result
          Clight.defaultCallingConvention))
      argumentValues initialMemory trace resultValue callMemory
  block : model.Block
  convertedValue : model.Value
  localLookup :
    targetLocals destination.generatedLocal.binding.identifier =
      some (block, destination.generatedLocal.binding.type)
  castResult :
    model.cast resultValue (RuntimeHeaderClight.objectPointerType clightContext)
        destination.generatedLocal.binding.type callMemory =
      some convertedValue
  assignResult :
    model.assign destination.generatedLocal.binding.type callMemory block model.zeroOffset
      model.fullBitfield convertedValue finalMemory

/--
The run of `execution` takes `closureApplicationClightStatement` to `skip` in eight steps whose
only non-empty trace is the trace of the call of `lean_apply_n`. The final temporaries bind the
fresh temporary of `fresh` to the result of the call, and the final memory is `finalMemory`.
-/
theorem ClosureApplicationLetExecution.steps
    {model : ClightSemantics.Model}
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {arity : ClosureApplicationHeaderClight.FixedArity}
    {header :
      ClosureApplicationHeaderClight.FixedHeaderBoundaryCertificate clightContext runtimeHeader
        arity}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext clightContext loweringState declaration}
    {arguments : List Clight.Expr}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    (execution :
      ClosureApplicationLetExecution header destination arguments targetLocals targetTemps
        initialMemory finalMemory)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext))
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.executing caller
        (closureApplicationClightStatement header destination arguments fresh)
        continuation targetLocals targetTemps initialMemory)
      [model.emptyTrace, model.emptyTrace, model.emptyTrace,
        model.emptyTrace, execution.trace, model.emptyTrace,
        model.emptyTrace, model.emptyTrace]
      (.executing caller .skip continuation targetLocals
        (targetTemps.set fresh.identifier execution.resultValue)
        finalMemory) := by
  have findFunction :
      model.findFunction execution.target.target.functionValue =
        some
          (.external
            (ToClight.externalFunction clightContext
              (ClosureApplicationHeaderClight.fixedSpec clightContext arity).name
              (ToClight.externalSignature
                (ClosureApplicationHeaderClight.fixedSpec clightContext arity).arguments
                (ClosureApplicationHeaderClight.fixedSpec clightContext arity).result
                Clight.defaultCallingConvention))
            (List.replicate (arity.value + 1)
              (RuntimeHeaderClight.objectPointerType clightContext))
            (RuntimeHeaderClight.objectPointerType clightContext)
            Clight.defaultCallingConvention) := by
    rw [execution.target.target.findFunction, execution.target.calledFunction_eq]
    rfl
  have evaluateFunction :
      ClightSemantics.EvalExpr model targetLocals targetTemps initialMemory
        (.variable header.identifier
          (ClosureApplicationHeaderClight.fixedFunctionType clightContext arity))
        execution.target.target.functionValue :=
    execution.target.target.evaluateFunction
  have evaluateLeft :
      ClightSemantics.EvalLValue model targetLocals
        (targetTemps.set fresh.identifier execution.resultValue)
        execution.callMemory
        (ToClight.localExpr destination.generatedLocal.binding)
        execution.block model.zeroOffset model.fullBitfield := by
    simpa [ToClight.localExpr, destination.generatedLocal.kind] using
      ClightSemantics.EvalLValue.local execution.localLookup
  have assign :
      model.assign
        (ToClight.localExpr destination.generatedLocal.binding).typeOf
        execution.callMemory execution.block model.zeroOffset
        model.fullBitfield execution.convertedValue finalMemory := by
    simpa [ToClight.localExpr, destination.generatedLocal.kind,
      Clight.Expr.typeOf] using execution.assignResult
  have castResult :
      model.cast execution.resultValue
        (RuntimeHeaderClight.objectPointerType clightContext)
        (ToClight.localExpr destination.generatedLocal.binding).typeOf
        execution.callMemory =
          some execution.convertedValue := by
    simpa [ToClight.localExpr, destination.generatedLocal.kind,
      Clight.Expr.typeOf] using execution.castResult
  unfold closureApplicationClightStatement
  clight_steps [execution.target.target.classify, evaluateFunction,
    execution.argumentEvaluation, findFunction, execution.externalCall,
    evaluateLeft, castResult, assign]

end CertiLean.EmitC.Simulation
