/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Semantics.StepTactic
public import CertiLean.Runtime.Header.Inline.ObjTagNatDefinitions

/-!
# The step sequence of `lean_obj_tag_nat`

`lean_obj_tag_nat(o)` of Lean 4.37's `lean.h` returns `lean_box(lean_obj_tag(o))`.
`clight1_objectTagNat_steps` gives the steps of any Clight function whose body is the Clight1 body
of `ObjectTagNatClight.objectTagNat`, in any Clight model and function-entry relation, from the
call to the return of the boxed tag. Its premises are the function entry, the evaluation of the
argument and of both callees, the runs of `lean_obj_tag` and of `lean_box` as subcalls, the
conversion of the `unsigned` tag to the `size_t` argument of `lean_box`, the return cast and the
release of the locals. For every continuation, the run has eight silent steps around the traces of
the two subcalls. `ObjectTagNatClight.immediate_steps` uses it for an immediate argument.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.EmitC

/--
The steps of a Clight function whose body is `t1 = lean_obj_tag(o); t2 = lean_box(t1);
return t2;` (the Clight1 body of `lean_obj_tag_nat`) in any Clight model: from the entry, the
call of `lean_obj_tag` runs as `objectTagCall`, the call of `lean_box` on the widened tag as
`boxCall`, and the boxed result is returned. The traces do not depend on the caller.
-/
theorem clight1_objectTagNat_steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {parameter tagTemporary boxTemporary objectTag box object : Clight.Ident}
    {objectValue tagValue boxArgument boxedValue resultValue : model.Value}
    {objectTagFunctionValue boxFunctionValue : model.Value}
    {objectTagFundef boxFundef : Clight.Fundef}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory bodyMemory tagMemory boxMemory finalMemory : model.Memory}
    {tagTraces boxTraces : List model.Trace}
    (body :
      function.body =
        .sequence
          (.sequence
            (.call (some tagTemporary)
              (.variable objectTag (ObjectTagNatClight.objectTagType object))
              [.variable parameter (UIntHeaderClight.objectPointer object)])
            (.call (some boxTemporary)
              (.variable box (ObjectTagNatClight.boxType object))
              [.tempVariable tagTemporary ScalarClight.uint32Type]))
          (.return
            (some (.tempVariable boxTemporary (UIntHeaderClight.objectPointer object)))))
    (entry : functionEntry function [objectValue] initialMemory locals temps bodyMemory)
    (argument :
      ∀ currentTemps : ClightSemantics.TempEnvironment model,
        ClightSemantics.EvalExprList model locals currentTemps bodyMemory
          [.variable parameter (UIntHeaderClight.objectPointer object)]
          [UIntHeaderClight.objectPointer object] [objectValue])
    (classifyObjectTag :
      model.classifyFunction (ObjectTagNatClight.objectTagType object) =
        some ([UIntHeaderClight.objectPointer object], ScalarClight.uint32Type,
          Clight.defaultCallingConvention))
    (evalObjectTag :
      ∀ currentTemps : ClightSemantics.TempEnvironment model,
        ClightSemantics.EvalExpr model locals currentTemps bodyMemory
          (.variable objectTag (ObjectTagNatClight.objectTagType object)) objectTagFunctionValue)
    (findObjectTag : model.findFunction objectTagFunctionValue = some objectTagFundef)
    (objectTagFundefType :
      ClightSemantics.fundefType objectTagFundef = ObjectTagNatClight.objectTagType object)
    (objectTagCall :
      ∀ continuation : ClightSemantics.Continuation model,
        ClightSemantics.Steps model functionEntry
          (.calling objectTagFundef [objectValue]
            (.call (some tagTemporary) function locals temps continuation) bodyMemory)
          tagTraces
          (.executing function .skip continuation locals (temps.set tagTemporary tagValue)
            tagMemory))
    (classifyBox :
      model.classifyFunction (ObjectTagNatClight.boxType object) =
        some ([ScalarClight.uint64Type], UIntHeaderClight.objectPointer object,
          Clight.defaultCallingConvention))
    (evalBox :
      ∀ currentTemps : ClightSemantics.TempEnvironment model,
        ClightSemantics.EvalExpr model locals currentTemps tagMemory
          (.variable box (ObjectTagNatClight.boxType object)) boxFunctionValue)
    (findBox : model.findFunction boxFunctionValue = some boxFundef)
    (boxFundefType : ClightSemantics.fundefType boxFundef = ObjectTagNatClight.boxType object)
    (widen :
      model.cast tagValue ScalarClight.uint32Type ScalarClight.uint64Type tagMemory =
        some boxArgument)
    (boxCall :
      ∀ continuation : ClightSemantics.Continuation model,
        ClightSemantics.Steps model functionEntry
          (.calling boxFundef [boxArgument]
            (.call (some boxTemporary) function locals (temps.set tagTemporary tagValue)
              continuation)
            tagMemory)
          boxTraces
          (.executing function .skip continuation locals
            ((temps.set tagTemporary tagValue).set boxTemporary boxedValue) boxMemory))
    (returnCast :
      model.cast boxedValue (UIntHeaderClight.objectPointer object) function.returnType
          boxMemory =
        some resultValue)
    (freeLocals : model.freeLocals (model.blocksOfLocals locals) boxMemory finalMemory) :
    ∀ continuation : ClightSemantics.Continuation model,
      ClightSemantics.Steps model functionEntry
        (.calling (.internal function) [objectValue] continuation initialMemory)
        (model.emptyTrace :: model.emptyTrace :: model.emptyTrace :: model.emptyTrace ::
          (tagTraces ++ model.emptyTrace :: model.emptyTrace ::
            (boxTraces ++ [model.emptyTrace, model.emptyTrace])))
        (.returning resultValue continuation.callContinuation finalMemory) := by
  have boxArguments :
      ∀ currentTemps : ClightSemantics.TempEnvironment model,
        ClightSemantics.EvalExprList model locals (currentTemps.set tagTemporary tagValue)
          tagMemory [.tempVariable tagTemporary ScalarClight.uint32Type]
          [ScalarClight.uint64Type] [boxArgument] :=
    fun _ => .cons CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self widen .nil
  have resultEval :
      ClightSemantics.EvalExpr model locals
        ((temps.set tagTemporary tagValue).set boxTemporary boxedValue) boxMemory
        (.tempVariable boxTemporary (UIntHeaderClight.objectPointer object)) boxedValue :=
    CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self
  intro continuation
  clight_steps [entry, body, argument, classifyObjectTag, evalObjectTag, findObjectTag,
      objectTagFundefType, objectTagCall, classifyBox, evalBox, findBox, boxFundefType,
      boxArguments, boxCall, resultEval, returnCast, freeLocals]

end CertiLean.CompCert.V318.Concrete.Runtime.IsScalarRuntimeLayer
