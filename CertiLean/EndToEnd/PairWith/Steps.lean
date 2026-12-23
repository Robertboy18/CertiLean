/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.PairWith.ApplyTo

/-!
# The closed run of `pairWith`

`pairWith x y := applyTo (pair x) y` of `EndToEnd.PairWith` is emitted as
`f = lean_alloc_closure(pair, 2, 1); lean_closure_set(f, 0, x); r = applyTo(f, y); return r;`. Its
lowered Clight function `pairWithLowered.function` is `pairWithFunction`
(`pairWithLowered_function`, by the kernel): two object-pointer parameters, two object-pointer
locals for the closure and the result, two temporaries for the results of the allocator and of the
call, and the body
`L: { { skip; t2 = lean_alloc_closure((void*)pair, 2, 1); } f = t2; }
{ { skip; lean_closure_set(f, 0, x); }
{ { skip; t1 = applyTo(f, y); } r = t1; } { skip; return r; } }`.

* `steps_closed`: in the concrete model over `applyDispatcher`, on `lean_box(payload)` for
  `payload` below the small-natural bound and an argument that is a pointer or a 64-bit word, from
  every memory and under every continuation, the function returns a pointer to a block that is not
  valid in the calling memory, with only empty traces, whose fields 0 and 1 in the final memory
  are `lean_box(payload)` and the argument. The run is the entry, the closure allocation
  (`closure_applyTo` names its memory), the store of the closure pointer into `f`, the setter, the
  internal call of `applyTo` (its symbol from `applyToFunction_mem`) with `closure_applyTo` spliced
  under the call continuation (`Steps.callReturn`), the store of the result into `r`, and the
  return. The block is the `Prod.mk` object of `pair`'s run (`pair_steps`), and its fields are
  carried from `pair_steps` through the result store and the free of the locals of `applyTo` and of
  `pairWith`, none of which touches it.

Not covered here: the source relation `pairWith x y = (x, y)` (an LCNF execution related to this
run), and the form over `EndToEnd.dispatcher`.

Kept while `lake exe certify` selects no fragment for `pairWith` (the partial
application `pap pair x.7`) or `applyTo` (a closure call): this module is the
sole evidence for `pap` and a closure application.
-/

namespace CertiLean.EndToEnd.PairWith

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

/-! ## The lowered function -/

/-- The identifier of the first parameter of `pairWith`'s C function, `x`. -/
def pairWithFirstParameter : Clight.Ident :=
  match pairWithLowered.function.parameters with
  | (first, _) :: _ => first
  | [] => .one

/-- The identifier of the second parameter of `pairWith`'s C function, `y`. -/
def pairWithSecondParameter : Clight.Ident :=
  match pairWithLowered.function.parameters with
  | _ :: (second, _) :: _ => second
  | _ => .one

/-- The identifier of the local of `pairWith`'s C function that holds the closure. -/
def pairWithClosureLocal : Clight.Ident :=
  match pairWithLowered.function.variables with
  | (closure, _) :: _ => closure
  | [] => .one

/-- The identifier of the local of `pairWith`'s C function that holds the result. -/
def pairWithResultLocal : Clight.Ident :=
  match pairWithLowered.function.variables with
  | _ :: (result, _) :: _ => result
  | _ => .one

/-- The identifier of the temporary of `pairWith`'s C function that receives the result of
`lean_alloc_closure`, the second temporary. -/
def pairWithAllocationTemporary : Clight.Ident :=
  match pairWithLowered.function.temporaries with
  | _ :: (temporary, _) :: _ => temporary
  | _ => .one

/-- The identifier of the temporary of `pairWith`'s C function that receives the result of the
call of `applyTo`, the first temporary. -/
def pairWithCallTemporary : Clight.Ident :=
  match pairWithLowered.function.temporaries with
  | (temporary, _) :: _ => temporary
  | [] => .one

/-- The label of the body of `pairWith`'s C function. -/
def pairWithLabel : Clight.Ident :=
  match pairWithLowered.function.body with
  | .label label _ => label
  | _ => .one

/-- The CompCert identifier of `lean_alloc_closure` in the LP64 context. -/
def allocClosureIdentifier : Clight.Ident :=
  (clightContext.identifier PartialApplicationHeaderClight.allocationName).getD .one

/-- The CompCert identifier of `lean_closure_set` in the LP64 context. -/
def closureSetIdentifier : Clight.Ident :=
  (clightContext.identifier PartialApplicationHeaderClight.setterName).getD .one

/--
`pairWith`'s C function: `lean_object * pairWith(lean_object * x, lean_object * y)` with the
locals `f` and `r` and the temporaries `t1` and `t2`, whose body is
`L: { { skip; t2 = lean_alloc_closure((void*)pair, 2, 1); } f = t2; }
{ { skip; lean_closure_set(f, 0, x); }
{ { skip; t1 = applyTo(f, y); } r = t1; } { skip; return r; } }`.
-/
def pairWithFunction : Clight.Function where
  returnType := RuntimeHeaderClight.objectPointerType clightContext
  callingConvention := Clight.defaultCallingConvention
  parameters :=
    [(pairWithFirstParameter, RuntimeHeaderClight.objectPointerType clightContext),
      (pairWithSecondParameter, RuntimeHeaderClight.objectPointerType clightContext)]
  variables :=
    [(pairWithClosureLocal, RuntimeHeaderClight.objectPointerType clightContext),
      (pairWithResultLocal, RuntimeHeaderClight.objectPointerType clightContext)]
  temporaries :=
    [(pairWithCallTemporary, RuntimeHeaderClight.objectPointerType clightContext),
      (pairWithAllocationTemporary, RuntimeHeaderClight.objectPointerType clightContext)]
  body :=
    .label pairWithLabel
      (.sequence
        (.sequence
          (.sequence .skip
            (.call (some pairWithAllocationTemporary)
              (.variable allocClosureIdentifier
                (PartialApplicationHeaderClight.allocationFunctionType clightContext))
              [.cast pairSource.clightFunction RuntimeHeaderClight.voidPointerType,
                emittedNatLiteralClightExpr clightContext 2,
                emittedNatLiteralClightExpr clightContext 1]))
          (.assign
            (.variable pairWithClosureLocal (RuntimeHeaderClight.objectPointerType clightContext))
            (.tempVariable pairWithAllocationTemporary
              (RuntimeHeaderClight.objectPointerType clightContext))))
        (.sequence
          (.sequence .skip
            (.call none
              (.variable closureSetIdentifier
                (PartialApplicationHeaderClight.setterFunctionType clightContext))
              [.variable pairWithClosureLocal (RuntimeHeaderClight.objectPointerType clightContext),
                emittedNatLiteralClightExpr clightContext 0,
                .variable pairWithFirstParameter
                  (RuntimeHeaderClight.objectPointerType clightContext)]))
          (.sequence
            (.sequence
              (.sequence .skip
                (.call (some pairWithCallTemporary)
                  (.variable applyToIdentifier
                    (.function
                      [RuntimeHeaderClight.objectPointerType clightContext,
                        RuntimeHeaderClight.objectPointerType clightContext]
                      (RuntimeHeaderClight.objectPointerType clightContext)
                      Clight.defaultCallingConvention))
                  [.variable pairWithClosureLocal
                      (RuntimeHeaderClight.objectPointerType clightContext),
                    .variable pairWithSecondParameter
                      (RuntimeHeaderClight.objectPointerType clightContext)]))
              (.assign
                (.variable pairWithResultLocal
                  (RuntimeHeaderClight.objectPointerType clightContext))
                (.tempVariable pairWithCallTemporary
                  (RuntimeHeaderClight.objectPointerType clightContext))))
            (.sequence .skip
              (.return
                (some
                  (.variable pairWithResultLocal
                    (RuntimeHeaderClight.objectPointerType clightContext))))))))



/-- The lowering of `pairWith` is `pairWithFunction`. -/
theorem pairWithLowered_function : pairWithLowered.function = pairWithFunction := by
  kernel_rfl

/-- The parameters and the locals of `pairWithFunction` have distinct identifiers. -/
theorem pairWithFunction_namesNodup :
    ((pairWithFunction.parameters ++ pairWithFunction.variables).map Prod.fst).Nodup := by
  decide +kernel

/-- `lean_alloc_closure` is neither a parameter nor a local of `pairWithFunction`. -/
theorem allocClosureIdentifier_not_mem :
    allocClosureIdentifier ∉
      (pairWithFunction.parameters ++ pairWithFunction.variables).map Prod.fst := by
  decide +kernel

/-- `lean_closure_set` is neither a parameter nor a local of `pairWithFunction`. -/
theorem closureSetIdentifier_not_mem :
    closureSetIdentifier ∉
      (pairWithFunction.parameters ++ pairWithFunction.variables).map Prod.fst := by
  decide +kernel

/-- `pair` is neither a parameter nor a local of `pairWithFunction`. -/
theorem pairIdentifier_not_mem :
    pairIdentifier ∉
      (pairWithFunction.parameters ++ pairWithFunction.variables).map Prod.fst := by
  decide +kernel

/-- `applyTo` is neither a parameter nor a local of `pairWithFunction`. -/
theorem applyToIdentifier_not_mem :
    applyToIdentifier ∉
      (pairWithFunction.parameters ++ pairWithFunction.variables).map Prod.fst := by
  decide +kernel

/-- The LP64 context names `lean_alloc_closure` by `allocClosureIdentifier`. -/
theorem allocClosureIdentifier_eq :
    clightContext.identifier PartialApplicationHeaderClight.allocationName =
      some allocClosureIdentifier := by
  kernel_rfl

/-- The LP64 context names `lean_closure_set` by `closureSetIdentifier`. -/
theorem closureSetIdentifier_eq :
    clightContext.identifier PartialApplicationHeaderClight.setterName =
      some closureSetIdentifier := by
  kernel_rfl

/-- The parameter `x` of `pairWithFunction` is not the closure local `f`. -/
theorem pairWithFirstParameter_ne : pairWithFirstParameter ≠ pairWithClosureLocal := by
  decide +kernel

/-- The parameter `y` of `pairWithFunction` is not the closure local `f`. -/
theorem pairWithSecondParameter_ne : pairWithSecondParameter ≠ pairWithClosureLocal := by
  decide +kernel

/-- The type of `pair`'s lowered function is the Clight type of `pair` as the source function of
the partial application in `pairWith`. -/
theorem pairWithFunctionType_eq :
    ClightSemantics.fundefType (.internal pairLowered.function) =
      pairSource.clightFunctionType := by
  kernel_rfl

/-- The type of `applyTo`'s lowered function is the function type of two object pointers to an
object pointer, through which `pairWith` calls it. -/
theorem applyToFunctionType_eq :
    ClightSemantics.fundefType (.internal applyToLowered.function) =
      .function
        [RuntimeHeaderClight.objectPointerType clightContext,
          RuntimeHeaderClight.objectPointerType clightContext]
        (RuntimeHeaderClight.objectPointerType clightContext) Clight.defaultCallingConvention := by
  kernel_rfl

/-! ## The run -/

/--
The run of `pairWith`'s C function in the concrete model over `applyDispatcher`, on
`lean_box(payload)` for `payload` below the small-natural bound and an argument `argument` that is a
pointer or a 64-bit word, from every memory `memory`: there are a block `block` that is not valid in
`memory` and a memory `finalMemory` such that from the calling state of `pairWithLowered.function`
on `[lean_box(payload), argument]` in `memory`, under any continuation, the function returns
`.pointer block 0` in `finalMemory` with only empty traces, and fields 0 and 1 of the object at
`block` in `finalMemory` (the object-pointer dereferences at `constructorObjectFieldOffset 0` and
`1`) are `lean_box(payload)` and `argument`. The block is the `Prod.mk` object that `pair`'s run
allocates inside `applyTo`'s call of `lean_apply_1` on the closure `pap pair x`
(`closure_applyTo`).
-/
theorem steps_closed (memory : Memory.State) {payload : Nat}
    (fits : payload < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)
    {argument : Value}
    (argumentShape :
      (∃ block offset, argument = .pointer block offset) ∨ ∃ bits, argument = .long bits) :
    ∃ (block : Block) (finalMemory : Memory.State),
      ¬ memory.validBlock block ∧
      Memory.dereference (RuntimeHeaderClight.objectPointerType clightContext) finalMemory block
        (Layout.constructorObjectFieldOffset 0) .full (.long (taggedWord payload)) ∧
      Memory.dereference (RuntimeHeaderClight.objectPointerType clightContext) finalMemory block
        (Layout.constructorObjectFieldOffset 1) .full argument ∧
      ∀ continuation : ClightSemantics.Continuation (clightModel checked applyDispatcher),
        ∃ traces : List (clightModel checked applyDispatcher).Trace,
          ClightSemantics.Steps (clightModel checked applyDispatcher)
              (ClightSemantics.FunctionEntry1 (clightModel checked applyDispatcher)
                (allocator checked applyDispatcher))
              (.calling (.internal pairWithLowered.function) [.long (taggedWord payload), argument]
                continuation memory)
              traces
              (.returning (.pointer block Offset.zero) continuation.callContinuation
                finalMemory) ∧
            ∀ trace ∈ traces, trace = applyDispatcher.emptyTrace := by
  have firstCasted :
      ClightSemantics.CastedValue (clightModel checked applyDispatcher)
        (RuntimeHeaderClight.objectPointerType clightContext) (.long (taggedWord payload)) := by
    intro _
    exact Closure.cast_objectPointer_self (Or.inr ⟨_, rfl⟩)
  have argumentCasted :
      ClightSemantics.CastedValue (clightModel checked applyDispatcher)
        (RuntimeHeaderClight.objectPointerType clightContext) argument := by
    intro _
    exact Closure.cast_objectPointer_self argumentShape
  have pointerCasted :
      ∀ (block : Block),
        ClightSemantics.CastedValue (clightModel checked applyDispatcher)
          (RuntimeHeaderClight.objectPointerType clightContext) (.pointer block Offset.zero) := by
    intro block _
    exact Closure.cast_objectPointer_self (Or.inl ⟨_, _, rfl⟩)
  have nodup : (checked.input.definitions.map Prod.fst).Nodup := by
    rw [checked_input]
    exact programCertificate.definitionNamesNodup
  have allocIdentifier : closureHeader.allocationIdentifier = allocClosureIdentifier :=
    Option.some.inj (closureHeader.allocationIdentifier_eq.symm.trans allocClosureIdentifier_eq)
  have setIdentifier : closureHeader.setterIdentifier = closureSetIdentifier :=
    Option.some.inj (closureHeader.setterIdentifier_eq.symm.trans closureSetIdentifier_eq)
  rw [pairWithLowered_function]
  obtain ⟨locals, temps, entryMemory, entry⟩ :=
    functionEntry_nonempty checked applyDispatcher pairWithFunction
      [.long (taggedWord payload), argument] memory pairWithFunction_namesNodup
      (by
        intro parameter member
        simp only [pairWithFunction, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> exact .pointer _ _)
      rfl
  have entryPreservation : memory.PreservesExistingBlocks entryMemory :=
    Memory.functionEntry_preservesExistingBlocks checked applyDispatcher entry
  have blocksInjective : locals.BlocksInjective :=
    functionEntryLocalBlocksInjective checked applyDispatcher entry
  obtain ⟨firstBlock, firstLookup, firstDereference⟩ :=
    entry.parameterDereference (assignmentSeparation checked applyDispatcher) blocksInjective
      (.head _ _)
      ((byValueAssignment checked applyDispatcher).byValueReadback (.pointer _ _) firstCasted)
  obtain ⟨secondBlock, secondLookup, secondDereference⟩ :=
    entry.parameterDereference (assignmentSeparation checked applyDispatcher) blocksInjective
      (.tail _ _ _ (.head _ _))
      ((byValueAssignment checked applyDispatcher).byValueReadback (.pointer _ _) argumentCasted)
  obtain ⟨closureBlock, closureLookup⟩ :=
    entry.variableLookup (identifier := pairWithClosureLocal)
      (type := RuntimeHeaderClight.objectPointerType clightContext) (by simp [pairWithFunction])
  obtain ⟨resultBlock, resultLookup⟩ :=
    entry.variableLookup (identifier := pairWithResultLocal)
      (type := RuntimeHeaderClight.objectPointerType clightContext) (by simp [pairWithFunction])
  have allocation :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel checked applyDispatcher)
        pairWithFunction locals :=
    ⟨_, _, _, _, _, entry⟩
  have entryInvariant :=
    Memory.functionEntry_localAllocationInvariant checked applyDispatcher entry
  have localFresh :
      ∀ {identifier localBlock type}, locals identifier = some (localBlock, type) →
        ¬ memory.validBlock localBlock := by
    intro identifier localBlock type lookup
    exact Memory.functionEntry_blocksOfLocalsFresh checked applyDispatcher entry
      (localBlock, 0, _)
      (List.mem_map.mpr ⟨(identifier, (localBlock, type)),
        (locals.elementsLookup identifier (localBlock, type)).mpr lookup, rfl⟩)
  have localNe :
      ∀ {identifier localBlock type}, locals identifier = some (localBlock, type) →
        localBlock ≠ entryMemory.nextBlock := fun lookup =>
    entryMemory.validBlock_ne_nextBlock _ (entryInvariant.blockValid lookup)
  -- The closure.
  obtain ⟨allocatedMemory, closureMemory, allocated, set, applyRun⟩ :=
    closure_applyTo entryMemory fits argumentShape
  have allocationPreservation := closureAllocationMemory_preservesExistingBlocks allocated
  -- The call of `lean_alloc_closure`.
  have allocTarget :=
    Concrete.Closure.allocationTarget_of_function_entry (temps := temps) (memory := entryMemory)
      programCertificate checked checked_input applyDispatcher closureHeader allocation
      (by rw [allocIdentifier]; exact allocClosureIdentifier_not_mem)
  have allocEvaluateFunction :
      ClightSemantics.EvalExpr (clightModel checked applyDispatcher) locals temps entryMemory
        (.variable allocClosureIdentifier
          (PartialApplicationHeaderClight.allocationFunctionType clightContext))
        allocTarget.target.functionValue := by
    rw [← allocIdentifier]
    exact allocTarget.target.evaluateFunction
  have allocFindFunction :
      (clightModel checked applyDispatcher).findFunction allocTarget.target.functionValue =
        some (.external (ClosureRuntimeLayer.allocationExternal clightContext)
          PartialApplication.allocationClightParameters
          (RuntimeHeaderClight.objectPointerType clightContext)
          Clight.defaultCallingConvention) := by
    rw [allocTarget.target.findFunction, allocTarget.calledFunction_eq]
    rfl
  let occurrence :
      PartialApplicationFunctionResolution.Occurrence (clightModel checked applyDispatcher)
        entryMemory pairWithContext clightContext ``pair pairInfo pairSource :=
    { function := .internal pairLowered.function
      resolution :=
        (Laws.globalEnvironment checked applyDispatcher
          entryMemory).resolveFunctionMemberWithoutLocals nodup pairFunction_mem
      functionType := pairWithFunctionType_eq }
  have codeEvaluation :
      ClightSemantics.EvalExpr (clightModel checked applyDispatcher) locals temps entryMemory
        (.cast pairSource.clightFunction RuntimeHeaderClight.voidPointerType)
        (pairCode applyDispatcher ``pair) := by
    rw [pairCode_pair occurrence.resolution.symbol]
    exact Concrete.Closure.evalFunctionPointer occurrence
      (allocation.elim (·.localAbsent pairIdentifier_not_mem))
  have arityCast := emittedConstructorNaturalCast checked applyDispatcher 2 entryMemory
  rw [emittedConstructorNaturalValue_of_lt (by decide)] at arityCast
  have countCast := emittedConstructorNaturalCast checked applyDispatcher 1 entryMemory
  rw [emittedConstructorNaturalValue_of_lt (by decide)] at countCast
  have allocArguments :
      ClightSemantics.EvalExprList (clightModel checked applyDispatcher) locals temps entryMemory
        [.cast pairSource.clightFunction RuntimeHeaderClight.voidPointerType,
          emittedNatLiteralClightExpr clightContext 2,
          emittedNatLiteralClightExpr clightContext 1]
        PartialApplication.allocationClightParameters
        [pairCode applyDispatcher ``pair, constructorNaturalValue 2, constructorNaturalValue 1] :=
    .cons codeEvaluation
      (by
        rw [pairCode_pair occurrence.resolution.symbol]
        simp [clightModel, RuntimeHeaderClight.voidPointerType, Scalar.cast, classifyCast,
          Clight.Expr.typeOf]) <|
    .cons
      (evalEmittedNatLiteral (clightModel checked applyDispatcher) clightContext locals temps
        entryMemory 2) arityCast <|
    .cons
      (evalEmittedNatLiteral (clightModel checked applyDispatcher) clightContext locals temps
        entryMemory 1) countCast .nil
  have allocExternal :
      (clightModel checked applyDispatcher).externalCall
        (ClosureRuntimeLayer.allocationExternal clightContext)
        [pairCode applyDispatcher ``pair, constructorNaturalValue 2, constructorNaturalValue 1]
        entryMemory applyDispatcher.emptyTrace (.pointer entryMemory.nextBlock Offset.zero)
        allocatedMemory :=
    closureRuntimeIncludes_applyDispatcher.allocation (by decide) (by decide) (by decide)
      allocated
  -- The store of the closure pointer into `_x.9`.
  have allocatedInvariant := entryInvariant.ofPreservesExistingBlocks allocationPreservation
  obtain ⟨boundMemory, assignment⟩ :=
    (Memory.LocalAllocationInvariant.toStoresAvailable (program := checked)
      (runtime := applyDispatcher) allocatedInvariant).scalar
      (value := .pointer entryMemory.nextBlock Offset.zero) (.pointer _ _) closureLookup
  have boundInvariant :=
    Memory.LocalAllocationInvariant.assign (runtime := applyDispatcher) allocatedInvariant
      assignment
  have closureAgreement : allocatedMemory.AgreesAt boundMemory entryMemory.nextBlock :=
    Memory.assignLocation_agreesAt_of_ne (localNe closureLookup).symm assignment
  have boundAgrees :
      ∀ {identifier localBlock type}, locals identifier = some (localBlock, type) →
        identifier ≠ pairWithClosureLocal → entryMemory.AgreesAt boundMemory localBlock := by
    intro identifier localBlock type lookup different
    exact (allocationPreservation.agrees localBlock (entryInvariant.blockValid lookup)).trans
      (Memory.assignLocation_agreesAt_of_ne
        (fun same => different (blocksInjective lookup closureLookup same)) assignment)
  -- The call of `lean_closure_set`.
  obtain ⟨setMemory, setterSet, setterCalls⟩ :=
    closureRuntimeIncludes_applyDispatcher.setterCalls_of_assign (numFixed := 1)
      (targets := [.long (taggedWord payload)]) (by decide) (by simp) allocated
      (entryInvariant.blockValid closureLookup) assignment
  have setExternal :
      (clightModel checked applyDispatcher).externalCall
        (ClosureRuntimeLayer.setterExternal clightContext)
        [.pointer entryMemory.nextBlock Offset.zero, constructorNaturalValue 0,
          .long (taggedWord payload)]
        boundMemory applyDispatcher.emptyTrace .undefined setMemory := by
    cases setterCalls with
    | cons call rest =>
        cases rest
        exact call
  have setTarget :=
    Concrete.Closure.setterTarget_of_function_entry
      (temps := temps.set pairWithAllocationTemporary (.pointer entryMemory.nextBlock Offset.zero))
      (memory := boundMemory)
      programCertificate checked checked_input applyDispatcher closureHeader allocation
      (by rw [setIdentifier]; exact closureSetIdentifier_not_mem)
  have setEvaluateFunction :
      ClightSemantics.EvalExpr (clightModel checked applyDispatcher) locals
        (temps.set pairWithAllocationTemporary (.pointer entryMemory.nextBlock Offset.zero))
        boundMemory
        (.variable closureSetIdentifier
          (PartialApplicationHeaderClight.setterFunctionType clightContext))
        setTarget.target.functionValue := by
    rw [← setIdentifier]
    exact setTarget.target.evaluateFunction
  have setFindFunction :
      (clightModel checked applyDispatcher).findFunction setTarget.target.functionValue =
        some (.external (ClosureRuntimeLayer.setterExternal clightContext)
          (RuntimeHeaderClight.objectSetParameters clightContext) .void
          Clight.defaultCallingConvention) := by
    rw [setTarget.target.findFunction, setTarget.calledFunction_eq]
    rfl
  have indexCast := emittedConstructorNaturalCast checked applyDispatcher 0 boundMemory
  rw [emittedConstructorNaturalValue_of_lt (by decide)] at indexCast
  have firstBound :
      (clightModel checked applyDispatcher).dereference
        (RuntimeHeaderClight.objectPointerType clightContext) boundMemory firstBlock
        (clightModel checked applyDispatcher).zeroOffset
        (clightModel checked applyDispatcher).fullBitfield (.long (taggedWord payload)) :=
    ((boundAgrees firstLookup pairWithFirstParameter_ne).dereferenceLocation _ _ _).symm.trans
      firstDereference
  have setArguments :
      ClightSemantics.EvalExprList (clightModel checked applyDispatcher) locals
        (temps.set pairWithAllocationTemporary (.pointer entryMemory.nextBlock Offset.zero))
        boundMemory
        [.variable pairWithClosureLocal (RuntimeHeaderClight.objectPointerType clightContext),
          emittedNatLiteralClightExpr clightContext 0,
          .variable pairWithFirstParameter (RuntimeHeaderClight.objectPointerType clightContext)]
        (RuntimeHeaderClight.objectSetParameters clightContext)
        [.pointer entryMemory.nextBlock Offset.zero, constructorNaturalValue 0,
          .long (taggedWord payload)] :=
    .cons (Closure.evalLocal_of_assign closureLookup assignment)
      (pointerCasted _ boundMemory) <|
    .cons
      (evalEmittedNatLiteral (clightModel checked applyDispatcher) clightContext locals _
        boundMemory 0) indexCast <|
    .cons (.lvalue (.local firstLookup) firstBound) (firstCasted boundMemory) .nil
  have setInvariant :=
    boundInvariant.ofAgreesAt (closureSetMemory_nextBlock setterSet)
      (fun lookup => Closure.closureSetMemory_agreesAt_of_ne (localNe lookup) setterSet)
  -- The call of `applyTo`.
  have setValid : setMemory.validBlock entryMemory.nextBlock := by
    have valid := closureAllocationMemory_validBlock allocated
    simp only [Memory.State.validBlock] at valid ⊢
    rw [closureSetMemory_nextBlock setterSet, Memory.nextBlock_assignLocation assignment]
    exact valid
  obtain ⟨callMemory, freedMemory, returnMemory, applyMemory, pairBlock, pairFresh, firstField,
      secondField, callPreservation, release, returnPreservation, applyAgreement,
      applyFrontier, applyRun⟩ :=
    applyRun setMemory (closureSetMemory_agreesAt closureAgreement set setterSet) setValid
  obtain ⟨applyTraces, applyStop, applySilent⟩ := applyRun .stop
  let applyTarget :=
    GeneratedMainSimulation.ResolvedGlobalCallTarget.ofProgramResolution
      (temps := temps.set pairWithAllocationTemporary (.pointer entryMemory.nextBlock Offset.zero))
      ((Laws.globalEnvironment checked applyDispatcher setMemory).resolveFunctionMemberWithoutLocals
        nodup applyToFunction_mem)
      (allocation.elim (·.localAbsent applyToIdentifier_not_mem)) applyToFunctionType_eq
      ((Laws.functionClassification checked applyDispatcher).classifyFunctionType _ _ _)
  have secondSet :
      (clightModel checked applyDispatcher).dereference
        (RuntimeHeaderClight.objectPointerType clightContext) setMemory secondBlock
        (clightModel checked applyDispatcher).zeroOffset
        (clightModel checked applyDispatcher).fullBitfield argument :=
    (((boundAgrees secondLookup pairWithSecondParameter_ne).trans
        (Closure.closureSetMemory_agreesAt_of_ne (localNe secondLookup)
          setterSet)).dereferenceLocation _ _ _).symm.trans secondDereference
  have applyArguments :
      ClightSemantics.EvalExprList (clightModel checked applyDispatcher) locals
        (temps.set pairWithAllocationTemporary (.pointer entryMemory.nextBlock Offset.zero))
        setMemory
        [.variable pairWithClosureLocal (RuntimeHeaderClight.objectPointerType clightContext),
          .variable pairWithSecondParameter (RuntimeHeaderClight.objectPointerType clightContext)]
        [RuntimeHeaderClight.objectPointerType clightContext,
          RuntimeHeaderClight.objectPointerType clightContext]
        [.pointer entryMemory.nextBlock Offset.zero, argument] :=
    .cons
      (Closure.evalLocal_of_assign_of_closureSetMemory closureLookup assignment
        (localNe closureLookup) setterSet)
      (pointerCasted _ setMemory) <|
    .cons (.lvalue (.local secondLookup) secondSet) (argumentCasted setMemory) .nil
  have applyCall :
      ∀ (continuation : ClightSemantics.Continuation (clightModel checked applyDispatcher))
        (callTemps : ClightSemantics.TempEnvironment (clightModel checked applyDispatcher)),
        ClightSemantics.Steps (clightModel checked applyDispatcher)
          (ClightSemantics.FunctionEntry1 (clightModel checked applyDispatcher)
            (allocator checked applyDispatcher))
          (.calling (.internal applyToLowered.function)
            [.pointer entryMemory.nextBlock Offset.zero, argument]
            (.call (some pairWithCallTemporary) pairWithFunction locals callTemps continuation)
            setMemory)
          (applyTraces ++ [(clightModel checked applyDispatcher).emptyTrace])
          (.executing pairWithFunction .skip continuation locals
            (callTemps.set pairWithCallTemporary (.pointer pairBlock Offset.zero)) applyMemory) :=
    fun continuation callTemps =>
      ClightSemantics.Steps.callReturn applyStop (some pairWithCallTemporary) pairWithFunction
        locals callTemps continuation
  -- The frame of `pairWith` across the call.
  have applyInvariant :
      Memory.LocalAllocationInvariant checked.composites locals applyMemory :=
    setInvariant.ofAgreesAt_of_le
      (by
        rw [applyFrontier]
        refine Nat.le_trans callPreservation.frontierMonotone ?_
        rw [← release.nextBlock_eq]
        exact returnPreservation.frontierMonotone)
      (fun lookup => by
        have callValid := callPreservation.validBlock (setInvariant.blockValid lookup)
        refine (((callPreservation.agrees _ (setInvariant.blockValid lookup)).trans
          (release.agreesAt_of_ne (localNe lookup))).trans
          (returnPreservation.agrees _ ?_)).trans
          (applyAgreement _ (setInvariant.blockValid lookup))
        simp only [Memory.State.validBlock] at callValid ⊢
        rw [release.nextBlock_eq]
        exact callValid)
  -- The store of the result and the free of the locals.
  obtain ⟨resultMemory, resultAssignment⟩ :=
    (Memory.LocalAllocationInvariant.toStoresAvailable (program := checked)
      (runtime := applyDispatcher) applyInvariant).scalar
      (value := .pointer pairBlock Offset.zero) (.pointer _ _) resultLookup
  have resultInvariant :=
    Memory.LocalAllocationInvariant.assign (runtime := applyDispatcher) applyInvariant
      resultAssignment
  obtain ⟨finalMemory, freed⟩ :=
    Memory.LocalAllocationInvariant.freeLocalsExists (runtime := applyDispatcher)
      resultInvariant blocksInjective
  have setPreservation : memory.PreservesExistingBlocks setMemory :=
    closureSetMemory_preservesExistingBlocks setterSet
      ((entryPreservation.trans allocationPreservation).assignLocation
        (localFresh closureLookup) assignment)
      (fun valid => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le valid entryPreservation.frontierMonotone))
  have fieldAgreement : applyMemory.AgreesAt finalMemory pairBlock :=
    (Memory.assignLocation_agreesAt_of_ne
        (fun same => pairFresh (by rw [same]; exact setInvariant.blockValid resultLookup))
        resultAssignment).trans
      (Memory.State.freeList_agreesAt_of_blocks_ne
        (setInvariant.ne_of_mem_blocksOfLocals pairFresh) freed)
  refine ⟨pairBlock, finalMemory, fun valid => pairFresh (setPreservation.validBlock valid),
    (fieldAgreement.dereferenceLocation _ _ _).symm.trans firstField,
    (fieldAgreement.dereferenceLocation _ _ _).symm.trans secondField, ?_⟩
  intro continuation
  have allocAssignLeft :
      ClightSemantics.EvalLValue (clightModel checked applyDispatcher) locals
        (temps.set pairWithAllocationTemporary (.pointer entryMemory.nextBlock Offset.zero))
        allocatedMemory
        (.variable pairWithClosureLocal (RuntimeHeaderClight.objectPointerType clightContext))
        closureBlock (clightModel checked applyDispatcher).zeroOffset
        (clightModel checked applyDispatcher).fullBitfield :=
    .local closureLookup
  have resultAssignLeft :
      ClightSemantics.EvalLValue (clightModel checked applyDispatcher) locals
        ((temps.set pairWithAllocationTemporary (.pointer entryMemory.nextBlock Offset.zero)).set
          pairWithCallTemporary (.pointer pairBlock Offset.zero))
        applyMemory
        (.variable pairWithResultLocal (RuntimeHeaderClight.objectPointerType clightContext))
        resultBlock (clightModel checked applyDispatcher).zeroOffset
        (clightModel checked applyDispatcher).fullBitfield :=
    .local resultLookup
  have returnEvaluation :
      ClightSemantics.EvalExpr (clightModel checked applyDispatcher) locals
        ((temps.set pairWithAllocationTemporary (.pointer entryMemory.nextBlock Offset.zero)).set
          pairWithCallTemporary (.pointer pairBlock Offset.zero))
        resultMemory
        (.variable pairWithResultLocal (RuntimeHeaderClight.objectPointerType clightContext))
        (.pointer pairBlock Offset.zero) :=
    .lvalue (.local resultLookup)
      ((byValueAssignment checked applyDispatcher).byValueReadback (.pointer _ _)
        (pointerCasted pairBlock) resultAssignment)
  have freeLocals :
      (clightModel checked applyDispatcher).freeLocals
        ((clightModel checked applyDispatcher).blocksOfLocals locals) resultMemory finalMemory :=
    freed
  exact ⟨_, by
    clight_steps [entry, allocTarget.target.classify, allocEvaluateFunction, allocArguments,
      allocFindFunction, allocExternal, allocAssignLeft, pointerCasted _ allocatedMemory,
      assignment, setTarget.target.classify, setEvaluateFunction, setArguments, setFindFunction,
      setExternal, applyTarget.classify, applyTarget.evaluateFunction, applyArguments,
      applyTarget.findFunction, applyToFunctionType_eq, applyCall, resultAssignLeft,
      pointerCasted pairBlock applyMemory,
      resultAssignment, returnEvaluation, pointerCasted pairBlock resultMemory, freeLocals], by
    intro trace member
    repeat refine (List.mem_cons.mp member).elim (fun same => same) (fun member => ?_)
    rcases List.mem_append.mp member with member | member
    · rcases List.mem_append.mp member with member | member
      · exact applySilent trace member
      · exact List.eq_of_mem_singleton member
    · repeat refine (List.mem_cons.mp member).elim (fun same => same) (fun member => ?_)
      cases member⟩

end CertiLean.EndToEnd.PairWith
