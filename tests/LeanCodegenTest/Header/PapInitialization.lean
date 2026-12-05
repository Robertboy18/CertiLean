/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegenTest.Header.ExternalCallTotal
import LeanCodegenTest.Header.SharedApplication
import LeanCodegen.Runtime.Header.Inline.CallSitePap
import LeanCodegen.Simulation.Concrete.UnsignedToNat

/-!
# NON-VACUITY of the partial-application steps over a closure under construction

* `runFunction_computes`: the body
  `t = lean_alloc_closure(c, 3, 2); lean_closure_set(t, 0, a); lean_closure_set(t, 1, b);
  r = lean_apply_1(t, x); return r` `Computes` `b` from every memory at
  `ClosureApplicationRuntimeLayer.extend papProgram (dispatcher papProgram)`, when `c` points to
  `second(x, y, z) { return y; }`: `computes_of_callsReturnOwned` with
  `CallsReturnOwned.allocation`, `CallsReturnOwned.closureSet` twice (the closure under
  construction with no value, then `[a]`, then `[a, b]`), and
  `CallsReturnOwned.applyOneExclusive`, whose closure reads come from the closure object of
  count 1 (`ClosureInitialization.closureObject`, `ClosureObject.applyOneExclusiveCall`) and
  whose free from its size word and freeable range (`ClosureObject.preserved` past the callee).
  Two fixed arguments take the second store through `ClosureInitialization.store` at a nonempty
  list.
* `shareFunction_computes`: the same closure, `lean_inc(t)`, then `s = lean_apply_1(t, x);
  r = lean_apply_1(t, x); return r` `Computes` `b` when `a` and `b` are scalars:
  `CallsReturnOwned.incRef` (count 1 to 2: `ClosureObject.countRead`, `ClosureObject.storeCount`),
  `CallsReturnOwned.applyOneShared` (`lean_dec_ref` stores the count 1; the closure object at
  every count) and `CallsReturnOwned.applyOneExclusive`.
* `passFunction_computes`: the closure of `run`, built in `pass` and handed to the callee
  `applyOnce(f, x) { r = lean_apply_1(f, x); return r; }`, `Computes` `b`:
  `CallsReturnOwned.callPassing` with the passed set of the closure block, whose callee body has
  the closure object in its entry memory (`ClosureObject.preserved` past the entry) and applies
  it exclusively (`CallsReturnOwned.applyOneExclusive` on the passed block).
* `exists_secondBlock`, `runFunction_computes_some`, `shareFunction_computes_some`,
  `passFunction_computes_some`: the block of `second` exists, so the premises of
  `runFunction_computes`, `shareFunction_computes` and `passFunction_computes` hold.
* `initialization_exists`: `ClosureInitialization.exists_of_length_le` at the closure of the run.

Here `Computes` is: for every initial memory there exists a final memory preserving its existing
blocks such that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. Nothing is said about the other executions.
-/

namespace LeanCodegenTest.Header.PapInitialization

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd
open LeanCodegen.Runtime.Header.Inline
open LeanCodegenTest.Header.SharedApplication (incRefN_one_one)

/-- The parameters and temporaries of `run`: the function pointer `c`, the fixed arguments `a`
and `b`, the applied argument `x`, the closure `t` and the result `r`. -/
abbrev closureId : Clight.Ident := .one
@[inherit_doc closureId] abbrev firstFixedId : Clight.Ident := .bit0 .one
@[inherit_doc closureId] abbrev secondFixedId : Clight.Ident := .bit1 .one
@[inherit_doc closureId] abbrev appliedId : Clight.Ident := .bit0 (.bit0 .one)
@[inherit_doc closureId] abbrev closureTemp : Clight.Ident := .bit1 (.bit0 .one)
@[inherit_doc closureId] abbrev resultTemp : Clight.Ident := .bit0 (.bit1 .one)
/-- The parameters of `second`. -/
abbrev secondX : Clight.Ident := .bit1 (.bit1 .one)
@[inherit_doc secondX] abbrev secondY : Clight.Ident := .bit0 (.bit0 (.bit0 .one))
@[inherit_doc secondX] abbrev secondZ : Clight.Ident := .bit1 (.bit0 (.bit0 .one))
/-- The global definitions: `lean_alloc_closure`, `lean_closure_set`, `lean_apply_1`, `second`
and `run`. -/
abbrev allocId : Clight.Ident := .bit0 (.bit1 (.bit0 .one))
@[inherit_doc allocId] abbrev setId : Clight.Ident := .bit1 (.bit1 (.bit0 .one))
@[inherit_doc allocId] abbrev applyId : Clight.Ident := .bit0 (.bit0 (.bit1 .one))
@[inherit_doc allocId] abbrev secondId : Clight.Ident := .bit1 (.bit0 (.bit1 .one))
@[inherit_doc allocId] abbrev runId : Clight.Ident := .bit0 (.bit1 (.bit1 .one))
/-- The global definitions of `lean_inc` and `share`, and the temporary `s` of `share`. -/
abbrev incId : Clight.Ident := .bit1 (.bit1 (.bit1 .one))
@[inherit_doc incId] abbrev shareId : Clight.Ident := .bit0 (.bit0 (.bit0 (.bit0 .one)))
@[inherit_doc incId] abbrev sharedTemp : Clight.Ident := .bit1 (.bit0 (.bit0 (.bit0 .one)))
/-- The global definitions of `applyOnce` and `pass`. -/
abbrev applyOnceId : Clight.Ident := .bit0 (.bit1 (.bit0 (.bit0 .one)))
@[inherit_doc applyOnceId] abbrev passId : Clight.Ident := .bit1 (.bit1 (.bit0 (.bit0 .one)))

/-- `lean_object *second(lean_object *x, lean_object *y, lean_object *z) { return y; }`: a
function of the callee type of `lean_apply_1` at arity 3
(`ClosureApplicationRuntimeLayer.calleeFunctionType 3`). -/
def secondFunction : Clight.Function where
  returnType := ExternalCallTotal.objectType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(secondX, ExternalCallTotal.objectType), (secondY, ExternalCallTotal.objectType),
    (secondZ, ExternalCallTotal.objectType)]
  variables := []
  temporaries := []
  body := .return (some (.variable secondY ExternalCallTotal.objectType))

/-- The call of `lean_closure_set(t, index, argument)` in `run`. -/
def setterCall (index : UInt32) (argument : Clight.Ident) : Clight.Statement :=
  .call none
    (.variable setId (.function (RuntimeHeaderClight.objectSetParameters
      LP64ClightContext.context) .void Clight.defaultCallingConvention))
    [.tempVariable closureTemp ExternalCallTotal.objectType,
      .constInt index RuntimeHeaderClight.uint32Type,
      .variable argument ExternalCallTotal.objectType]

/-- The call `result = lean_apply_1(t, x)` in `run` and `share`. -/
def applyCall (result : Clight.Ident) : Clight.Statement :=
  .call (some result)
    (.variable applyId (.function (List.replicate 2 ExternalCallTotal.objectType)
      ExternalCallTotal.objectType Clight.defaultCallingConvention))
    [.tempVariable closureTemp ExternalCallTotal.objectType,
      .variable appliedId ExternalCallTotal.objectType]

/-- The call `t = lean_alloc_closure(c, 3, 2)` in `run` and `share`. -/
def allocationCall : Clight.Statement :=
  .call (some closureTemp)
    (.variable allocId (.function PartialApplicationHeaderClight.allocationParameters
      ExternalCallTotal.objectType Clight.defaultCallingConvention))
    [.variable closureId ExternalCallTotal.objectType,
      .constInt 3 RuntimeHeaderClight.uint32Type, .constInt 2 RuntimeHeaderClight.uint32Type]

/-- `lean_object *run(lean_object *c, lean_object *a, lean_object *b, lean_object *x) {
t = lean_alloc_closure(c, 3, 2); lean_closure_set(t, 0, a); lean_closure_set(t, 1, b);
r = lean_apply_1(t, x); return r; }`: the closure of `c` of arity 3 with the fixed arguments `a`
and `b`, applied to `x`, as `emitPartialApplication` emits it. -/
def runFunction : Clight.Function where
  returnType := ExternalCallTotal.objectType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(closureId, ExternalCallTotal.objectType),
    (firstFixedId, ExternalCallTotal.objectType), (secondFixedId, ExternalCallTotal.objectType),
    (appliedId, ExternalCallTotal.objectType)]
  variables := []
  temporaries := [(closureTemp, ExternalCallTotal.objectType),
    (resultTemp, ExternalCallTotal.objectType)]
  body := .sequence allocationCall
    (.sequence (setterCall 0 firstFixedId)
      (.sequence (setterCall 1 secondFixedId)
        (.sequence (applyCall resultTemp)
          (.return (some (.tempVariable resultTemp ExternalCallTotal.objectType))))))

/-- `lean_object *share(lean_object *c, lean_object *a, lean_object *b, lean_object *x) {
t = lean_alloc_closure(c, 3, 2); lean_closure_set(t, 0, a); lean_closure_set(t, 1, b);
lean_inc(t); s = lean_apply_1(t, x); r = lean_apply_1(t, x); return r; }`: the closure of `run`,
applied to `x` twice, first shared (count 2) and then exclusive (count 1). -/
def shareFunction : Clight.Function where
  returnType := ExternalCallTotal.objectType
  callingConvention := Clight.defaultCallingConvention
  parameters := runFunction.parameters
  variables := []
  temporaries := [(closureTemp, ExternalCallTotal.objectType),
    (sharedTemp, ExternalCallTotal.objectType), (resultTemp, ExternalCallTotal.objectType)]
  body := .sequence allocationCall
    (.sequence (setterCall 0 firstFixedId)
      (.sequence (setterCall 1 secondFixedId)
        (.sequence
          (.call none (.variable incId (.function [ExternalCallTotal.objectType] .void
              Clight.defaultCallingConvention))
            [.tempVariable closureTemp ExternalCallTotal.objectType])
          (.sequence (applyCall sharedTemp)
            (.sequence (applyCall resultTemp)
              (.return (some (.tempVariable resultTemp ExternalCallTotal.objectType))))))))

/-- `lean_object *applyOnce(lean_object *f, lean_object *x) { r = lean_apply_1(f, x);
return r; }` (`f` is `closureId`, `x` is `appliedId`): the callee that consumes the closure its
caller hands over, as the callee of the emitted pap of the certified_decide goals takes it
(`Bool.instDecidableForallOfDecidablePred._redArg`). -/
def applyOnceFunction : Clight.Function where
  returnType := ExternalCallTotal.objectType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(closureId, ExternalCallTotal.objectType),
    (appliedId, ExternalCallTotal.objectType)]
  variables := []
  temporaries := [(resultTemp, ExternalCallTotal.objectType)]
  body := .sequence
    (.call (some resultTemp)
      (.variable applyId (.function (List.replicate 2 ExternalCallTotal.objectType)
        ExternalCallTotal.objectType Clight.defaultCallingConvention))
      [.variable closureId ExternalCallTotal.objectType,
        .variable appliedId ExternalCallTotal.objectType])
    (.return (some (.tempVariable resultTemp ExternalCallTotal.objectType)))

/-- `lean_object *pass(lean_object *c, lean_object *a, lean_object *b, lean_object *x) {
t = lean_alloc_closure(c, 3, 2); lean_closure_set(t, 0, a); lean_closure_set(t, 1, b);
r = applyOnce(t, x); return r; }`: the closure of `run`, built by the caller and applied by its
callee. -/
def passFunction : Clight.Function where
  returnType := ExternalCallTotal.objectType
  callingConvention := Clight.defaultCallingConvention
  parameters := runFunction.parameters
  variables := []
  temporaries := [(closureTemp, ExternalCallTotal.objectType),
    (resultTemp, ExternalCallTotal.objectType)]
  body := .sequence allocationCall
    (.sequence (setterCall 0 firstFixedId)
      (.sequence (setterCall 1 secondFixedId)
        (.sequence
          (.call (some resultTemp)
            (.variable applyOnceId (ClightSemantics.functionType applyOnceFunction))
            [.tempVariable closureTemp ExternalCallTotal.objectType,
              .variable appliedId ExternalCallTotal.objectType])
          (.return (some (.tempVariable resultTemp ExternalCallTotal.objectType))))))

/-- The program of `run`, `share`, `second`, `applyOnce`, `pass` and the header declarations of
`lean_alloc_closure`, `lean_closure_set`, `lean_apply_1` and `lean_inc`. -/
def papInput : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(allocId, .function (.external
        (ClosureRuntimeLayer.allocationExternal LP64ClightContext.context)
        PartialApplicationHeaderClight.allocationParameters ExternalCallTotal.objectType
        Clight.defaultCallingConvention)),
      (setId, .function (.external
        (ClosureRuntimeLayer.setterExternal LP64ClightContext.context)
        (RuntimeHeaderClight.objectSetParameters LP64ClightContext.context) .void
        Clight.defaultCallingConvention)),
      (applyId, .function (.external
        (ClosureApplicationRuntimeLayer.applyOneExternal LP64ClightContext.context)
        (List.replicate 2 ExternalCallTotal.objectType) ExternalCallTotal.objectType
        Clight.defaultCallingConvention)),
      (secondId, .function (.internal secondFunction)),
      (runId, .function (.internal runFunction)),
      (incId, .function (.external
        (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc")
        [ExternalCallTotal.objectType] .void Clight.defaultCallingConvention)),
      (shareId, .function (.internal shareFunction)),
      (applyOnceId, .function (.internal applyOnceFunction)),
      (passId, .function (.internal passFunction))]
  publicNames := []
  main := runId

/-- The checked program of `papInput`. -/
def papProgram : CheckedProgram where
  input := papInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- The runtime of the test: the dispatcher with the rules of `lean_apply_1`. -/
abbrev papRuntime : Concrete.Runtime.Interface :=
  ClosureApplicationRuntimeLayer.extend papProgram (dispatcher papProgram)

set_option maxRecDepth 8000 in
/-- `second` has an execution returning its second argument at the silent dispatcher. The statement
is `Computes`: for every initial memory there exists a final memory preserving its existing blocks
such that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. -/
theorem secondFunction_computes (a b x : UInt64) :
    Computes papProgram (dispatcher papProgram).silent secondFunction
      [.long a, .long b, .long x] (.long b) := by
  refine computes_of_callsReturnFrom
    (var := declaredParameterValue? secondFunction.parameters [.long a, .long b, .long x])
    (by decide)
    (fun _ member => by
      simp only [secondFunction, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> exact .pointer _ _)
    rfl ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, trivial⟩ member_of_declaredParameterValue?
    fun _ => ⟨fun _ var _ =>
      var = declaredParameterValue? secondFunction.parameters [.long a, .long b, .long x], rfl,
      ?_⟩
  exact .tail fun _ _ _ hS => by subst hS; rfl

/-- Every `.long` value reads back as itself after its 64-bit store. -/
theorem long_decoded (values : List UInt64) :
    ∀ value ∈ values.map Value.long,
      Memory.decode .int64 (Memory.encode .int64 value) = value := by
  intro value member
  obtain ⟨word, -, rfl⟩ := List.mem_map.mp member
  exact Memory.decode_encode_of_canonical (type := .pointer .void Clight.noAttr)
    (chunk := .int64) (value := .long word) (by rfl) trivial

set_option maxRecDepth 8000 in
/-- **The partial application of arity 3 with two fixed arguments, through the closure under
construction.** When `block` holds `second`, the call of `run` on the pointer to `second`, `a`, `b`
and `x` has an execution returning `b` at `papRuntime`: after the entry into `bodyMemory`, the frame
owns the blocks from the frontier of `bodyMemory` on; `lean_alloc_closure` gives the closure under
construction with no value (`CallsReturnOwned.allocation`), the two calls of `lean_closure_set` give
it with `[a]` and with `[a, b]` (`CallsReturnOwned.closureSet`), and `lean_apply_1` calls `second`
on `[a, b, x]` in the exclusive saturating case (`ClosureInitialization.closureObject`,
`ClosureObject.applyOneExclusiveCall`), which returns `b` silently, then frees the closure block
(`ClosureInitialization.sizeWordRead`, `ClosureInitialization.freeable`). The statement is
`Computes`: for every initial memory there exists a final memory preserving its existing blocks such
that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. -/
theorem runFunction_computes {block : Block}
    (found : (clightModel papProgram (dispatcher papProgram)).findFunction
      (.pointer block Offset.zero) = some (.internal secondFunction))
    (a b x : UInt64) :
    Computes papProgram papRuntime runFunction
      [.pointer block Offset.zero, .long a, .long b, .long x] (.long b) := by
  have includes : ClosureRuntimeLayer.Includes papRuntime :=
    (closureRuntimeIncludes_dispatcher papProgram).lift
      (ClosureApplicationRuntimeLayer.Call papProgram (dispatcher papProgram))
  refine computes_of_callsReturnOwned
    (var := declaredParameterValue? runFunction.parameters
      [.pointer block Offset.zero, .long a, .long b, .long x])
    (by decide)
    (fun _ member => by
      simp only [runFunction, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> exact .pointer _ _)
    rfl ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, trivial⟩
    (fun h => .inl (member_of_declaredParameterValue? h))
    fun {_ _ entryTemps bodyMemory} _ => ⟨fun memory var temps => memory = bodyMemory ∧
      var = declaredParameterValue? runFunction.parameters
        [.pointer block Offset.zero, .long a, .long b, .long x] ∧ temps = entryTemps,
      ⟨rfl, rfl, rfl⟩, ?_⟩
  exact .sequence (CallsReturnOwned.allocation (result := some closureTemp) (arity := 3)
    (numFixed := 2)
    (S' := fun memory var temps =>
      ClosureInitialization bodyMemory (.pointer block Offset.zero) 3 2 [] memory ∧
      var = declaredParameterValue? runFunction.parameters
        [.pointer block Offset.zero, .long a, .long b, .long x] ∧
      temps = entryTemps.set closureTemp (.pointer bodyMemory.nextBlock Offset.zero))
    includes ⟨by decide, .head _, by decide⟩ (by decide) (by decide) (by decide)
    (fun _ _ _ hS => by
      obtain ⟨rfl, rfl, rfl⟩ := hS
      exact ⟨_, rfl, fun _ initialization => ⟨initialization, rfl, rfl⟩⟩)
    (.next (.sequence (CallsReturnOwned.closureSet (arity := 3) (index := 0) (numFixed := 2)
      (S' := fun memory var temps =>
        ClosureInitialization bodyMemory (.pointer block Offset.zero) 3 2 [.long a] memory ∧
        var = declaredParameterValue? runFunction.parameters
          [.pointer block Offset.zero, .long a, .long b, .long x] ∧
        temps = entryTemps.set closureTemp (.pointer bodyMemory.nextBlock Offset.zero))
      includes ⟨by decide, .tail _ (.head _), by decide⟩ (by decide) (by decide)
      (fun _ _ _ hS => by
        obtain ⟨initialization, rfl, rfl⟩ := hS
        exact ⟨bodyMemory, _, [], .long a, rfl, rfl, initialization, Nat.le_refl _,
          fun _ next => ⟨next, rfl, rfl⟩⟩)
      (.next (.sequence (CallsReturnOwned.closureSet (arity := 3) (index := 1) (numFixed := 2)
        (S' := fun memory var temps =>
          ClosureInitialization bodyMemory (.pointer block Offset.zero) 3 2 [.long a, .long b]
            memory ∧
          var = declaredParameterValue? runFunction.parameters
            [.pointer block Offset.zero, .long a, .long b, .long x] ∧
          temps = entryTemps.set closureTemp (.pointer bodyMemory.nextBlock Offset.zero))
        includes ⟨by decide, .tail _ (.head _), by decide⟩ (by decide) (by decide)
        (fun _ _ _ hS => by
          obtain ⟨initialization, rfl, rfl⟩ := hS
          exact ⟨bodyMemory, _, [.long a], .long b, rfl, rfl, initialization, Nat.le_refl _,
            fun _ next => ⟨next, rfl, rfl⟩⟩)
        (.next (.sequence (CallsReturnOwned.applyOneExclusive
          (S' := fun _ var temps =>
            var = declaredParameterValue? runFunction.parameters
              [.pointer block Offset.zero, .long a, .long b, .long x] ∧
            temps = (entryTemps.set closureTemp (.pointer bodyMemory.nextBlock Offset.zero)).set
              resultTemp (.long b))
          ⟨by decide, .tail _ (.tail _ (.head _)), by decide⟩
          (fun memory _ _ hS => by
            obtain ⟨initialization, rfl, rfl⟩ := hS
            have object := initialization.closureObject (long_decoded [a, b])
            obtain ⟨returnMemory, calleePreservation, calleeRun⟩ :=
              secondFunction_computes a b x memory
            obtain ⟨calleeTraces, calleeSteps⟩ := calleeRun .stop
            have internal := Concrete.InternalSteps.ofSilent calleeSteps
            have returned := object.preserved calleePreservation
            refine ⟨.pointer bodyMemory.nextBlock Offset.zero, .long x,
              .pointer block Offset.zero, [.long a, .long b, .long x], 2, secondFunction,
              bodyMemory.nextBlock, rfl, rfl, Nat.le_refl _,
              ClosureObject.applyOneExclusiveCall (values := [.long a, .long b])
                (argument := .long x) object (Nat.le_of_ble_eq_true rfl),
              found, rfl,
              .long b, returnMemory, _, calleeTraces, internal.toSteps, internal.traces_empty,
              calleePreservation.outside _,
              Memory.State.mallocFree_eq_clearRange (size := closureAllocationBytes 2)
                returned.sizeWordRead (by decide) (by decide) returned.freeable, rfl, rfl⟩)
          (.next (.tail fun _ _ _ hS => by obtain ⟨rfl, rfl⟩ := hS; rfl))))))))))))

set_option maxRecDepth 8000 in
/-- **The shared and the exclusive application of the closure object of arity 3 with two fixed
arguments.** When `block` holds `second` and the fixed arguments `a` and `b` are scalars (odd
words), the call of `share` on the pointer to `second`, `a`, `b` and `x` has an execution returning
`b` at `papRuntime`: the allocation and the two stores make the closure object of count 1
(`ClosureInitialization.closureObject`), `lean_inc` raises its count to 2
(`CallsReturnOwned.incRef`, `ClosureObject.countRead`, `ClosureObject.storeCount`), the first
`lean_apply_1` takes the shared rule (`CallsReturnOwned.applyOneShared`: the scalar fixed arguments
need no increment, `second` runs on `[a, b, x]`, and `lean_dec_ref` stores the count 1:
`ClosureObject.preserved`, `ClosureObject.storeCount`), and the second takes the exclusive rule
(`ClosureObject.applyOneExclusiveCall`: `second` runs again, and the closure block is freed). The
statement is `Computes`: for every initial memory there exists a final memory preserving its
existing blocks such that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. -/
theorem shareFunction_computes {block : Block}
    (found : (clightModel papProgram (dispatcher papProgram)).findFunction
      (.pointer block Offset.zero) = some (.internal secondFunction))
    (a b x : UInt64) (oddA : a % 2 = 1) (oddB : b % 2 = 1) :
    Computes papProgram papRuntime shareFunction
      [.pointer block Offset.zero, .long a, .long b, .long x] (.long b) := by
  have includes : ClosureRuntimeLayer.Includes papRuntime :=
    (closureRuntimeIncludes_dispatcher papProgram).lift
      (ClosureApplicationRuntimeLayer.Call papProgram (dispatcher papProgram))
  have refIncludes : RefCountRuntimeLayer.Includes papRuntime :=
    (dataRuntimeIncludes_dispatcher papProgram).refCount.lift
      (ClosureApplicationRuntimeLayer.Call papProgram (dispatcher papProgram))
  refine computes_of_callsReturnOwned
    (var := declaredParameterValue? shareFunction.parameters
      [.pointer block Offset.zero, .long a, .long b, .long x])
    (by decide)
    (fun _ member => by
      simp only [shareFunction, runFunction, List.mem_cons, List.not_mem_nil,
        or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> exact .pointer _ _)
    rfl ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, trivial⟩
    (fun h => .inl (member_of_declaredParameterValue? h))
    fun {_ _ entryTemps bodyMemory} _ => ⟨fun memory var temps => memory = bodyMemory ∧
      var = declaredParameterValue? shareFunction.parameters
        [.pointer block Offset.zero, .long a, .long b, .long x] ∧ temps = entryTemps,
      ⟨rfl, rfl, rfl⟩, ?_⟩
  exact .sequence (CallsReturnOwned.allocation (result := some closureTemp) (arity := 3)
    (numFixed := 2)
    (S' := fun memory var temps =>
      ClosureInitialization bodyMemory (.pointer block Offset.zero) 3 2 [] memory ∧
      var = declaredParameterValue? shareFunction.parameters
        [.pointer block Offset.zero, .long a, .long b, .long x] ∧
      temps = entryTemps.set closureTemp (.pointer bodyMemory.nextBlock Offset.zero))
    includes ⟨by decide, .head _, by decide⟩ (by decide) (by decide) (by decide)
    (fun _ _ _ hS => by
      obtain ⟨rfl, rfl, rfl⟩ := hS
      exact ⟨_, rfl, fun _ initialization => ⟨initialization, rfl, rfl⟩⟩)
    (.next (.sequence (CallsReturnOwned.closureSet (arity := 3) (index := 0) (numFixed := 2)
      (S' := fun memory var temps =>
        ClosureInitialization bodyMemory (.pointer block Offset.zero) 3 2 [.long a] memory ∧
        var = declaredParameterValue? shareFunction.parameters
          [.pointer block Offset.zero, .long a, .long b, .long x] ∧
        temps = entryTemps.set closureTemp (.pointer bodyMemory.nextBlock Offset.zero))
      includes ⟨by decide, .tail _ (.head _), by decide⟩ (by decide) (by decide)
      (fun _ _ _ hS => by
        obtain ⟨initialization, rfl, rfl⟩ := hS
        exact ⟨bodyMemory, _, [], .long a, rfl, rfl, initialization, Nat.le_refl _,
          fun _ next => ⟨next, rfl, rfl⟩⟩)
      (.next (.sequence (CallsReturnOwned.closureSet (arity := 3) (index := 1) (numFixed := 2)
        (S' := fun memory var temps =>
          ClosureObject memory bodyMemory.nextBlock 1 (.pointer block Offset.zero) 3
            [.long a, .long b] ∧
          var = declaredParameterValue? shareFunction.parameters
            [.pointer block Offset.zero, .long a, .long b, .long x] ∧
          temps = entryTemps.set closureTemp (.pointer bodyMemory.nextBlock Offset.zero))
        includes ⟨by decide, .tail _ (.head _), by decide⟩ (by decide) (by decide)
        (fun _ _ _ hS => by
          obtain ⟨initialization, rfl, rfl⟩ := hS
          exact ⟨bodyMemory, _, [.long a], .long b, rfl, rfl, initialization, Nat.le_refl _,
            fun _ next => ⟨next.closureObject (long_decoded [a, b]), rfl, rfl⟩⟩)
        (.next (.sequence (CallsReturnOwned.incRef
          (S' := fun memory var temps =>
            ClosureObject memory bodyMemory.nextBlock 2 (.pointer block Offset.zero) 3
              [.long a, .long b] ∧
            var = declaredParameterValue? shareFunction.parameters
              [.pointer block Offset.zero, .long a, .long b, .long x] ∧
            temps = entryTemps.set closureTemp (.pointer bodyMemory.nextBlock Offset.zero))
          refIncludes (.inl rfl)
          ⟨by decide, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), by decide⟩
          (fun _ _ _ hS => by
            obtain ⟨object, rfl, rfl⟩ := hS
            refine ⟨bodyMemory.nextBlock, 1, rfl, Nat.le_refl _, object.countRead,
              object.countWritable, fun later increment => ?_⟩
            obtain ⟨rc, count, stored | ⟨same, -⟩⟩ := increment
            · cases DecRef.CountAt.unique count object.countRead
              rw [show ({ toUInt32 := 1 } : Int32) = 1 from rfl, incRefN_one_one] at stored
              exact ⟨object.storeCount stored, rfl, rfl⟩
            · cases DecRef.CountAt.unique count object.countRead
              rw [show ({ toUInt32 := 1 } : Int32) = 1 from rfl, incRefN_one_one] at same
              exact absurd same (by decide))
          (.next (.sequence (CallsReturnOwned.applyOneShared
            (S' := fun memory var temps =>
              ClosureObject memory bodyMemory.nextBlock 1 (.pointer block Offset.zero) 3
                [.long a, .long b] ∧
              var = declaredParameterValue? shareFunction.parameters
                [.pointer block Offset.zero, .long a, .long b, .long x] ∧
              temps = (entryTemps.set closureTemp
                (.pointer bodyMemory.nextBlock Offset.zero)).set sharedTemp (.long b))
            ⟨by decide, .tail _ (.tail _ (.head _)), by decide⟩
            (fun memory _ _ hS => by
              obtain ⟨object, rfl, rfl⟩ := hS
              obtain ⟨returnMemory, calleePreservation, calleeRun⟩ :=
                secondFunction_computes a b x memory
              obtain ⟨calleeTraces, calleeSteps⟩ := calleeRun .stop
              have internal := Concrete.InternalSteps.ofSilent calleeSteps
              have returned := object.preserved calleePreservation
              have one : ((2 : UInt32).toInt32 - 1).toUInt32 = 1 := by decide
              obtain ⟨exitMemory, store⟩ := DecRef.store_some
                (.int ((2 : UInt32).toInt32 - 1).toUInt32) returned.countWritable
              refine ⟨.long x, .pointer block Offset.zero, bodyMemory.nextBlock, 2,
                [.long a, .long b], 2, secondFunction, rfl, Nat.le_refl _, by decide,
                object.countRead, by decide, object.arityRead, object.fixedCountRead,
                object.functionRead, object.argumentLoads, fun _ member => by simp at member,
                found, rfl, .long b, memory, returnMemory, exitMemory, calleeTraces,
                .scalar oddA (.scalar oddB .nil), internal.toSteps, internal.traces_empty,
                calleePreservation.outside _,
                .decrement returned.countRead (by decide) store,
                (Memory.State.PreservesBlocksOutside.refl _ returnMemory).release_of_lt
                  (.inr (Nat.le_refl _)) returned.countRead (by decide)
                  (.decrement returned.countRead (by decide) store), ?_, rfl, rfl⟩
              rw [one] at store
              exact returned.storeCount store)
            (.next (.sequence (CallsReturnOwned.applyOneExclusive
              (S' := fun _ var temps =>
                var = declaredParameterValue? shareFunction.parameters
                  [.pointer block Offset.zero, .long a, .long b, .long x] ∧
                temps = ((entryTemps.set closureTemp
                  (.pointer bodyMemory.nextBlock Offset.zero)).set sharedTemp (.long b)).set
                    resultTemp (.long b))
              ⟨by decide, .tail _ (.tail _ (.head _)), by decide⟩
              (fun memory _ _ hS => by
                obtain ⟨object, rfl, rfl⟩ := hS
                obtain ⟨returnMemory, calleePreservation, calleeRun⟩ :=
                  secondFunction_computes a b x memory
                obtain ⟨calleeTraces, calleeSteps⟩ := calleeRun .stop
                have internal := Concrete.InternalSteps.ofSilent calleeSteps
                have returned := object.preserved calleePreservation
                refine ⟨.pointer bodyMemory.nextBlock Offset.zero, .long x,
                  .pointer block Offset.zero, [.long a, .long b, .long x], 2, secondFunction,
                  bodyMemory.nextBlock, rfl, rfl, Nat.le_refl _,
                  ClosureObject.applyOneExclusiveCall (values := [.long a, .long b])
                    (argument := .long x) object (Nat.le_of_ble_eq_true rfl),
                  found, rfl,
                  .long b, returnMemory, _, calleeTraces, internal.toSteps,
                  internal.traces_empty, calleePreservation.outside _,
                  Memory.State.mallocFree_eq_clearRange (size := closureAllocationBytes 2)
                    returned.sizeWordRead (by decide) (by decide) returned.freeable, rfl, rfl⟩)
              (.next (.tail fun _ _ _ hS => by
                obtain ⟨rfl, rfl⟩ := hS; rfl))))))))))))))))))

set_option maxRecDepth 8000 in
/-- **The closure built by the caller and applied by its callee.** When `block` holds `second`, the
call of `pass` on the pointer to `second`, `a`, `b` and `x` has an execution returning `b` at
`papRuntime`: the allocation and the two stores make the closure under construction with `[a, b]` in
an owned block of `pass` (`CallsReturnOwned.allocation`, `CallsReturnOwned.closureSet`), and the
call of `applyOnce` hands that block over (`CallsReturnOwned.callPassing` with the passed set of the
closure block): after every entry from the calling memory, the closure object of count 1 is in the
entry memory (`ClosureInitialization.closureObject`, `ClosureObject.preserved` past the entry), and
`lean_apply_1` in `applyOnce` takes the exclusive rule on the passed block (`second` runs on
`[a, b, x]`, then the closure block is freed). The statement is `Computes`: for every initial memory
there exists a final memory preserving its existing blocks such that, for every continuation, some
finite execution returns the stated value to `continuation.callContinuation` in that final memory.
-/
theorem passFunction_computes {block : Block}
    (found : (clightModel papProgram (dispatcher papProgram)).findFunction
      (.pointer block Offset.zero) = some (.internal secondFunction))
    (a b x : UInt64) :
    Computes papProgram papRuntime passFunction
      [.pointer block Offset.zero, .long a, .long b, .long x] (.long b) := by
  have includes : ClosureRuntimeLayer.Includes papRuntime :=
    (closureRuntimeIncludes_dispatcher papProgram).lift
      (ClosureApplicationRuntimeLayer.Call papProgram (dispatcher papProgram))
  refine computes_of_callsReturnOwned
    (var := declaredParameterValue? passFunction.parameters
      [.pointer block Offset.zero, .long a, .long b, .long x])
    (by decide)
    (fun _ member => by
      simp only [passFunction, runFunction, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> exact .pointer _ _)
    rfl ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, trivial⟩
    (fun h => .inl (member_of_declaredParameterValue? h))
    fun {_ _ entryTemps bodyMemory} _ => ⟨fun memory var temps => memory = bodyMemory ∧
      var = declaredParameterValue? passFunction.parameters
        [.pointer block Offset.zero, .long a, .long b, .long x] ∧ temps = entryTemps,
      ⟨rfl, rfl, rfl⟩, ?_⟩
  exact .sequence (CallsReturnOwned.allocation (result := some closureTemp) (arity := 3)
    (numFixed := 2)
    (S' := fun memory var temps =>
      ClosureInitialization bodyMemory (.pointer block Offset.zero) 3 2 [] memory ∧
      var = declaredParameterValue? passFunction.parameters
        [.pointer block Offset.zero, .long a, .long b, .long x] ∧
      temps = entryTemps.set closureTemp (.pointer bodyMemory.nextBlock Offset.zero))
    includes ⟨by decide, .head _, by decide⟩ (by decide) (by decide) (by decide)
    (fun _ _ _ hS => by
      obtain ⟨rfl, rfl, rfl⟩ := hS
      exact ⟨_, rfl, fun _ initialization => ⟨initialization, rfl, rfl⟩⟩)
    (.next (.sequence (CallsReturnOwned.closureSet (arity := 3) (index := 0) (numFixed := 2)
      (S' := fun memory var temps =>
        ClosureInitialization bodyMemory (.pointer block Offset.zero) 3 2 [.long a] memory ∧
        var = declaredParameterValue? passFunction.parameters
          [.pointer block Offset.zero, .long a, .long b, .long x] ∧
        temps = entryTemps.set closureTemp (.pointer bodyMemory.nextBlock Offset.zero))
      includes ⟨by decide, .tail _ (.head _), by decide⟩ (by decide) (by decide)
      (fun _ _ _ hS => by
        obtain ⟨initialization, rfl, rfl⟩ := hS
        exact ⟨bodyMemory, _, [], .long a, rfl, rfl, initialization, Nat.le_refl _,
          fun _ next => ⟨next, rfl, rfl⟩⟩)
      (.next (.sequence (CallsReturnOwned.closureSet (arity := 3) (index := 1) (numFixed := 2)
        (S' := fun memory var temps =>
          ClosureInitialization bodyMemory (.pointer block Offset.zero) 3 2 [.long a, .long b]
            memory ∧
          var = declaredParameterValue? passFunction.parameters
            [.pointer block Offset.zero, .long a, .long b, .long x] ∧
          temps = entryTemps.set closureTemp (.pointer bodyMemory.nextBlock Offset.zero))
        includes ⟨by decide, .tail _ (.head _), by decide⟩ (by decide) (by decide)
        (fun _ _ _ hS => by
          obtain ⟨initialization, rfl, rfl⟩ := hS
          exact ⟨bodyMemory, _, [.long a], .long b, rfl, rfl, initialization, Nat.le_refl _,
            fun _ next => ⟨next, rfl, rfl⟩⟩)
        (.next (.sequence (CallsReturnOwned.callPassing
          (S' := fun _ var temps =>
            var = declaredParameterValue? passFunction.parameters
              [.pointer block Offset.zero, .long a, .long b, .long x] ∧
            temps = (entryTemps.set closureTemp (.pointer bodyMemory.nextBlock Offset.zero)).set
              resultTemp (.long b))
          ⟨by decide,
            .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),
            by decide⟩
          (by decide)
          (fun _ member => by
            simp only [applyOnceFunction, List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl <;> exact .pointer _ _)
          (fun memory _ _ hS => by
            obtain ⟨initialization, rfl, rfl⟩ := hS
            refine ⟨[.pointer bodyMemory.nextBlock Offset.zero, .long x],
              fun closureBlock => closureBlock = bodyMemory.nextBlock,
              declaredParameterValue? applyOnceFunction.parameters
                [.pointer bodyMemory.nextBlock Offset.zero, .long x],
              .long b, rfl, rfl, ⟨fun _ => rfl, fun _ => rfl, trivial⟩,
              member_of_declaredParameterValue?,
              fun _ passed => by subst passed; exact ⟨Nat.le_refl _, initialization.validBlock⟩,
              fun {_ calleeTemps calleeMemory} entry => ?_,
              fun _ _ => ⟨rfl, rfl⟩⟩
            have object := (initialization.closureObject (long_decoded [a, b])).preserved
              (Memory.functionEntry_preservesExistingBlocks papProgram papRuntime entry)
            refine ⟨fun memory var temps => memory = calleeMemory ∧
              var = declaredParameterValue? applyOnceFunction.parameters
                [.pointer bodyMemory.nextBlock Offset.zero, .long x] ∧ temps = calleeTemps,
              ⟨rfl, rfl, rfl⟩, ?_⟩
            exact .sequence (CallsReturnOwned.applyOneExclusive
              (S' := fun _ var temps =>
                var = declaredParameterValue? applyOnceFunction.parameters
                  [.pointer bodyMemory.nextBlock Offset.zero, .long x] ∧
                temps = calleeTemps.set resultTemp (.long b))
              ⟨by decide, .tail _ (.tail _ (.head _)), by decide⟩
              (fun applyMemory _ _ hS => by
                obtain ⟨rfl, rfl, rfl⟩ := hS
                obtain ⟨returnMemory, calleePreservation, calleeRun⟩ :=
                  secondFunction_computes a b x applyMemory
                obtain ⟨calleeTraces, calleeSteps⟩ := calleeRun .stop
                have internal := Concrete.InternalSteps.ofSilent calleeSteps
                have returned := object.preserved calleePreservation
                refine ⟨.pointer bodyMemory.nextBlock Offset.zero, .long x,
                  .pointer block Offset.zero, [.long a, .long b, .long x], 2, secondFunction,
                  bodyMemory.nextBlock, rfl, rfl, Or.inl rfl,
                  ClosureObject.applyOneExclusiveCall (values := [.long a, .long b])
                    (argument := .long x) object (Nat.le_of_ble_eq_true rfl),
                  found, rfl,
                  .long b, returnMemory, _, calleeTraces, internal.toSteps,
                  internal.traces_empty, calleePreservation.outside _,
                  Memory.State.mallocFree_eq_clearRange (size := closureAllocationBytes 2)
                    returned.sizeWordRead (by decide) (by decide) returned.freeable, rfl, rfl⟩)
              (.next (.tail fun _ _ _ hS => by obtain ⟨rfl, rfl⟩ := hS; rfl))))
          (.next (.tail fun _ _ _ hS => by obtain ⟨rfl, rfl⟩ := hS; rfl))))))))))))

/-- The block of `second` exists in the global environment of `papProgram`. -/
theorem exists_secondBlock : ∃ block : Block,
    (clightModel papProgram (dispatcher papProgram)).findFunction
      (.pointer block Offset.zero) = some (.internal secondFunction) := by
  obtain ⟨block, _, found⟩ := Global.ofDefinitions_member_resolution papInput.publicNames
    papInput.definitions (by decide) secondId _
    (.tail _ (.tail _ (.tail _ (.head _))))
  refine ⟨block, ?_⟩
  have same : Global.ofProgram papProgram.input =
      Global.ofDefinitions papInput.publicNames papInput.definitions := rfl
  simp [clightModel, Global.Environment.findFunction, Global.Environment.findFunctionPointer,
    same, found]

/-- **`run` computes on the pointer to `second`**: some block holds `second` (`exists_secondBlock`),
and the call of `run` on the pointer to it, `a`, `b` and `x` has an execution returning `b`. The
statement is `∃ block, Computes ...` at that block, where `Computes` is: for every initial memory
there exists a final memory preserving its existing blocks such that, for every continuation, some
finite execution returns the stated value to `continuation.callContinuation` in that final memory.
-/
theorem runFunction_computes_some (a b x : UInt64) :
    ∃ block : Block, Computes papProgram papRuntime runFunction
      [.pointer block Offset.zero, .long a, .long b, .long x] (.long b) :=
  let ⟨_, found⟩ := exists_secondBlock
  ⟨_, runFunction_computes found a b x⟩

/-- **`share` computes on the pointer to `second`** at every two scalar fixed arguments. -/
theorem shareFunction_computes_some (a b x : UInt64) (oddA : a % 2 = 1) (oddB : b % 2 = 1) :
    ∃ block : Block, Computes papProgram papRuntime shareFunction
      [.pointer block Offset.zero, .long a, .long b, .long x] (.long b) :=
  let ⟨_, found⟩ := exists_secondBlock
  ⟨_, shareFunction_computes found a b x oddA oddB⟩

/-- **`pass` computes on the pointer to `second`**: the closure that `pass` builds is applied by
`applyOnce`, for every `a`, `b` and `x`. -/
theorem passFunction_computes_some (a b x : UInt64) :
    ∃ block : Block, Computes papProgram papRuntime passFunction
      [.pointer block Offset.zero, .long a, .long b, .long x] (.long b) :=
  let ⟨_, found⟩ := exists_secondBlock
  ⟨_, passFunction_computes found a b x⟩

/-- The closure of `run` under construction exists from every memory, at every stage. -/
theorem initialization_exists (start : Memory.State) (code : Value) (a b : UInt64) :
    (∃ memory, ClosureInitialization start code 3 2 [] memory) ∧
      (∃ memory, ClosureInitialization start code 3 2 [.long a] memory) ∧
      ∃ memory, ClosureInitialization start code 3 2 [.long a, .long b] memory :=
  ⟨ClosureInitialization.exists_of_length_le start code 3 2 [] (by decide),
    ClosureInitialization.exists_of_length_le start code 3 2 [.long a] (Nat.le_of_ble_eq_true rfl),
    ClosureInitialization.exists_of_length_le start code 3 2 [.long a, .long b]
      (Nat.le_of_ble_eq_true rfl)⟩

/-- info: #assert_axioms: checked 10, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms secondFunction_computes long_decoded runFunction_computes shareFunction_computes
  passFunction_computes exists_secondBlock runFunction_computes_some shareFunction_computes_some
  passFunction_computes_some initialization_exists

end LeanCodegenTest.Header.PapInitialization

/-! ## The statement of the retired `ClosureObject.countAt`

The retired `LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureObject.countAt` is an alias of the
field `ClosureObject.countRead`, which is, by unfolding, the count read
`DecRef.CountAt memory block Offset.zero count.toInt32` of the reference-count rules; the proofs
above use the field. The copy below keeps its statement, word for word, proved by the field. -/

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime

namespace LeanCodegenTest.CountAtAlias.LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureObject

variable {memory : Memory.State} {block : Block} {count : UInt32} {code : Value} {arity : Nat}
  {values : List Value}

/-- The count word of the closure object, as the count read of the reference-count rules. -/
theorem countAt (object : ClosureObject memory block count code arity values) :
    DecRef.CountAt memory block Offset.zero count.toInt32 :=
  object.countRead

#assert_axioms countAt

end LeanCodegenTest.CountAtAlias.LeanCodegen.CompCert.V318.Concrete.Runtime.ClosureObject
