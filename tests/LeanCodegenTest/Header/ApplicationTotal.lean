/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegenTest.Header.ExternalCallTotal
import LeanCodegen.Runtime.Header.Inline.CallSiteClosure
import LeanCodegen.Tactic.Header.ClaimApplication

/-!
# NON-VACUITY of the closure steps

* `testFunction_totalCorrect_application`: every premise of
  `Tactic.Header.totalCorrect_of_computes_applyCalleesCheck`
  (LeanCodegen/Tactic/Header/ClaimApplication.lean) holds for `testFunction` at `lean_object *`
  in a program that also defines a function of the callee type of `lean_apply_1`
  (`identityFunction`, in `functions`), with `allowed = [lean_is_scalar, lean_apply_1]`, at the
  runtime `ClosureApplicationRuntimeLayer.extend program (dispatcher program)`.
* `allocateFunction_computes`: the body `t = lean_alloc_closure(a, 2, 1); return 1` `Computes`
  1 at the dispatcher, from every memory: `computes_of_callsReturnFrom` with the call of
  `CallsReturnFrom.allocation` (LeanCodegen/Runtime/Header/Inline/CallSiteClosure.lean), whose
  result, the fresh pointer, is a value of the calling memory.

Here `Computes` is: for every initial memory there exists a final memory preserving its existing
blocks such that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. Nothing is said about the other executions.
-/

namespace LeanCodegenTest.Header.ApplicationTotal

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EndToEnd
open LeanCodegen.Source.Claim
open LeanCodegen.Tactic.Header
open LeanCodegen.Runtime.Header.Inline
open LeanCodegenTest.Header.ExternalCall

/-- The identifiers of the test programs, beside those of `ExternalCall`. -/
abbrev calleeId : Clight.Ident := .bit0 (.bit0 (.bit0 .one))
@[inherit_doc calleeId] abbrev allocId : Clight.Ident := .bit1 (.bit0 (.bit0 .one))
@[inherit_doc calleeId] abbrev allocateId : Clight.Ident := .bit0 (.bit1 (.bit0 .one))

/-! ## Level 3 over the dispatcher with `lean_apply_1` -/

/-- `lean_object *identity(lean_object *a) { return a; }`: a function of the callee type of
`lean_apply_1` at arity 1 (`ClosureApplicationRuntimeLayer.calleeFunctionType 1`). -/
def identityFunction : Clight.Function where
  returnType := ExternalCallTotal.objectType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(aId, ExternalCallTotal.objectType)]
  variables := []
  temporaries := []
  body := .return (some (.variable aId ExternalCallTotal.objectType))

/-- The program of `testFunction ExternalCallTotal.objectType`, the adapted `lean_is_scalar` and
`identityFunction`. -/
def applicationInput : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(isScalarId, .function (AdaptedHeader.isScalarFundef ExternalCallTotal.objectType)),
      (testId, .function (.internal (testFunction ExternalCallTotal.objectType))),
      (calleeId, .function (.internal identityFunction))]
  publicNames := []
  main := testId

/-- The checked program of `applicationInput`. -/
def applicationProgram : CheckedProgram where
  input := applicationInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

set_option maxRecDepth 8000 in
/-- On a tagged word, `testFunction` at `lean_object *` has an execution returning 1 at
`ClosureApplicationRuntimeLayer.extend applicationProgram (dispatcher applicationProgram)`:
`lean_is_scalar` by the `IsScalar` layer of the dispatcher (`DataRuntimeIncludes.lift`). The
statement is `Computes`: for every initial memory there exists a final memory preserving its
existing blocks such that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. -/
theorem testFunction_computes_application (word : UInt64) (odd : word % 2 = 1) :
    Computes applicationProgram
      (ClosureApplicationRuntimeLayer.extend applicationProgram (dispatcher applicationProgram))
      (testFunction ExternalCallTotal.objectType) [.long word] (.int (UInt32.ofNat 1)) := by
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue? [(aId, ExternalCallTotal.objectType)] [.long word]) (by decide)
    (fun _ member => by cases List.mem_singleton.mp member; exact .pointer _ _) rfl
    ⟨fun _ => rfl, trivial⟩ member_of_declaredParameterValue? fun _ => ?_
  exact .sequence (.external (externalFunction := AdaptedHeader.isScalar)
    ⟨by decide, .head _, by decide⟩ (fun _ => rfl)
    (fun memory => ⟨_, memory, .refl memory,
      ((dataRuntimeIncludes_dispatcher applicationProgram).lift
        (ClosureApplicationRuntimeLayer.Call applicationProgram
          (dispatcher applicationProgram))).isScalar.call (.tagged odd)⟩)
    (.next (.tail fun _ => rfl)))

set_option maxRecDepth 8000 in
/-- **The satisfiability instance of `totalCorrect_of_computes_applyCalleesCheck`**: every
premise holds for `testFunction` at `lean_object *` with `functions = [testId, calleeId]` (the
callee-typed `identityFunction` at `calleeId`, so `applyCalleesCheck` reads its membership) and
`allowed = [lean_is_scalar, lean_apply_1]`. -/
theorem testFunction_totalCorrect_application :
    TotalCorrect
      (clightSystem applicationProgram
        (ClosureApplicationRuntimeLayer.extend applicationProgram (dispatcher applicationProgram))
        (testFunction ExternalCallTotal.objectType))
      (clightCallInputs applicationProgram
        (ClosureApplicationRuntimeLayer.extend applicationProgram (dispatcher applicationProgram))
        fun a : {word : UInt64 // word % 2 = 1} => [.long a.1])
      (clightOutputs applicationProgram
        (ClosureApplicationRuntimeLayer.extend applicationProgram (dispatcher applicationProgram))
        (fun _ : Unit => .int (UInt32.ofNat 1)) fun _ _ _ => rfl)
      fun _ => () :=
  totalCorrect_of_computes_applyCalleesCheck (functions := [testId, calleeId])
    (allowed := [AdaptedHeader.isScalar,
      ClosureApplicationRuntimeLayer.applyOneExternal LP64ClightContext.context])
    (by decide) (by decide) (by decide)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨.inl (.inl (.inl (by simp [Runtime.GeneratedRuntime.Payload]))), .inr ⟨_, rfl⟩⟩)
    (by decide) (.head _) rfl (fun _ _ _ => rfl)
    fun a => testFunction_computes_application a.1 a.2

set_option maxRecDepth 8000 in
/-- `applyCalleesCheck` reads the membership of the callee-typed `identityFunction`: without
`calleeId` in `functions` it fails. -/
example : applyCalleesCheck applicationProgram [testId] = false := by decide

/-! ## The call of `lean_alloc_closure` from a set of states -/

/-- `uint32_t allocate(lean_object *a) { t = lean_alloc_closure(a, 2, 1); return 1; }`: the
closure of the function pointer `a` of arity 2 with one fixed argument, and the constant 1. -/
def allocateFunction : Clight.Function where
  returnType := RuntimeHeaderClight.uint32Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(aId, ExternalCallTotal.objectType)]
  variables := []
  temporaries := [(tId, ExternalCallTotal.objectType)]
  body := .sequence
    (.call (some tId)
      (.variable allocId (.function PartialApplicationHeaderClight.allocationParameters
        ExternalCallTotal.objectType Clight.defaultCallingConvention))
      [.variable aId ExternalCallTotal.objectType, .constInt 2 RuntimeHeaderClight.uint32Type,
        .constInt 1 RuntimeHeaderClight.uint32Type])
    (.return (some (.constInt 1 RuntimeHeaderClight.uint32Type)))

/-- The program of `allocateFunction` and the header declaration of `lean_alloc_closure`. -/
def allocateInput : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(allocId, .function (.external
        (ClosureRuntimeLayer.allocationExternal LP64ClightContext.context)
        PartialApplicationHeaderClight.allocationParameters ExternalCallTotal.objectType
        Clight.defaultCallingConvention)),
      (allocateId, .function (.internal allocateFunction))]
  publicNames := []
  main := allocateId

/-- The checked program of `allocateInput`. -/
def allocateProgram : CheckedProgram where
  input := allocateInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

set_option maxRecDepth 8000 in
/-- **The satisfiability instance of `CallsReturnFrom.allocation`.** At the dispatcher, the call of
`allocateFunction` on every word has an execution returning 1: after the entry, from the states with
the entry reader and temporaries, `lean_alloc_closure(a, 2, 1)` returns the fresh pointer of each
memory (`CallsReturnFrom.allocation`, the closure layer of the dispatcher by
`closureRuntimeIncludes_dispatcher`), and `return 1` returns 1 from every state after it. The
statement is `Computes`: for every initial memory there exists a final memory preserving its
existing blocks such that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. -/
theorem allocateFunction_computes (word : UInt64) :
    Computes allocateProgram (dispatcher allocateProgram) allocateFunction [.long word]
      (.int (UInt32.ofNat 1)) := by
  refine computes_of_callsReturnFrom
    (var := declaredParameterValue? [(aId, ExternalCallTotal.objectType)] [.long word]) (by decide)
    (fun _ member => by cases List.mem_singleton.mp member; exact .pointer _ _) rfl
    ⟨fun _ => rfl, trivial⟩ member_of_declaredParameterValue?
    fun {_ _ entryTemps _} _ => ⟨fun _ var temps => var = declaredParameterValue?
      [(aId, ExternalCallTotal.objectType)] [.long word] ∧ temps = entryTemps, ⟨rfl, rfl⟩, ?_⟩
  exact .sequence (CallsReturnFrom.allocation (S' := fun _ _ _ => True) (arity := 2) (numFixed := 1)
    (closureRuntimeIncludes_dispatcher allocateProgram) ⟨by decide, .head _, by decide⟩
    (by decide) (by decide) (by decide)
    (fun _ _ _ hS => by obtain ⟨rfl, rfl⟩ := hS; exact ⟨.long word, rfl, fun _ _ => trivial⟩)
    (.next (.tail fun _ _ _ _ => rfl)))

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms testFunction_computes_application testFunction_totalCorrect_application
  allocateFunction_computes

end LeanCodegenTest.Header.ApplicationTotal
