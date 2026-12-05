/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegenTest.Header.ExternalCall
import LeanCodegen.Tactic.Header.ClaimCalls
import LeanCodegen.Source.Claim.Object
import LeanCodegen.EndToEnd.Runtime.CalledExternals
import LeanCodegen.EndToEnd.Dispatcher
import LeanCodegen.Tactic.Header.ClaimDispatcher

/-!
# Level 3 for a body that calls the adapted `lean_is_scalar`

Scope: `Tactic.Header.totalCorrect_of_computes_externalCallsClosed`
(LeanCodegen/Tactic/Header/ClaimCalls.lean): level 3 with external calls.

* `calledExternals_testProgram`: the only external function that `testFunction` calls in
  `testProgram` is the adapted `lean_is_scalar`.
* `testFunction_totalCorrect`: at the runtime `IsScalarRuntimeLayer.extend Interface.empty`,
  every execution of `testFunction` at `uint64_t` from a call on an odd word ends, with the
  `uint8_t` 1: `totalCorrect_of_computes_externalCallsClosed` over the closure under calls of
  `externalCallsClosed_of_callsClosedCheck`, the functional `lean_is_scalar`
  (`isScalar_externalsFunctional`) and `testFunction_computes`. This is the satisfiability
  instance of the premises `closed` and `functional`, with an external call on every run.
* `testFunction_totalCorrect_dispatcher`, `releaseFunction_totalCorrect_dispatcher`: every
  premise of `Tactic.Header.totalCorrect_of_computes_calledExternalsCheck` holds
  at the dispatcher, with `allowed = [lean_is_scalar]` and, for the body
  `t = lean_is_scalar(a); lean_dec(a); return t`, with `allowed = [lean_is_scalar, lean_dec]`.
* `totalCorrect_of_computes_calledExternalsCheck_restricted`:
  `totalCorrect_of_computes_calledExternalsCheck` with its premise `allowedFunctional` restricted
  to the payloads of the generated runtime and the release calls (no big-number function of
  `lean.h`), proved from it.
-/

namespace LeanCodegenTest.Header.ExternalCallTotal

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.Source.Claim
open LeanCodegen.Tactic.Header
open LeanCodegenTest.Header.ExternalCall

/-- The only external function that `testFunction` calls in `testProgram` is the adapted
`lean_is_scalar`. -/
theorem calledExternals_testProgram {external : Clight.ExternalFunction}
    (called : CalledExternals (testProgram ScalarClight.uint64Type) [testId] external) :
    external = AdaptedHeader.isScalar := by
  obtain ⟨identifier, member, argumentTypes, resultType, convention, lookup⟩ := called
  rw [show calleesOf (testProgram ScalarClight.uint64Type) [testId] = [isScalarId] from rfl,
    List.mem_singleton] at member
  subst member
  rw [show (testProgram ScalarClight.uint64Type).input.definitions.lookup isScalarId =
    some (.function (AdaptedHeader.isScalarFundef ScalarClight.uint64Type)) from rfl] at lookup
  simp only [AdaptedHeader.isScalarFundef, Option.some.injEq, Clight.GlobDef.function.injEq,
    Clight.Fundef.external.injEq] at lookup
  exact lookup.1.symm

/-- **The satisfiability instance of `totalCorrect_of_computes_externalCallsClosed`.** At the
runtime `IsScalarRuntimeLayer.extend Interface.empty`, every execution of `testFunction` at
`uint64_t` from a call on an odd word, with a call continuation, from every memory, ends, and
every outcome at which it ends is the `uint8_t` 1. -/
theorem testFunction_totalCorrect :
    TotalCorrect
      (clightSystem (testProgram ScalarClight.uint64Type) (IsScalarRuntimeLayer.extend .empty)
        (testFunction ScalarClight.uint64Type))
      (clightCallInputs (testProgram ScalarClight.uint64Type)
        (IsScalarRuntimeLayer.extend .empty) fun a : {word : UInt64 // word % 2 = 1} =>
          [.long a.1])
      (clightOutputs (testProgram ScalarClight.uint64Type) (IsScalarRuntimeLayer.extend .empty)
        (fun _ : Unit => .int (UInt32.ofNat 1)) fun _ _ _ => rfl)
      fun _ => () :=
  totalCorrect_of_computes_externalCallsClosed
    (externalCallsClosed_of_callsClosedCheck (functions := [testId]) (by decide) (by decide))
    (fun called h h' =>
      isScalar_externalsFunctional (fun h => h) (calledExternals_testProgram called) h h')
    ⟨testId, .head _, rfl⟩ (fun _ _ _ => rfl) fun a => testFunction_computes .empty a.1 a.2

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms calledExternals_testProgram testFunction_totalCorrect

/-! ## Level 3 at the dispatcher from the Boolean checks

`Tactic.Header.totalCorrect_of_computes_calledExternalsCheck`
(LeanCodegen/Tactic/Header/ClaimDispatcher.lean): its premises
hold with `allowed = [lean_is_scalar]` (`testFunction_totalCorrect_dispatcher`) and with
`allowed = [lean_is_scalar, lean_dec]`, `lean_dec` by `ReleaseExternal`
(`releaseFunction_totalCorrect_dispatcher`, a body that calls `lean_dec` on every run). -/

section Dispatcher

open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EndToEnd
open LeanCodegen.Runtime.Header.Inline

/-- The body that calls the adapted `lean_is_scalar` at the dispatcher of its program. -/
theorem testFunction_computes_dispatcher (word : UInt64) (odd : word % 2 = 1) :
    Computes (testProgram ScalarClight.uint64Type)
      (dispatcher (testProgram ScalarClight.uint64Type))
      (testFunction ScalarClight.uint64Type) [.long word] (.int (UInt32.ofNat 1)) := by
  refine computes_of_callsReturn (by decide) (byValueType_of_all rfl) rfl
    ⟨fun _ => rfl, trivial⟩ fun _ => ?_
  exact .sequence (.external (externalFunction := AdaptedHeader.isScalar)
    ⟨by decide, .head _, by decide⟩ (fun _ => rfl)
    (fun memory => ⟨_, memory, .refl memory,
      (dataRuntimeIncludes_dispatcher _).isScalar.call (.tagged odd)⟩)
    (.next (.tail fun _ => rfl)))

/-- **The satisfiability instance of `totalCorrect_of_computes_calledExternalsCheck`**: every
premise holds for `testFunction` at `uint64_t` with `allowed = [lean_is_scalar]`. -/
theorem testFunction_totalCorrect_dispatcher :
    TotalCorrect
      (clightSystem (testProgram ScalarClight.uint64Type)
        (dispatcher (testProgram ScalarClight.uint64Type)) (testFunction ScalarClight.uint64Type))
      (clightCallInputs (testProgram ScalarClight.uint64Type)
        (dispatcher (testProgram ScalarClight.uint64Type))
        fun a : {word : UInt64 // word % 2 = 1} => [.long a.1])
      (clightOutputs (testProgram ScalarClight.uint64Type)
        (dispatcher (testProgram ScalarClight.uint64Type))
        (fun _ : Unit => .int (UInt32.ofNat 1)) fun _ _ _ => rfl)
      fun _ => () :=
  totalCorrect_of_computes_calledExternalsCheck (functions := [testId])
    (allowed := [AdaptedHeader.isScalar]) (by decide) (by decide) (by decide)
    (by
      simp only [List.mem_singleton, forall_eq]
      exact .inl (by simp [Runtime.GeneratedRuntime.Payload]))
    (.head _) rfl (fun _ _ _ => rfl) fun a => testFunction_computes_dispatcher a.1 a.2

/-- The identifiers of `lean_dec` and of the test body, beside those of `ExternalCall`. -/
abbrev decId : Clight.Ident := .bit1 (.bit1 .one)
@[inherit_doc decId] abbrev releaseId : Clight.Ident := .bit0 (.bit1 .one)

/-- `lean_object *` of the LP64 context, the parameter type of `lean_dec`. -/
abbrev objectType : Clight.CType := RuntimeHeaderClight.objectPointerType LP64ClightContext.context

/-- `lean_dec` of the LP64 context. -/
abbrev decExternal : Clight.ExternalFunction :=
  RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_dec"

/-- `uint8_t test_release(lean_object *a) { _t = lean_is_scalar(a); lean_dec(a); return _t; }`. -/
def releaseFunction : Clight.Function where
  returnType := AdaptedHeader.uint8Type
  callingConvention := Clight.defaultCallingConvention
  parameters := [(aId, objectType)]
  variables := []
  temporaries := [(tId, AdaptedHeader.uint8Type)]
  body := .sequence
    (.call (some tId)
      (.variable isScalarId
        (.function [objectType] AdaptedHeader.uint8Type Clight.defaultCallingConvention))
      [.variable aId objectType])
    (.sequence
      (.call none
        (.variable decId (.function [objectType] .void Clight.defaultCallingConvention))
        [.variable aId objectType])
      (.return (some (.tempVariable tId AdaptedHeader.uint8Type))))

/-- The program of `releaseFunction`, `lean_dec` and the adapted `lean_is_scalar`. -/
def releaseInput : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(decId, .function (.external decExternal [objectType] .void Clight.defaultCallingConvention)),
      (isScalarId, .function (AdaptedHeader.isScalarFundef objectType)),
      (releaseId, .function (.internal releaseFunction))]
  publicNames := []
  main := releaseId

/-- The checked program of `releaseInput`. -/
def releaseProgram : CheckedProgram where
  input := releaseInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

set_option maxRecDepth 8000 in
/-- On a tagged word, `releaseFunction` has an execution returning 1 at the dispatcher:
`lean_is_scalar` by the `IsScalar` layer, `lean_dec` by `RefCountRuntimeLayer.Call.taggedDec`. The
statement is `Computes`: for every initial memory there exists a final memory preserving its
existing blocks such that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. -/
theorem releaseFunction_computes_dispatcher (word : UInt64) (odd : word % 2 = 1) :
    Computes releaseProgram (dispatcher releaseProgram) releaseFunction [.long word]
      (.int (UInt32.ofNat 1)) := by
  refine computes_of_callsReturn_reader (var := declaredParameterValue? [(aId, objectType)]
      [.long word]) (by decide)
    (fun _ member => by cases List.mem_singleton.mp member; exact .pointer _ _) rfl
    ⟨fun _ => rfl, trivial⟩ member_of_declaredParameterValue? fun _ => ?_
  exact .sequence (.external (externalFunction := AdaptedHeader.isScalar)
    ⟨by decide, .tail _ (.head _), by decide⟩ (fun _ => rfl)
    (fun memory => ⟨_, memory, .refl memory,
      (dataRuntimeIncludes_dispatcher _).isScalar.call (.tagged odd)⟩)
    (.next (.sequence (.external (externalFunction := decExternal)
      ⟨by decide, .head _, by decide⟩ (fun _ => rfl)
      (fun memory => ⟨_, memory, .refl memory,
        (dataRuntimeIncludes_dispatcher _).refCount.call (.taggedDec odd)⟩)
      (.next (.tail fun _ => rfl))))))

set_option maxRecDepth 8000 in
/-- **The satisfiability instance of the release disjunct**: every premise of
`totalCorrect_of_computes_calledExternalsCheck` holds for `releaseFunction` with
`allowed = [lean_is_scalar, lean_dec]`, `lean_dec` by `ReleaseExternal`. -/
theorem releaseFunction_totalCorrect_dispatcher :
    TotalCorrect
      (clightSystem releaseProgram (dispatcher releaseProgram) releaseFunction)
      (clightCallInputs releaseProgram (dispatcher releaseProgram)
        fun a : {word : UInt64 // word % 2 = 1} => [.long a.1])
      (clightOutputs releaseProgram (dispatcher releaseProgram)
        (fun _ : Unit => .int (UInt32.ofNat 1)) fun _ _ _ => rfl)
      fun _ => () :=
  totalCorrect_of_computes_calledExternalsCheck (functions := [releaseId])
    (allowed := [AdaptedHeader.isScalar, decExternal]) (by decide) (by decide) (by decide)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨.inl (by simp [Runtime.GeneratedRuntime.Payload]), .inr (.inl (.inl rfl))⟩)
    (.head _) rfl (fun _ _ _ => rfl)
    fun a => releaseFunction_computes_dispatcher a.1 a.2

/-- **`totalCorrect_of_computes_calledExternalsCheck` with each member of `allowed` a payload of
the generated runtime or a release call**, as a corollary of
`totalCorrect_of_computes_calledExternalsCheck`, whose premise `allowedFunctional` also takes a
big-number function of `lean.h` (`EndToEnd.BignumExternal`). -/
theorem totalCorrect_of_computes_calledExternalsCheck_restricted {A B : Type} {program : CheckedProgram}
    {functions : List Clight.Ident} {allowed : List Clight.ExternalFunction}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (closedCheck : callsClosedCheck program functions = true)
    (externalsCheck : calledExternalsCheck program functions allowed = true)
    (allowedFunctional : ∀ external ∈ allowed,
      Runtime.GeneratedRuntime.Payload external ∨ ReleaseExternal external)
    {identifier : Clight.Ident} (member : identifier ∈ functions) {function : Clight.Function}
    (lookup : program.input.definitions.lookup identifier = some (.function (.internal function)))
    {args : A → List Concrete.Value} {out : B → Concrete.Value}
    (inj : ∀ b b', out b = out b' → b = b') {f : A → B}
    (h : ∀ a, Computes program (dispatcher program) function (args a) (out (f a))) :
    TotalCorrect (clightSystem program (dispatcher program) function)
      (clightCallInputs program (dispatcher program) args)
      (clightOutputs program (dispatcher program) out inj) f :=
  totalCorrect_of_computes_calledExternalsCheck namesNodup closedCheck externalsCheck
    (fun external mem => (allowedFunctional external mem).imp_right Or.inl) member lookup inj h

end Dispatcher

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms testFunction_computes_dispatcher testFunction_totalCorrect_dispatcher
  releaseFunction_computes_dispatcher releaseFunction_totalCorrect_dispatcher
  totalCorrect_of_computes_calledExternalsCheck_restricted

end LeanCodegenTest.Header.ExternalCallTotal
