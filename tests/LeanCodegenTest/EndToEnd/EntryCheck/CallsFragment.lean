/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegenTest.EndToEnd.EntryCheck.Calls

/-!
# Instances of `EntryCheck.Calls`: more fuel, and the step from an `EntryCheck` certificate

Scope: the hand-built `breakSwitch` and the function `classify` of
`LeanCodegen.EndToEnd.Examples.Cases`, from `LeanCodegenTest.EndToEnd.EntryCheck.Calls`.

The fuel bounds the depth of the run: at the fuel `2` the run of `breakSwitch` at `1` gives `none`
(`breakSwitch_return_two`), and at the fuel `4096` it gives `1`, as at `64`
(`breakSwitch_return_more`, from `breakSwitch_return` by `Calls.callRun_mono`).
`classifyCertificate` is `classifyEntryCertificate.toCalls 4096`
(`classifyEntryCertificate_toCalls`), from the `EntryCheck` certificate of `classify` at the
`casesLine` fragment, and `Calls.check_of_entryCheck` turns its `EntryCheck.check` at `red`,
`green`, `5`, `7` (`classify_entryCheck`) and the run of `callRun` at its input
(`classifyEntry_callRun`) into `Calls.check` there (`classify_check_of_entryCheck`). The body of
`classify` is call-free (`classifyEntry_callFree`), so every value of `callRun` at that input and
those arguments, at every fuel, is `7` (`classifyEntry_callRun_eq`, by
`Calls.eq_of_callRun_of_entryCheck`), and `Calls.check_of_entryCheck_of_callFree` gives
`Calls.check` at the fuel `8192` from a value of `callRun` there (`classify_check_of_callFree`).

**No run assumed.** `Calls.progressCheck` holds at the input of
`classifyEntryCertificate` and `red`, `green`, `5`, `7` (`classifyEntry_progressCheck`, a
computation on the certificate, and so `classifyEntryCertificate.progressCheck`,
`classifyEntryCertificate_progressCheck`), so `Calls.callRun_of_fragment` gives the run of
`callRun` at the fuel `Calls.statementSize` of the body, with `7` (`classifyEntry_callRun_body`),
`Calls.check_of_check` gives `Calls.check` at
`classifyEntryCertificate.toCalls classifyEntryCertificate.fragmentFuel` from
`classify_entryCheck` and the progress check alone (`classify_check_of_check`), and
`Calls.check_sound_of_entryCheck` gives the run of the entry program to `7`
(`classify_runs_of_entryCheck`): no run of `callRun` is a premise. `flowCheck` refuses
`breakSwitch`, whose `switch` has no `default` (`breakSwitch_flowCheck`).
-/

namespace LeanCodegenTest.EndToEnd.EntryCheck.Calls

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.EntryPointClight
open LeanCodegen.EndToEnd
open LeanCodegen.EndToEnd.EntryCheck

/-- At the fuel `2` the run at `1` gives `none`: the `switch` and the sequence of the selected
case each take one unit, and the `return` has none left. -/
theorem breakSwitch_return_two :
    Calls.callRun (fun _ => none) CompositeEnvironment.empty 2 breakSwitch
      [scalarValue (.uint8 1)] = none := by
  decide +kernel

/-- More fuel gives the same run (`Calls.callRun_mono` at `breakSwitch_return`): at the fuel
`4096` the run at `1` gives `1`. -/
theorem breakSwitch_return_more :
    Calls.callRun (fun _ => none) CompositeEnvironment.empty 4096 breakSwitch
      [scalarValue (.uint8 1)] = some (scalarValue (.uint32 1)) :=
  Calls.callRun_mono (by decide) breakSwitch_return

/-! ## The certificate of an `EntryCheck` certificate -/

/-- The `EntryCheck` certificate of `classify`: its recording, the flags `false`, the index `0`
and the `casesLine` fragment. -/
noncomputable def classifyEntryCertificate : EntryCheck.Certificate :=
  ⟨LeanCodegen.EndToEnd.Examples.classify.codegen.record, false, false, 0, .fragment .casesLine⟩

/-- `classifyCertificate` is `classifyEntryCertificate.toCalls 4096`. -/
theorem classifyEntryCertificate_toCalls :
    classifyEntryCertificate.toCalls 4096 = classifyCertificate :=
  rfl

/-- The pipeline evaluates on the recording of `classifyEntryCertificate` and its checks pass. -/
theorem classifyEntry_input : classifyEntryCertificate.input?.isSome = true := by
  decide +kernel

/-- The pipeline input of `classifyEntryCertificate`. -/
noncomputable def classifyEntryInput : LeanCodegen.EndToEnd.Closing.Input :=
  classifyEntryCertificate.input?.get classifyEntry_input

/-- `EntryCheck.check` holds at `classify` (the `casesLine` fragment), the arguments `red`,
`green`, `5`, `7`, the result `7` and the word `7`. -/
theorem classify_entryCheck :
    EntryCheck.check LeanCodegen.EndToEnd.Examples.classify.codegen.input.program.input
      LeanCodegen.EndToEnd.Examples.classify.codegen.input.identifier
      (LP64ClightContext.sourceIdentifier "lean_codegen_entry")
      LeanCodegen.EndToEnd.Examples.classify.codegen.input.function
      [.uint8 0, .uint8 1, .uint32 5, .uint32 7] (.uint32 7) 7 classifyEntryCertificate =
        true := by
  decide +kernel

/-- `callRun` at the fuel `4096` gives `7` at the input of `classifyEntryCertificate` and the
arguments `red`, `green`, `5`, `7`. -/
theorem classifyEntry_callRun :
    Calls.callRun (Calls.loweredFunction classifyEntryInput.evaluation.lowered.definitions)
      classifyEntryInput.program.composites 4096 classifyEntryInput.function
      (([.uint8 0, .uint8 1, .uint32 5, .uint32 7] : List LeanCodegen.Runtime.Scalar).map
        scalarValue) = some (scalarValue (.uint32 7)) := by
  decide +kernel

/-- `Calls.check_of_entryCheck` at `classify`: `classify_entryCheck` and `classifyEntry_callRun`
give `Calls.check` at `classifyEntryCertificate.toCalls 4096`, the statement of
`classify_check`. -/
theorem classify_check_of_entryCheck :
    Calls.check LeanCodegen.EndToEnd.Examples.classify.codegen.input.program.input
      LeanCodegen.EndToEnd.Examples.classify.codegen.input.identifier
      (LP64ClightContext.sourceIdentifier "lean_codegen_entry")
      LeanCodegen.EndToEnd.Examples.classify.codegen.input.function
      [.uint8 0, .uint8 1, .uint32 5, .uint32 7] (.uint32 7) 7
      (classifyEntryCertificate.toCalls 4096) = true :=
  Calls.check_of_entryCheck (Option.some_get classifyEntry_input).symm classify_entryCheck
    classifyEntry_callRun

/-- The body of the function of `classifyEntryInput` has no `call` and no `builtin`. -/
theorem classifyEntry_callFree : classifyEntryInput.function.body.callFree = true := by
  decide +kernel

/-- `Calls.eq_of_callRun_of_entryCheck` at `classify`: every value that `callRun` gives, at every
fuel, at the input of `classifyEntryCertificate` and the arguments `red`, `green`, `5`, `7` is
`7`. -/
theorem classifyEntry_callRun_eq {fuel : Nat} {w : Value}
    (ran : Calls.callRun (Calls.loweredFunction classifyEntryInput.evaluation.lowered.definitions)
      classifyEntryInput.program.composites fuel classifyEntryInput.function
      (([.uint8 0, .uint8 1, .uint32 5, .uint32 7] : List LeanCodegen.Runtime.Scalar).map
        scalarValue) = some w) :
    w = scalarValue (.uint32 7) :=
  Calls.eq_of_callRun_of_entryCheck (Option.some_get classifyEntry_input).symm classify_entryCheck
    classifyEntry_callFree ran

/-- `Calls.check_of_entryCheck_of_callFree` at `classify`: `classify_entryCheck`,
`classifyEntry_callFree` and a value of `callRun` at the fuel `8192` (`Calls.callRun_mono` at
`classifyEntry_callRun`) give `Calls.check` at `classifyEntryCertificate.toCalls 8192`. -/
theorem classify_check_of_callFree :
    Calls.check LeanCodegen.EndToEnd.Examples.classify.codegen.input.program.input
      LeanCodegen.EndToEnd.Examples.classify.codegen.input.identifier
      (LP64ClightContext.sourceIdentifier "lean_codegen_entry")
      LeanCodegen.EndToEnd.Examples.classify.codegen.input.function
      [.uint8 0, .uint8 1, .uint32 5, .uint32 7] (.uint32 7) 7
      (classifyEntryCertificate.toCalls 8192) = true :=
  Calls.check_of_entryCheck_of_callFree (Option.some_get classifyEntry_input).symm
    classify_entryCheck classifyEntry_callFree
    (Option.isSome_iff_exists.2 ⟨_, Calls.callRun_mono (by decide) classifyEntry_callRun⟩)

/-! ## No run assumed: the progress check -/

/-- `Calls.progressCheck` holds at the input of `classifyEntryCertificate` and the arguments
`red`, `green`, `5`, `7`: the body is call-free, the function is entered on the arguments, and
`flowCheck` holds at the body with the fuel `statementSize` of the body. -/
theorem classifyEntry_progressCheck :
    Calls.progressCheck classifyEntryInput [.uint8 0, .uint8 1, .uint32 5, .uint32 7] = true := by
  decide +kernel

/-- `Calls.callRun_of_fragment` at `classify`: `classify_entryCheck` and
`classifyEntry_progressCheck` give the run of `callRun` at the fuel `statementSize` of the body,
with `7`; no run is a premise. -/
theorem classifyEntry_callRun_body :
    Calls.callRun (Calls.loweredFunction classifyEntryInput.evaluation.lowered.definitions)
      classifyEntryInput.program.composites
      (Calls.statementSize classifyEntryInput.function.body) classifyEntryInput.function
      (([.uint8 0, .uint8 1, .uint32 5, .uint32 7] : List LeanCodegen.Runtime.Scalar).map
        scalarValue) = some (scalarValue (.uint32 7)) :=
  Calls.callRun_of_fragment (Option.some_get classifyEntry_input).symm classify_entryCheck
    classifyEntry_progressCheck

/-- The progress check of `classifyEntryCertificate` holds at `red`, `green`, `5`, `7`. -/
theorem classifyEntryCertificate_progressCheck :
    classifyEntryCertificate.progressCheck [.uint8 0, .uint8 1, .uint32 5, .uint32 7] = true := by
  decide +kernel

/-- `Calls.check_of_check` at `classify`: `classify_entryCheck` and
`classifyEntryCertificate_progressCheck` give `Calls.check` at
`classifyEntryCertificate.toCalls classifyEntryCertificate.fragmentFuel`. -/
theorem classify_check_of_check :
    Calls.check LeanCodegen.EndToEnd.Examples.classify.codegen.input.program.input
      LeanCodegen.EndToEnd.Examples.classify.codegen.input.identifier
      (LP64ClightContext.sourceIdentifier "lean_codegen_entry")
      LeanCodegen.EndToEnd.Examples.classify.codegen.input.function
      [.uint8 0, .uint8 1, .uint32 5, .uint32 7] (.uint32 7) 7
      (classifyEntryCertificate.toCalls classifyEntryCertificate.fragmentFuel) = true :=
  Calls.check_of_check classify_entryCheck classifyEntryCertificate_progressCheck

/-- `Calls.check_sound_of_entryCheck` at `classify`: the entry program at `red`, `green`, `5`, `7`
runs to `7`, from `classify_entryCheck` and `classifyEntryCertificate_progressCheck`. -/
theorem classify_runs_of_entryCheck :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram
        LeanCodegen.EndToEnd.Examples.classify.codegen.input.program.input
        (LP64ClightContext.sourceIdentifier "lean_codegen_entry")
        (callEntry LeanCodegen.EndToEnd.Examples.classify.codegen.input.identifier
          (LP64ClightContext.freshIdentifier 0)
          LeanCodegen.EndToEnd.Examples.classify.codegen.input.function
          [.uint8 0, .uint8 1, .uint32 5, .uint32 7]) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state 7 :=
  Calls.check_sound_of_entryCheck classify_entryCheck classifyEntryCertificate_progressCheck

/-- `flowCheck` refuses `breakSwitch`: its `switch` has no `default`. -/
theorem breakSwitch_flowCheck :
    Calls.flowCheck breakSwitch 64 [] breakSwitch.parameters breakSwitch.body [] = false := by
  decide +kernel

/-- The closure check holds at the input of `classifyEntryCertificate` (a call-free body: its
closure is `classify` alone). -/
theorem classifyEntry_closedCheck : Calls.closedCheck classifyEntryInput = true := by
  decide +kernel

/-- `Calls.check_of_entryCheck_of_closedCheck` at `classify`: `classify_entryCheck`,
`classifyEntry_closedCheck` and a value of `callRun` at the fuel `8192` (`Calls.callRun_mono` at
`classifyEntry_callRun`) give `Calls.check` at `classifyEntryCertificate.toCalls 8192`, so the
four premises hold together. -/
theorem classify_check_of_closedCheck :
    Calls.check LeanCodegen.EndToEnd.Examples.classify.codegen.input.program.input
      LeanCodegen.EndToEnd.Examples.classify.codegen.input.identifier
      (LP64ClightContext.sourceIdentifier "lean_codegen_entry")
      LeanCodegen.EndToEnd.Examples.classify.codegen.input.function
      [.uint8 0, .uint8 1, .uint32 5, .uint32 7] (.uint32 7) 7
      (classifyEntryCertificate.toCalls 8192) = true :=
  Calls.check_of_entryCheck_of_closedCheck (Option.some_get classifyEntry_input).symm
    classify_entryCheck classifyEntry_closedCheck
    (Option.isSome_iff_exists.2 ⟨_, Calls.callRun_mono (by decide) classifyEntry_callRun⟩)

/-- The progress check with calls holds at the input of `classifyEntryCertificate` and `red`,
`green`, `5`, `7` (a call-free body: its closure is `classify` alone). -/
theorem classifyEntry_progressCheckCalls :
    Calls.progressCheckCalls classifyEntryInput [.uint8 0, .uint8 1, .uint32 5, .uint32 7] =
      true := by
  decide +kernel

/-- `Calls.check_of_entryCheck_of_progressCheckCalls` at `classify`: `classify_entryCheck`,
`classifyEntry_closedCheck` and `classifyEntry_progressCheckCalls` give `Calls.check` at
`classifyEntryCertificate.toCalls fuel` at some fuel, with no run of `callRun` evaluated. -/
theorem classify_check_of_progressCheckCalls :
    ∃ fuel, Calls.check LeanCodegen.EndToEnd.Examples.classify.codegen.input.program.input
      LeanCodegen.EndToEnd.Examples.classify.codegen.input.identifier
      (LP64ClightContext.sourceIdentifier "lean_codegen_entry")
      LeanCodegen.EndToEnd.Examples.classify.codegen.input.function
      [.uint8 0, .uint8 1, .uint32 5, .uint32 7] (.uint32 7) 7
      (classifyEntryCertificate.toCalls fuel) = true :=
  Calls.check_of_entryCheck_of_progressCheckCalls (Option.some_get classifyEntry_input).symm
    classify_entryCheck classifyEntry_closedCheck classifyEntry_progressCheckCalls

/-- `Calls.check_sound_of_progressCheckCalls` at `classify`: the entry program at `red`, `green`,
`5`, `7` runs to `7`, from `classify_entryCheck`, `classifyEntry_closedCheck` and
`classifyEntry_progressCheckCalls`. -/
theorem classify_runs_of_progressCheckCalls :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram
        LeanCodegen.EndToEnd.Examples.classify.codegen.input.program.input
        (LP64ClightContext.sourceIdentifier "lean_codegen_entry")
        (callEntry LeanCodegen.EndToEnd.Examples.classify.codegen.input.identifier
          (LP64ClightContext.freshIdentifier 0)
          LeanCodegen.EndToEnd.Examples.classify.codegen.input.function
          [.uint8 0, .uint8 1, .uint32 5, .uint32 7]) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state 7 :=
  Calls.check_sound_of_progressCheckCalls (Option.some_get classifyEntry_input).symm
    classify_entryCheck classifyEntry_closedCheck classifyEntry_progressCheckCalls

end LeanCodegenTest.EndToEnd.EntryCheck.Calls

/-! ## The fragment-route forms (frozen copies)

The library proves the facts of `EntryCheck.check` at either route of its certificate from the
return that `EntryCheck.of_check` gives (`Calls.eq_of_callRun_of_returns`,
`Calls.callRun_of_returns`, and `Calls.eq_of_callRun_of_closedCheck`, stated at the return), so the
forms over `EntryCheck.inputCheckAt` at a closed fragment have no user in the library. They are
kept here at their base statements, under their full names in a separate namespace, each from the
return that `EntryCheck.of_inputCheckAt` gives, and the audit names them. -/

namespace LeanCodegen.EndToEnd.EntryCheck.Calls

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.ClightSemantics
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.EmitC.EntryPointClight

/-- **`EntryCheck.inputCheckAt` and the run give `inputCheckAt`** (the base statement of
`Calls.inputCheckAt_of_entryInputCheckAt`): the member, entry-name, parameter-type and word checks
are those of `EntryCheck.inputCheckAt`. -/
theorem _root_.LeanCodegenTest.FragmentBase.LeanCodegen.EndToEnd.EntryCheck.Calls.inputCheckAt_of_entryInputCheckAt
    {entry : Clight.Ident}
    {arguments : List LeanCodegen.Runtime.Scalar} {result : LeanCodegen.Runtime.Scalar}
    {word : UInt32} {fuel : Nat} {certificate : EntryCheck.InputCertificate}
    (checked : EntryCheck.inputCheckAt entry arguments result word certificate = true)
    (ran : callRun (loweredFunction certificate.input.evaluation.lowered.definitions)
      certificate.input.program.composites fuel certificate.input.function
        (arguments.map scalarValue) = some (scalarValue result)) :
    inputCheckAt entry arguments result word fuel certificate.input = true := by
  simp only [EntryCheck.inputCheckAt, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, member⟩, fresh⟩, parameterTypes⟩, wordChecked⟩ := checked
  simp only [inputCheckAt, Bool.and_eq_true, member, fresh, parameterTypes, wordChecked, ran,
    decide_true, and_self]

/-- **One value at a call-free body** (the base statement of
`Calls.eq_of_callRun_of_entryInputCheckAt`): `eq_of_callRun_of_returns` at the return that
`EntryCheck.of_inputCheckAt` gives. -/
theorem _root_.LeanCodegenTest.FragmentBase.LeanCodegen.EndToEnd.EntryCheck.Calls.eq_of_callRun_of_entryInputCheckAt
    {entry : Clight.Ident}
    {arguments : List LeanCodegen.Runtime.Scalar} {result : LeanCodegen.Runtime.Scalar}
    {word : UInt32} {fuel : Nat} {certificate : EntryCheck.InputCertificate} {w : Value}
    (checked : EntryCheck.inputCheckAt entry arguments result word certificate = true)
    (callFree : certificate.input.function.body.callFree = true)
    (ran : callRun (loweredFunction certificate.input.evaluation.lowered.definitions)
      certificate.input.program.composites fuel certificate.input.function
        (arguments.map scalarValue) = some w) :
    w = scalarValue result :=
  eq_of_callRun_of_returns (EntryCheck.of_inputCheckAt checked).1 callFree ran

/-- **The run at the fuel of the body, from `EntryCheck.inputCheckAt`** (the base statement of
`Calls.callRun_of_entryInputCheckAt`): `callRun_of_returns` at the return that
`EntryCheck.of_inputCheckAt` gives. -/
theorem _root_.LeanCodegenTest.FragmentBase.LeanCodegen.EndToEnd.EntryCheck.Calls.callRun_of_entryInputCheckAt
    {entry : Clight.Ident}
    {arguments : List LeanCodegen.Runtime.Scalar} {result : LeanCodegen.Runtime.Scalar}
    {word : UInt32} {certificate : EntryCheck.InputCertificate}
    (checked : EntryCheck.inputCheckAt entry arguments result word certificate = true)
    (progressed : progressCheck certificate.input arguments = true) :
    callRun (loweredFunction certificate.input.evaluation.lowered.definitions)
      certificate.input.program.composites (statementSize certificate.input.function.body)
      certificate.input.function (arguments.map scalarValue) = some (scalarValue result) :=
  callRun_of_returns (EntryCheck.of_inputCheckAt checked).1 progressed

/-- **One value at a body with calls, from `EntryCheck.inputCheckAt`** (the base statement of
`Calls.eq_of_callRun_of_closedCheck`, which the library states at the return
`Returns`): at `Runtime.Interface.empty` the call `Computes` `w`
(`callRun_sound`) and returns `result` (`EntryCheck.of_inputCheckAt`), and
`eq_of_computes_of_closedCheck`. -/
theorem _root_.LeanCodegenTest.FragmentBase.LeanCodegen.EndToEnd.EntryCheck.Calls.eq_of_callRun_of_closedCheck
    {entry : Clight.Ident}
    {arguments : List LeanCodegen.Runtime.Scalar} {result : LeanCodegen.Runtime.Scalar}
    {word : UInt32} {fuel : Nat} {certificate : EntryCheck.InputCertificate} {w : Value}
    (checked : EntryCheck.inputCheckAt entry arguments result word certificate = true)
    (closed : closedCheck certificate.input = true)
    (ran : callRun (loweredFunction certificate.input.evaluation.lowered.definitions)
      certificate.input.program.composites fuel certificate.input.function
        (arguments.map scalarValue) = some w) :
    w = scalarValue result :=
  eq_of_computes_of_closedCheck closed
    (callRun_sound (runtime := Runtime.Interface.empty)
      (fun found => certificate.input.lowered_function_mem (lookup_of_loweredFunction found))
      (Program.Certificate.definitionNamesNodup certificate.input.programCertificate) ran)
    (returns_iff_forall_returnsAt.1 (EntryCheck.of_inputCheckAt checked).1
      Runtime.Interface.empty)

/-- The call of the function of a certificate on `arguments` returns `result` when
`EntryCheck.inputCheckAt` holds (the base statement of `Calls.returns_of_inputCheckAt`):
`EntryCheck.of_inputCheckAt`. -/
theorem _root_.LeanCodegenTest.FragmentBase.LeanCodegen.EndToEnd.EntryCheck.Calls.returns_of_inputCheckAt
    {entry : Clight.Ident}
    {arguments : List LeanCodegen.Runtime.Scalar} {result : LeanCodegen.Runtime.Scalar}
    {word : UInt32} {certificate : EntryCheck.InputCertificate}
    (checked : EntryCheck.inputCheckAt entry arguments result word certificate = true) :
    Returns certificate.input.program certificate.input.function arguments result :=
  (EntryCheck.of_inputCheckAt checked).1

end LeanCodegen.EndToEnd.EntryCheck.Calls
