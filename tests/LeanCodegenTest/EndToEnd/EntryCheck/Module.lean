/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.EndToEnd.EntryCheck
import LeanCodegenTest.Codegen.Calls

/-!
# `EntryCheck.check` at a body with calls: the module route at `nextTwice`

`nextTwice` (`LeanCodegenTest.Codegen.Calls`) calls `next` twice, so no closed fragment accepts
its body. Its certificate takes the module route (`EntryCheck.Route.module`): the plain data
`nextTwiceModule` holds the indices of `nextTwice` (1) and `next` (0) in the evaluation of
`nextTwice`, each with the witness of the body validator that `body_ready?` finds (the call
target 1 of the call table `EntryCheck.moduleTargets`, which is `next`, twice; a `cases` with
three value alternatives), and the fuel 4 of the readback.

* `nextTwice_check`: `EntryCheck.check` holds at the certifier's program input, identifier and
  function of `nextTwice`, the bridge's entry `lean_codegen_entry`, the shade `s`, the result
  `nextTwice s` and the word of its index, for every shade (one kernel evaluation each).
* `nextTwice_runs`: `EntryCheck.check_sound` at `nextTwice_check`: every checked program whose
  input is that of `nextTwice` with the entry that calls `nextTwice`'s function on `s` runs at
  every runtime interface from every initial state to a final state with the index of
  `nextTwice s` as its result. No premise about a runtime interface: the readiness of the
  callees (`ReadyCallee` at every runtime interface) is decided by `Calls.calleesCheck` inside
  `EntryCheck.moduleCheck`.
* `nextTwice_check_wrongResult` and `nextTwice_check_fragment`: the check rejects the result
  `red` at `red` (`nextTwice red` is `blue`), and the certificate of the straight-line fragment
  at `nextTwice` (a body with calls).

`addOne` (`x + 1` at `UInt32`) calls the `lean.h` function `UInt32.add` (`lean_uint32_add`, whose
table body the lowered file defines) and no function of its module. Its certificate takes the
module route with the link `UInt32.add`: the plain data `addOneModule` holds the index
0 of `addOne` with the witness of its body (the literal `1`, then the call target 0 of
`EntryCheck.moduleTargets`, which is the link `UInt32.add`), the fuel `callsFuel` of certify's
module form and the link.

* `addOne_moduleCheck`: `EntryCheck.check` holds at the certifier's program input, identifier and
  function of `addOne`, the bridge's entry, the argument `3`, the result `4` and the word `4` (one
  kernel evaluation: one example; `EntryCheck.check_sound` covers every certificate that the check
  accepts).
* `addOne_moduleRuns`: `EntryCheck.check_sound` at `addOne_moduleCheck`: every checked program
  whose input is that of `addOne` with the entry that calls `addOne`'s function on `3` runs at
  every runtime interface from every initial state to a final state with the result `4`.
* `addOne_moduleCheck_wrongResult` and `addOne_moduleCheck_noLink`: the check rejects the result
  `5` at `3`, and the module certificate of `addOne` without the link (its witness's call target
  0 is then `addOne` itself).
-/

namespace LeanCodegenTest.EndToEnd.EntryCheck.Module

open LeanCodegen LeanCodegen.EndToEnd LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime LeanCodegen.EmitC LeanCodegen.EmitC.EntryPointClight
open LeanCodegenTest.Codegen.Calls

/-- The module certificate of `nextTwice`, plain data: `nextTwice` at the index 1 of its
evaluation, which calls the call target 1 (`next`) twice, and `next` at the index 0, a `cases`
on its argument with three value alternatives; the readback fuel 4; no link. -/
abbrev nextTwiceModule : EntryCheck.ModuleCertificate :=
  ⟨[(1, .call 1 (.call 1 .leaf)), (0, .cases [.value .leaf, .value .leaf, .value .leaf])], 4, []⟩

/-- The certificate of `nextTwice`, plain data: its recording, no inlined closure, not filtered,
the index 1 and the module route. -/
noncomputable abbrev nextTwiceCertificate : EntryCheck.Certificate :=
  ⟨nextTwice.codegen.record, false, false, 1, .module nextTwiceModule⟩

/-- **`EntryCheck.check` accepts `nextTwice` by the module route** at every shade `s`, the result
`nextTwice s` and the word of its index (one kernel evaluation per shade). -/
theorem nextTwice_check (s : Shade) :
    EntryCheck.check nextTwice.codegen.input.program.input nextTwice.codegen.input.identifier
      (LP64ClightContext.sourceIdentifier "lean_codegen_entry") nextTwice.codegen.input.function
      [.uint8 s.ctorIdx.toUInt8] (.uint8 (nextTwice s).ctorIdx.toUInt8)
      (nextTwice s).ctorIdx.toUInt8.toUInt32 nextTwiceCertificate = true := by
  cases s <;> decide +kernel

/-- **The entry run of `nextTwice` at every runtime interface, from `EntryCheck.check`**
(`EntryCheck.check_sound` at `nextTwice_check`). -/
theorem nextTwice_runs (s : Shade) :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram nextTwice.codegen.input.program.input
        (LP64ClightContext.sourceIdentifier "lean_codegen_entry")
        (callEntry nextTwice.codegen.input.identifier (LP64ClightContext.freshIdentifier 0)
          nextTwice.codegen.input.function [.uint8 s.ctorIdx.toUInt8]) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state (nextTwice s).ctorIdx.toUInt8.toUInt32 :=
  EntryCheck.check_sound (nextTwice_check s)

/-- The check rejects the result `red` (index 0) at `red`: `nextTwice red` is `blue`. -/
theorem nextTwice_check_wrongResult :
    EntryCheck.check nextTwice.codegen.input.program.input nextTwice.codegen.input.identifier
      (LP64ClightContext.sourceIdentifier "lean_codegen_entry") nextTwice.codegen.input.function
      [.uint8 0] (.uint8 0) 0 nextTwiceCertificate = false := by
  decide +kernel

/-- The check rejects the certificate of the straight-line fragment at `nextTwice`, whose body
calls `next`. -/
theorem nextTwice_check_fragment :
    EntryCheck.check nextTwice.codegen.input.program.input nextTwice.codegen.input.identifier
      (LP64ClightContext.sourceIdentifier "lean_codegen_entry") nextTwice.codegen.input.function
      [.uint8 0] (.uint8 2) 2 ⟨nextTwice.codegen.record, false, false, 1, .fragment .straightLine⟩ =
        false := by
  decide +kernel

/-- The module certificate of `addOne`, plain data: `addOne` at the index 0 of its evaluation,
whose body binds the literal `1` and calls the call target 0 (the link `UInt32.add`,
`lean_uint32_add` of `lean.h`); the readback fuel 4096 (`Certificate.callsFuel`); the link
`UInt32.add`. -/
abbrev addOneModule : EntryCheck.ModuleCertificate :=
  ⟨[(0, .value (.call 0 .leaf))], 4096, [`UInt32.add]⟩

/-- The certificate of `addOne` at the module route, plain data: its recording, no inlined
closure, not filtered, the index 0 and the module route with `addOneModule`. -/
noncomputable abbrev addOneModuleCertificate : EntryCheck.Certificate :=
  ⟨addOne.codegen.record, false, false, 0, .module addOneModule⟩

/-- **`EntryCheck.check` accepts `addOne` by the module route with the link `UInt32.add`** at the
argument `3`, the result `4` and the word `4` (one kernel evaluation). -/
theorem addOne_moduleCheck :
    EntryCheck.check addOne.codegen.input.program.input addOne.codegen.input.identifier
      (LP64ClightContext.sourceIdentifier "lean_codegen_entry") addOne.codegen.input.function
      [.uint32 3] (.uint32 4) 4 addOneModuleCertificate = true := by
  decide +kernel

/-- **The entry run of `addOne` at every runtime interface by the module route**
(`EntryCheck.check_sound` at `addOne_moduleCheck`). -/
theorem addOne_moduleRuns :
    ∀ program : CheckedProgram,
      program.input = zeroParameterProgram addOne.codegen.input.program.input
        (LP64ClightContext.sourceIdentifier "lean_codegen_entry")
        (callEntry addOne.codegen.input.identifier (LP64ClightContext.freshIdentifier 0)
          addOne.codegen.input.function [.uint32 3]) →
      ∀ (runtime : Concrete.Runtime.Interface)
        (state : ClightSemantics.State (clightModel program runtime)),
        ClightSemantics.InitialState (clightModel program runtime) program.input state →
        RunsToFinal program runtime state 4 :=
  EntryCheck.check_sound addOne_moduleCheck

/-- The check rejects the result `5` (and the word `5`) at `3` by the module route. -/
theorem addOne_moduleCheck_wrongResult :
    EntryCheck.check addOne.codegen.input.program.input addOne.codegen.input.identifier
      (LP64ClightContext.sourceIdentifier "lean_codegen_entry") addOne.codegen.input.function
      [.uint32 3] (.uint32 5) 5 addOneModuleCertificate = false := by
  decide +kernel

/-- The check rejects the module certificate of `addOne` without the link `UInt32.add`: the call
target 0 of the witness is then `addOne` itself, not the called `UInt32.add`. -/
theorem addOne_moduleCheck_noLink :
    EntryCheck.check addOne.codegen.input.program.input addOne.codegen.input.identifier
      (LP64ClightContext.sourceIdentifier "lean_codegen_entry") addOne.codegen.input.function
      [.uint32 3] (.uint32 4) 4
      ⟨addOne.codegen.record, false, false, 0, .module ⟨[(0, .value (.call 0 .leaf))], 4096, []⟩⟩ =
        false := by
  decide +kernel

end LeanCodegenTest.EndToEnd.EntryCheck.Module
