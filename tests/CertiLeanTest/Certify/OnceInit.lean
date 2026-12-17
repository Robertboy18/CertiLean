/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.OnceCold
import CertiLean.EndToEnd.Closing.OnceInitial
import CertiLean.EndToEnd.Closing.OnceInitRuns
import CertiLean.Runtime.Header.Inline.CallSite
import CertiLean.Simulation.Concrete.Call.Header
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Header.Basic
import CertiLean.Tactic.Kernel
import CertiLean.Tactic.Axioms

/-!
# The cold claim of a real closed term, its initializer proved

`certilean` states `f.certified.refines_cold`
(`Closing.Input.CalleeEntryReady.onceColdReadsCallRefines` at the scalar once reads at the head of
the body, over a value map `value` that it quantifies) at a body that starts with scalar once
reads: from every caller world in which the cells of the closed terms are cold or warm, under the
premise `EndToEnd.OnceInitRefines` on the initializer `_init_c` of each read that the lowered file
defines. No route of certify proves that premise. This module discharges it by hand for one
closed term of a real Lean definition, at the program that certify certified
(`coldChar.certified.program`):

* `pickC` is a `@[noinline]` function from `Bool` to `Char` (`'a'` or `'b'`), and `coldChar` is
  `pickC true`. Lean's compiler does not fold the call: `coldChar` reads the closed term
  `coldChar._closed_0` through `lean_uint32_once` (lean.h:3525-3566), whose initializer
  `_init_lp_certiLean_OnceInit_coldChar___closed__0` calls the internal function
  `lp_certiLean_OnceInit_pickC` on 1. Lake prefixes the C names of this package with
  `lp_certiLean_`.
* `pickFn` and `initFn` are the two Clight functions of certify's lowered file
  (`pickFn_defined` and `initFn_defined`, kernel lookups in `coldChar.certified.input`).
  `initFn_computes` follows the call of `pickFn` (`CallsReturn.call` at the target of the
  program's definition, `Closing.Input.lowered_function_mem`), and `initFn_initRefines` is the
  premise `OnceInitRefines coldChar.certified.program initFn (.scalar (.uint32 97))`
  (`OnceInitRefines.of_computes`): at every source state the call returns the word 97,
  `(pickC true).val` (`pickC_true_val`).
* `coldChar_refinesCold` is the cold claim with no premise left: certify's `refines_cold` at the
  value map `fun _ => .scalar (.uint32 97)` and the initializer `initFn`.
* `coldChar_initial` is that claim from the initial memory of the program, with no premise left:
  certify's `refines_initial` (`OnceColdCallRefines.initial_of_reads`) at the same value map and
  initializer. Certify proves it with the kernel's check that the lowered file defines the slot of
  `coldChar._closed_0` as a 4-byte global, the width of the chunk `.int32` of `lean_uint32_once`
  (`OnceStatics.cellsDefinedCheck`), so the cell is cold there.
* `coldSum` reads the two closed terms `pickC true` and `pickC false` at the head of its body;
  certify states `refines_cold` at the two-entry table, with one `OnceInitRefines` premise per
  read, which this module does not discharge (`coldSum_refinesCold_reads`).
* `rejectedCold_reported`: an attempt at the cold claim that fails is reported, not dropped.
  `Once.tryCold` turns the kernel's rejection of a theorem of the attempt (`addTheorem`, as
  certify adds `refines_cold`) into `Once.ColdOutcome.failed` with the kernel's error, keeps no
  theorem of the attempt, and the reason of the once route (`Once.premise`) carries the error; an
  attempt that states no claim is `notApplicable`, with no failure in the reason.

Claim level: one function (one closed term), one once kind (`lean_uint32_once`). The rows of the
corpus whose closed terms certify reads keep the premise when their initializers call functions
that the header model does not define (`Float.ofModel`, the platform flags
`System.Platform.getIs*`), call an `IntN.ofNat` or `IntN.ofInt` conversion outside the
inline-closure header, or read another once cell (the initializers of
the `RandomSeed` rows call a `_redArg` with its own once read, and `OnceInitRefines` quantifies
over every memory at the runtime `EndToEnd.dispatcher` of certify's claims, which has no cold
path). The header model defines `lean_int8_of_nat` and the other `IntN.ofNat` by their bodies
(`EmitC.OfNatClight.intDefinitions`), on a `Nat` below `2 ^ 63`, and `lean_int8_of_int` and the
other `IntN.ofInt`, such as `ISize.ofInt` (`EmitC.OfNatClight.ofIntDefinitions`), on a small
`Int`. Certify evaluates `int8Max` to `int64Max` of `CertiLeanTest.Certify.OnceScalar` with
the inline-closure header, whose rows the call route takes; the once route validates their bodies
under the facts of their profile with the certificates of the inline header
(`BodyProfile.inlineHeader`), so
the call route takes the initializers of `int8Max`, `int16Max` and `int32Max` and certify states
`refines_initial_closed` of each with no premise. The initializer of `int64Max` calls
`lean_cstr_to_nat`, which has no header row, so `int64Max` keeps the premise.
-/

open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd CertiLean.EmitC
open CertiLean.Runtime.Header.Inline

namespace OnceInit

/-- `'a'` at `true`, `'b'` at `false`; not inlined, so `pickC true` stays a call. -/
@[noinline] def pickC (b : Bool) : Char := if b then 'a' else 'b'

/-- A closed term of `Char` that Lean's compiler does not fold: the call of `pickC` on `true`. -/
def coldChar : Char := pickC true

end OnceInit

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean OnceInit.coldChar

namespace OnceInit

/-- The C identifier of the source name `s` at the LP64 context. -/
abbrev sid (s : String) : Clight.Ident := LP64ClightContext.sourceIdentifier s

/-- The Clight type `uint8_t`. -/
abbrev u8 : Clight.CType := .int .i8 .unsigned {}
/-- The Clight type `uint32_t`. -/
abbrev u32 : Clight.CType := .int .i32 .unsigned {}
/-- The Clight type `int`. -/
abbrev s32 : Clight.CType := .int .i32 .signed {}

/-- The Clight function `lp_certiLean_OnceInit_pickC` of certify's lowered file. -/
def pickFn : Clight.Function where
  returnType := u32
  callingConvention := {}
  parameters := [(sid "v_b_1_", u8)]
  variables := [(sid "v___x_2_", u32), (sid "v___x_3_", u32)]
  temporaries := []
  body := .label (sid "_start") (.sequence .skip (.ifThenElse
    (.binary .equal (.variable (sid "v_b_1_") u8) (.constInt 0 s32) s32)
    (.sequence (.sequence .skip (.assign (.variable (sid "v___x_2_") u32) (.constInt 98 s32)))
      (.sequence .skip (.return (some (.variable (sid "v___x_2_") u32)))))
    (.sequence (.sequence .skip (.assign (.variable (sid "v___x_3_") u32) (.constInt 97 s32)))
      (.sequence .skip (.return (some (.variable (sid "v___x_3_") u32)))))))

/-- The initializer `_init_lp_certiLean_OnceInit_coldChar___closed__0` of certify's lowered
file: the call of `lp_certiLean_OnceInit_pickC` on 1. -/
def initFn : Clight.Function where
  returnType := u32
  callingConvention := {}
  parameters := []
  variables := [(sid "v___x_4_", u8), (sid "v___x_5_", u32)]
  temporaries := [(Clight.Positive.one.bit1, u32)]
  body := .label (sid "_start") (.sequence
    (.sequence .skip (.assign (.variable (sid "v___x_4_") u8) (.constInt 1 s32)))
    (.sequence
      (.sequence
        (.sequence .skip (.call (some Clight.Positive.one.bit1)
          (.variable (sid "lp_certiLean_OnceInit_pickC") (.function [u8] u32 {}))
          [.variable (sid "v___x_4_") u8]))
        (.assign (.variable (sid "v___x_5_") u32) (.tempVariable Clight.Positive.one.bit1 u32)))
      (.sequence .skip (.return (some (.variable (sid "v___x_5_") u32))))))

/-- Certify's lowered file defines `lp_certiLean_OnceInit_pickC` as `pickFn`. -/
theorem pickFn_defined :
    coldChar.certified.input.evaluation.lowered.definitions.lookup
        (sid "lp_certiLean_OnceInit_pickC") =
      some (.function (.internal pickFn)) := by kernel_rfl

/-- Certify's lowered file defines the initializer of `coldChar._closed_0` as `initFn`. -/
theorem initFn_defined :
    coldChar.certified.input.evaluation.lowered.definitions.lookup
        (sid "_init_lp_certiLean_OnceInit_coldChar___closed__0") =
      some (.function (.internal initFn)) := by kernel_rfl

/-- In every program and runtime, `pickFn` on the byte 1 returns the word 97. -/
theorem pickFn_computes {program : CheckedProgram} {runtime : Interface} :
    Computes program runtime pickFn [.int 1] (.int 97) := by
  refine computes_of_callsReturn (by decide) (byValueType_of_all rfl) rfl
    ⟨UIntWidth.uint8.castedValue (1 : UInt8), trivial⟩ fun _ => ?_
  refine .label (.sequence (.next (.ifThenElse (decision := false)
    (fun _ => by header_exec [pickFn]) (fun _ => by header_exec [pickFn]) ?_)))
  exact .sequence (.sequence (.next (.assign (by simp [pickFn]) rfl
    (fun _ => by header_exec [pickFn]) (fun _ => by header_exec [pickFn])
    (.next (.tail fun _ => by header_exec [pickFn, setVariable])))))

/-- In certify's program, at every runtime, `initFn` returns the word 97: it calls the program's
definition `pickFn` (`pickFn_defined`) on 1. -/
theorem initFn_computes {runtime : Interface} :
    Computes coldChar.certified.program runtime initFn [] (.int 97) := by
  refine computes_of_callsReturn (by decide) (fun _ member => nomatch member) rfl trivial
    fun _ => ?_
  refine .label (.sequence (.sequence (.next (.assign (by simp [initFn]) rfl
    (fun _ => by header_exec [initFn]) (fun _ => by header_exec [initFn]) (.next ?_)))))
  refine .sequence (.sequence (.sequence (.next (.call (callee := pickFn)
    ⟨coldChar.certified.input.programCertificate.definitionNamesNodup,
      coldChar.certified.input.lowered_function_mem pickFn_defined, by decide⟩
    (fun _ => by header_exec [initFn, pickFn, evalArgs?, setVariable]) pickFn_computes
    (.next ?_)))))
  exact .assign (by simp [initFn]) rfl (fun _ => by header_exec [initFn])
    (fun _ => by header_exec [initFn]) (.next (.tail fun _ => by header_exec [initFn, setVariable]))

/-- **The premise `OnceInitRefines` of the cold claim, discharged at certify's program.** `initFn`
has no parameter and computes the word 97 (`initFn_computes`), related to `.scalar (.uint32 97)`
in every world: the instance of `OnceInitRefines.of_computes`. -/
theorem initFn_initRefines :
    OnceInitRefines coldChar.certified.program initFn (.scalar (.uint32 97)) :=
  .of_computes rfl initFn_computes fun _ => ⟨.uint32 97, trivial⟩

/-- The stored value is the code point of `pickC true`. -/
theorem pickC_true_val : (pickC true).val = 97 := rfl

/-- **The cold claim of `coldChar` with no premise left.** In certify's program, `coldChar`'s
Clight function refines its body over the one-entry table of `coldChar._closed_0` whose stored
value is `.scalar (.uint32 97)` from every caller world in which the cell is cold or warm
(`coldChar.certified.refines_cold` at `initFn_defined` and `initFn_initRefines`; `refines_cold` is
`Closing.Input.CalleeEntryReady.onceColdReadsCallRefines` at the one read of the body). -/
theorem coldChar_refinesCold :
    OnceColdCallRefines coldChar.certified.program
      (OnceStatics.mk [(`OnceInit.coldChar._closed_0,
        sid "lp_certiLean_OnceInit_coldChar___closed__0",
        sid "lp_certiLean_OnceInit_coldChar___closed__0_once")] fun _ => .scalar (.uint32 97))
      coldChar.certified.function coldChar.certified.declaration coldChar.certified.code :=
  coldChar.certified.refines_cold (fun _ => .scalar (.uint32 97)) (.scalar (.uint32 97)) initFn
    initFn_defined initFn_initRefines

/-- **The claim of `coldChar` from the initial memory of its program, with no premise left.**
Certify's `coldChar.certified.refines_initial` at `initFn_defined` and `initFn_initRefines`:
certify proves it from `refines_cold` (`OnceColdCallRefines.initial_of_reads`) with the kernel's
check that the lowered file of its program defines the slot of `coldChar._closed_0` as a 4-byte
global, the width of the chunk `.int32` of `lean_uint32_once`, and its cell as a variable with the
data of `LEAN_ONCE_CELL_INITIALIZER` (`OnceStatics.cellsDefinedCheck`), so the cell is cold at
the initial memory of the program (`Closing.Input.onceInitialWorld`). -/
theorem coldChar_initial :
    OnceInitialRefines coldChar.certified.program
      (OnceStatics.mk [(`OnceInit.coldChar._closed_0,
        sid "lp_certiLean_OnceInit_coldChar___closed__0",
        sid "lp_certiLean_OnceInit_coldChar___closed__0_once")] fun _ => .scalar (.uint32 97))
      coldChar.certified.function coldChar.certified.declaration coldChar.certified.code :=
  coldChar.certified.refines_initial (fun _ => .scalar (.uint32 97)) (.scalar (.uint32 97)) initFn
    initFn_defined initFn_initRefines

/-- **The initializer `_init_c` of `coldChar._closed_0` at depth 0 with no final fact.**
`initFn_initRefines` gives `OnceInitRunsWith` at depth 0 for a table with no cell
(`OnceInitRunsWith.of_initRefines`): the premise `initReads` of a read of `coldChar._closed_0`
inside the body of another initializer, one depth up
(`Closing.Input.CalleeEntryReady.onceInitialRefinesAt`). -/
theorem initFn_initRuns :
    OnceInitRunsWith coldChar.certified.program 0 ⟨[], fun _ => .scalar (.uint32 97)⟩
      (fun _ _ _ => True) initFn (.scalar (.uint32 97)) :=
  OnceInitRunsWith.of_initRefines rfl initFn_initRefines

/-- **The claim of `coldChar` from the initial memory at depth 1.** `coldChar_initial` is the
claim at depth 1 over the table of its read (`onceInitialRefinesAt_one`). -/
theorem coldChar_initialAt :
    OnceInitialRefinesAt coldChar.certified.program 1
      (OnceStatics.mk [(`OnceInit.coldChar._closed_0,
        sid "lp_certiLean_OnceInit_coldChar___closed__0",
        sid "lp_certiLean_OnceInit_coldChar___closed__0_once")] fun _ => .scalar (.uint32 97))
      (OnceStatics.mk [(`OnceInit.coldChar._closed_0,
        sid "lp_certiLean_OnceInit_coldChar___closed__0",
        sid "lp_certiLean_OnceInit_coldChar___closed__0_once")] fun _ => .scalar (.uint32 97))
      coldChar.certified.function coldChar.certified.declaration coldChar.certified.code := by
  rw [onceInitialRefinesAt_one]
  exact coldChar_initial

/-- info: #assert_axioms: checked 9, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms pickFn_defined initFn_defined pickFn_computes initFn_computes initFn_initRefines
  coldChar_refinesCold coldChar_initial initFn_initRuns coldChar_initialAt

end OnceInit

namespace OnceInit

/-- Two closed terms read at the head of the body, `pickC true` and `pickC false`, then added to
`n`. -/
def coldSum (n : UInt32) : UInt32 :=
  let a := (pickC true).val
  let b := (pickC false).val
  n + a + b

end OnceInit

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean OnceInit.coldSum

-- `coldSum_refinesCold_reads`: certify's `refines_cold` of `coldSum` is the claim
-- `OnceColdCallRefines` at the table of the two closed terms that the body reads at its head, with
-- one premise `GeneratedValueType` and one premise `OnceInitRefines` per read.
open Lean Meta in
run_meta do
  let info ← getConstInfo `OnceInit.coldSum.certified.refines_cold
  forallTelescope info.type fun premises claim => do
    let mut typed : Nat := 0
    let mut initRefines : Nat := 0
    for premise in premises do
      let type ← inferType premise
      if type.isAppOf ``Concrete.Runtime.GeneratedValueType then typed := typed + 1
      if type.isAppOf ``EndToEnd.OnceInitRefines then initRefines := initRefines + 1
    unless typed == 2 && initRefines == 2 do
      throwError "refines_cold of coldSum has {typed} premises GeneratedValueType and \
        {initRefines} premises OnceInitRefines, not 2 each"
    unless claim.isAppOf ``EndToEnd.OnceColdCallRefines do
      throwError "refines_cold of coldSum states {claim}"

-- `rejectedCold_reported`: the attempt adds the theorem `OnceInit.rejectedCold : False` with the
-- proof `True.intro`, which the kernel rejects. `Once.tryCold` reports it as `failed` with the
-- kernel's error, the theorem is not in the environment after it, and `Once.premise` puts the error
-- in the reason for no total; an attempt that returns no cost is `notApplicable`.
open Lean Meta Elab Term in
run_elab do
  let rejected := `OnceInit.rejectedCold
  let outcome ← Tactic.Certify.Once.tryCold do
    return some (← Tactic.Certify.addTheorem rejected (mkConst ``False) (mkConst ``True.intro)
      "Rejected by the kernel.")
  let some error := outcome.failure?
    | throwError "the rejected cold claim is not reported as failed"
  if (← getEnv).contains rejected then
    throwError "the theorem of the rejected cold claim stays in the environment"
  unless (error.splitOn "declaration type mismatch").length > 1 do
    throwError "the failure is not the kernel's rejection: {error}"
  let refines := `OnceInit.coldSum.certified.refines
  let names := [`OnceInit.coldSum._closed_0]
  let reason := Tactic.Certify.Once.premise refines names none error
  unless reason.endsWith s!"; the attempt at the cold claim refines_cold failed: {error}" do
    throwError "the reason of the once route does not report the failure: {reason}"
  let skipped ← Tactic.Certify.Once.tryCold (pure none)
  unless skipped matches .notApplicable do
    throwError "an attempt that states no claim is not reported as not applicable"
  let unfailed := Tactic.Certify.Once.premise refines names none skipped.failure?
  if (unfailed.splitOn "failed").length > 1 then
    throwError "the reason reports a failure of an attempt that states no claim"
