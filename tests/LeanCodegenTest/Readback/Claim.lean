/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Source.Claim
import LeanCodegen.Source.Choose
import LeanCodegen.Source.Classify
import LeanCodegen.Source.IsSome
import LeanCodegen.Source.Corpus.IsEven
import LeanCodegen.EndToEnd.Examples
import LeanCodegen.EndToEnd.GetOr0.Source
import LeanCodegen.Source.Claim.Object

/-!
# Tests for the claim levels

* Clight, the existential form `ReturnsCorrectly` (neither level 2 nor 3, see `Source.Claim`):
  `choose` and `classify` (scalar arguments, every runtime interface) from their `x_clight`
  corollaries and, for `choose`, from `choose.codegen.returns` directly; `isSome'` (an
  `Option UInt32` object in memory, runtime `IsScalarRuntimeLayer.extend base`).
* Clight, the existential form from level 1 and a readback equation
  (`returnsCorrectly_of_refines_denote`): every function `certify_codegen` certifies in
  `EndToEnd.Examples` and `EndToEnd.Examples.Cases` (`identity`, `answer`, `second`, `mask`,
  `choose`, `colorCode`, `pick`, `classify`, `mixed`), from `f.codegen.refines` and the readback
  equation of the recorded body, which the kernel checks by `rfl` on each constructor of the
  examined parameters.
* Clight, the existential form for an `Option UInt32` object (`Source.Claim.Object`): `isSome'`
  from `isSome'.codegen.refines` and its readback equation, and `isSome'` and `getOr0` from their
  `f.codegen.returns`, in every runtime interface `IsScalarRuntimeLayer.extend base`.
* Clight, level 3 (`totalCorrect_of_callFree`, over `clightSystem`): the same nine functions, whose
  emitted bodies have no call; every execution of a call with a call continuation ends and returns
  the value of the Lean function.
* Source, level 2 and the existential form: `isEven : Nat → Bool` in the recorded program of
  `isEven 10` on every `Nat` (tagged or MPZ), and the certified root of `isEven 10 = true`; the
  existential form of `isEven` without the guard. Level 3 is not stated at the source, whose run
  relation `sourceRun` is big-step.

Scope: the recorded programs are compiled without reference counting (`Source.DropRC`).
-/

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.Source LeanCodegen.Source.Claim
open LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EndToEnd LeanCodegen.EndToEnd.Examples

namespace LeanCodegenTest.Readback

/-- The existential form at Clight for `choose`, from `Source.Choose.choose_clight`. -/
example (runtime : Concrete.Runtime.Interface) :
    ReturnsCorrectly (clightRun choose.codegen.program runtime choose.codegen.function)
      (clightInputs choose.codegen.program runtime fun a : Bool × UInt32 × UInt32 =>
        [.int a.1.toUInt8.toUInt32, .int a.2.1, .int a.2.2])
      (clightOutputs choose.codegen.program runtime Concrete.Value.int uint32Value_injective)
      (fun a => choose a.1 a.2.1 a.2.2) :=
  returnsCorrectly_of_clight uint32Value_injective fun a initialMemory continuation =>
    Choose.choose_clight runtime a.1 a.2.1 a.2.2 initialMemory continuation

/-- The existential form at Clight for `choose`, from the conjuncts of `choose.codegen.returns`. -/
example (runtime : Concrete.Runtime.Interface) :
    ReturnsCorrectly (clightRun choose.codegen.program runtime choose.codegen.function)
      (clightInputs choose.codegen.program runtime fun a : Bool × UInt32 × UInt32 =>
        [.int a.1.toUInt8.toUInt32, .int a.2.1, .int a.2.2])
      (clightOutputs choose.codegen.program runtime Concrete.Value.int uint32Value_injective)
      (fun a => choose a.1 a.2.1 a.2.2) :=
  returnsCorrectly_of_clight uint32Value_injective fun
    | (false, x, y), initialMemory, continuation =>
        choose.codegen.returns.1 x y runtime initialMemory continuation
    | (true, x, y), initialMemory, continuation =>
        choose.codegen.returns.2 x y runtime initialMemory continuation

/-- The existential form at Clight for `classify`, from `Source.Classify.classify_clight`. -/
example (runtime : Concrete.Runtime.Interface) :
    ReturnsCorrectly (clightRun classify.codegen.program runtime classify.codegen.function)
      (clightInputs classify.codegen.program runtime fun a : Color × Color × UInt32 × UInt32 =>
        [.int a.1.tag.toUInt32, .int a.2.1.tag.toUInt32, .int a.2.2.1, .int a.2.2.2])
      (clightOutputs classify.codegen.program runtime Concrete.Value.int uint32Value_injective)
      (fun a => classify a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  returnsCorrectly_of_clight uint32Value_injective fun a initialMemory continuation =>
    Classify.classify_clight runtime a.1 a.2.1 a.2.2.1 a.2.2.2 initialMemory continuation

/-- The existential form at Clight for `isSome'` on `IsScalarRuntimeLayer.extend base`: the argument is
`lean_box(0)` or a fresh `Option.some` block placed in the caller's memory. -/
example (base : Concrete.Runtime.Interface) :
    ReturnsCorrectly
      (clightRun EndToEnd.IsSome.checked (IsScalarRuntimeLayer.extend base)
        EndToEnd.IsSome.lowered.function)
      (clightSetupInputs EndToEnd.IsSome.checked (IsScalarRuntimeLayer.extend base)
        fun (o : Option UInt32) m => ((objectArgument m o).1, [(objectArgument m o).2]))
      (clightOutputs EndToEnd.IsSome.checked (IsScalarRuntimeLayer.extend base) Concrete.Value.int
        uint32Value_injective)
      EndToEnd.IsSome.isSome' :=
  returnsCorrectly_of_clight_setup uint32Value_injective fun o initialMemory continuation =>
    Source.IsSome.isSome_clight base o initialMemory continuation

open LeanCodegen.Source.Corpus LeanCodegen.Source.Corpus.IsEvenCheck in
/-- Level 2 at the source for `isEven` in the recorded program of `isEven 10`: on every `Nat`,
tagged below `2^63` or an MPZ object, from every valid state, every closed run returns
`boolVal (isEven n)`. -/
example :
    PartialCorrect (sourceRun program10 isEven.impure.name)
      (specInputs (Model.natBoolSpec isEven) (natBoolSpec_covers isEven))
      (specOutputs (Model.natBoolSpec isEven) (natBoolSpec_distinguishes isEven)) isEven :=
  partialCorrect_of_adequacy specs program10 program10_guard rankRel.rel rankRel.wf
    certificate10.check.steps (by simp [program10]) rfl _ _

open LeanCodegen.Source.Corpus LeanCodegen.Source.Corpus.IsEvenCheck in
/-- The existential form at the source for `isEven`, from adequacy without the guard. -/
example :
    ReturnsCorrectly (sourceRun program10 isEven.impure.name)
      (specInputs (Model.natBoolSpec isEven) (natBoolSpec_covers isEven))
      (specOutputs (Model.natBoolSpec isEven) (natBoolSpec_distinguishes isEven)) isEven :=
  returnsCorrectly_of_adequacy specs program10 rankRel.rel rankRel.wf
    certificate10.check.wf.code certificate10.check.steps (by simp [program10]) rfl _ _

open LeanCodegen.Source.Corpus.IsEvenCheck in
/-- Level 2 and the existential form at the source for the certified root of `isEven 10 = true`. -/
example : ReturnsCorrectly (sourceRun program10 Corpus.rootIsEven10.impure.name)
      (specInputs (rootSpec Model.abi (Corpus.isEven 10 = true)) (rootSpec_covers _ _))
      (specOutputs (rootSpec Model.abi (Corpus.isEven 10 = true)) (rootSpec_distinguishes _ _))
      (fun _ => decide (Corpus.isEven 10 = true)) ∧
    PartialCorrect (sourceRun program10 Corpus.rootIsEven10.impure.name)
      (specInputs (rootSpec Model.abi (Corpus.isEven 10 = true)) (rootSpec_covers _ _))
      (specOutputs (rootSpec Model.abi (Corpus.isEven 10 = true)) (rootSpec_distinguishes _ _))
      (fun _ => decide (Corpus.isEven 10 = true)) :=
  ⟨certificate10.returnsCorrectly, certificate10.partialCorrect⟩

/-! ## Clight, from level 1 and a readback equation

`returnsCorrectly_of_refines_denote` on `f.codegen.refines` for every function `certify_codegen`
certifies in `EndToEnd.Examples` and `EndToEnd.Examples.Cases`, with the contract instance
`Fragment.contract_literalPrimitives`; the readback equation is checked by `rfl` on each
constructor of the examined parameters. -/

/-- In every runtime interface, every represented call of `identity.codegen.function` has a run
returning the Clight value of `identity` on the input (the existential form at Clight), from
`identity.codegen.refines`. -/
theorem identity_returnsCorrectly (runtime : Concrete.Runtime.Interface) :
    ReturnsCorrectly (clightRun identity.codegen.program runtime identity.codegen.function)
      (clightInputs identity.codegen.program runtime fun x : UInt32 =>
        List.map scalarValue [.uint32 x])
      (clightOutputs identity.codegen.program runtime (fun b => scalarValue (.uint32 b))
        fun _ _ h => by cases h; rfl)
      identity :=
  returnsCorrectly_of_refines_denote identity.codegen.refines
    (Fragment.contract_literalPrimitives _) (enc := fun x : UInt32 => [.uint32 x])
    (res := .uint32) _ (fun _ => rfl) (by decide) (fun _ => rfl) runtime

/-- In every runtime interface, every represented call of `answer.codegen.function` has a run
returning the Clight value of `answer` on the input (the existential form at Clight), from
`answer.codegen.refines`. -/
theorem answer_returnsCorrectly (runtime : Concrete.Runtime.Interface) :
    ReturnsCorrectly (clightRun answer.codegen.program runtime answer.codegen.function)
      (clightInputs answer.codegen.program runtime fun x : UInt32 =>
        List.map scalarValue [.uint32 x])
      (clightOutputs answer.codegen.program runtime (fun b => scalarValue (.uint32 b))
        fun _ _ h => by cases h; rfl)
      answer :=
  returnsCorrectly_of_refines_denote answer.codegen.refines
    (Fragment.contract_literalPrimitives _) (enc := fun x : UInt32 => [.uint32 x])
    (res := .uint32) _ (fun _ => rfl) (by decide) (fun _ => rfl) runtime

/-- In every runtime interface, every represented call of `second.codegen.function` has a run
returning the Clight value of `second` on the input (the existential form at Clight), from
`second.codegen.refines`. -/
theorem second_returnsCorrectly (runtime : Concrete.Runtime.Interface) :
    ReturnsCorrectly (clightRun second.codegen.program runtime second.codegen.function)
      (clightInputs second.codegen.program runtime fun a : UInt16 × USize =>
        List.map scalarValue [.uint16 a.1, .usize a.2.toUInt64])
      (clightOutputs second.codegen.program runtime
        (fun b : USize => scalarValue (.usize b.toUInt64))
        fun _ _ h => by injection h with h; exact USize.toUInt64_inj.1 h)
      (fun a => second a.1 a.2) :=
  returnsCorrectly_of_refines_denote second.codegen.refines
    (Fragment.contract_literalPrimitives _)
    (enc := fun a : UInt16 × USize => [.uint16 a.1, .usize a.2.toUInt64])
    (res := fun b : USize => .usize b.toUInt64) _ (fun _ => rfl) (by decide) (fun _ => rfl) runtime

/-- In every runtime interface, every represented call of `mask.codegen.function` has a run
returning the Clight value of `mask` on the input (the existential form at Clight), from
`mask.codegen.refines`. -/
theorem mask_returnsCorrectly (runtime : Concrete.Runtime.Interface) :
    ReturnsCorrectly (clightRun mask.codegen.program runtime mask.codegen.function)
      (clightInputs mask.codegen.program runtime fun a : UInt8 × UInt64 =>
        List.map scalarValue [.uint8 a.1, .uint64 a.2])
      (clightOutputs mask.codegen.program runtime (fun b => scalarValue (.uint64 b))
        fun _ _ h => by cases h; rfl)
      (fun a => mask a.1 a.2) :=
  returnsCorrectly_of_refines_denote mask.codegen.refines
    (Fragment.contract_literalPrimitives _)
    (enc := fun a : UInt8 × UInt64 => [.uint8 a.1, .uint64 a.2])
    (res := .uint64) _ (fun _ => rfl) (by decide) (fun _ => rfl) runtime

/-- In every runtime interface, every represented call of `choose.codegen.function` has a run
returning the Clight value of `choose` on the input (the existential form at Clight), from
`choose.codegen.refines`. -/
theorem choose_returnsCorrectly (runtime : Concrete.Runtime.Interface) :
    ReturnsCorrectly (clightRun choose.codegen.program runtime choose.codegen.function)
      (clightInputs choose.codegen.program runtime fun a : Bool × UInt32 × UInt32 =>
        List.map scalarValue [.uint8 a.1.toUInt8, .uint32 a.2.1, .uint32 a.2.2])
      (clightOutputs choose.codegen.program runtime (fun b => scalarValue (.uint32 b))
        fun _ _ h => by cases h; rfl)
      (fun a => choose a.1 a.2.1 a.2.2) :=
  returnsCorrectly_of_refines_denote choose.codegen.refines
    (Fragment.contract_literalPrimitives _)
    (enc := fun a : Bool × UInt32 × UInt32 => [.uint8 a.1.toUInt8, .uint32 a.2.1, .uint32 a.2.2])
    (res := .uint32) _ (fun _ => rfl) (by decide) (fun ⟨b, _, _⟩ => by cases b <;> rfl) runtime

/-- In every runtime interface, every represented call of `colorCode.codegen.function` has a run
returning the Clight value of `colorCode` on the input (the existential form at Clight), from
`colorCode.codegen.refines`. -/
theorem colorCode_returnsCorrectly (runtime : Concrete.Runtime.Interface) :
    ReturnsCorrectly (clightRun colorCode.codegen.program runtime colorCode.codegen.function)
      (clightInputs colorCode.codegen.program runtime fun c : Color =>
        List.map scalarValue [.uint8 c.tag])
      (clightOutputs colorCode.codegen.program runtime (fun b => scalarValue (.uint32 b))
        fun _ _ h => by cases h; rfl)
      colorCode :=
  returnsCorrectly_of_refines_denote colorCode.codegen.refines
    (Fragment.contract_literalPrimitives _) (enc := fun c : Color => [.uint8 c.tag])
    (res := .uint32) _ (fun _ => rfl) (by decide) (fun c => by cases c <;> rfl) runtime

/-- In every runtime interface, every represented call of `pick.codegen.function` has a run
returning the Clight value of `pick` on the input (the existential form at Clight), from
`pick.codegen.refines`. -/
theorem pick_returnsCorrectly (runtime : Concrete.Runtime.Interface) :
    ReturnsCorrectly (clightRun pick.codegen.program runtime pick.codegen.function)
      (clightInputs pick.codegen.program runtime fun a : Color × UInt32 × UInt32 × UInt32 =>
        List.map scalarValue [.uint8 a.1.tag, .uint32 a.2.1, .uint32 a.2.2.1, .uint32 a.2.2.2])
      (clightOutputs pick.codegen.program runtime (fun b => scalarValue (.uint32 b))
        fun _ _ h => by cases h; rfl)
      (fun a => pick a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  returnsCorrectly_of_refines_denote pick.codegen.refines
    (Fragment.contract_literalPrimitives _)
    (enc := fun a : Color × UInt32 × UInt32 × UInt32 =>
      [.uint8 a.1.tag, .uint32 a.2.1, .uint32 a.2.2.1, .uint32 a.2.2.2])
    (res := .uint32) _ (fun _ => rfl) (by decide) (fun ⟨c, _, _, _⟩ => by cases c <;> rfl) runtime

/-- In every runtime interface, every represented call of `classify.codegen.function` has a run
returning the Clight value of `classify` on the input (the existential form at Clight), from
`classify.codegen.refines`. -/
theorem classify_returnsCorrectly (runtime : Concrete.Runtime.Interface) :
    ReturnsCorrectly (clightRun classify.codegen.program runtime classify.codegen.function)
      (clightInputs classify.codegen.program runtime fun a : Color × Color × UInt32 × UInt32 =>
        List.map scalarValue [.uint8 a.1.tag, .uint8 a.2.1.tag, .uint32 a.2.2.1, .uint32 a.2.2.2])
      (clightOutputs classify.codegen.program runtime (fun b => scalarValue (.uint32 b))
        fun _ _ h => by cases h; rfl)
      (fun a => classify a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  returnsCorrectly_of_refines_denote classify.codegen.refines
    (Fragment.contract_literalPrimitives _)
    (enc := fun a : Color × Color × UInt32 × UInt32 =>
      [.uint8 a.1.tag, .uint8 a.2.1.tag, .uint32 a.2.2.1, .uint32 a.2.2.2])
    (res := .uint32) _ (fun _ => rfl) (by decide)
    (fun ⟨c, d, _, _⟩ => by cases c <;> cases d <;> rfl) runtime

/-- In every runtime interface, every represented call of `mixed.codegen.function` has a run
returning the Clight value of `mixed` on the input (the existential form at Clight), from
`mixed.codegen.refines`. -/
theorem mixed_returnsCorrectly (runtime : Concrete.Runtime.Interface) :
    ReturnsCorrectly (clightRun mixed.codegen.program runtime mixed.codegen.function)
      (clightInputs mixed.codegen.program runtime fun a : Color × Bool =>
        List.map scalarValue [.uint8 a.1.tag, .uint8 a.2.toUInt8])
      (clightOutputs mixed.codegen.program runtime (fun b => scalarValue (.uint32 b))
        fun _ _ h => by cases h; rfl)
      (fun a => mixed a.1 a.2) :=
  returnsCorrectly_of_refines_denote mixed.codegen.refines
    (Fragment.contract_literalPrimitives _)
    (enc := fun a : Color × Bool => [.uint8 a.1.tag, .uint8 a.2.toUInt8])
    (res := .uint32) _ (fun _ => rfl) (by decide)
    (fun ⟨c, b⟩ => by cases c <;> cases b <;> rfl) runtime

/-! ## Clight, an `Option UInt32` object -/

/-- In `IsScalarRuntimeLayer.extend base` for every `base`, every represented call of
`isSome'.codegen.function` (the argument placed in the caller's memory) has a run returning the
Clight value of `isSome'` on the input, from `isSome'.codegen.refines` and its readback equation. -/
theorem isSome_returnsCorrectly (base : Concrete.Runtime.Interface) :
    ReturnsCorrectly
      (clightRun IsSome.isSome'.codegen.program (IsScalarRuntimeLayer.extend base)
        IsSome.isSome'.codegen.function)
      (objectInputs IsSome.isSome'.codegen.program (IsScalarRuntimeLayer.extend base))
      (clightOutputs IsSome.isSome'.codegen.program (IsScalarRuntimeLayer.extend base)
        (fun b => scalarValue (.uint32 b)) fun _ _ h => by cases h; rfl)
      IsSome.isSome' :=
  returnsCorrectly_of_objectRefines_denote IsSome.isSome'.codegen.refines
    (ObjectFragment.contract_literalPrimitives .tag)
    (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection) (res := .uint32) _
    (by decide) (fun o => by cases o <;> rfl) base

/-- The same for `isSome'`, from the conjuncts of `isSome'.codegen.returns`. -/
example (base : Concrete.Runtime.Interface) :
    ReturnsCorrectly
      (clightRun IsSome.isSome'.codegen.program (IsScalarRuntimeLayer.extend base)
        IsSome.isSome'.codegen.function)
      (objectInputs IsSome.isSome'.codegen.program (IsScalarRuntimeLayer.extend base))
      (clightOutputs IsSome.isSome'.codegen.program (IsScalarRuntimeLayer.extend base)
        (fun b => scalarValue (.uint32 b)) fun _ _ h => by cases h; rfl)
      IsSome.isSome' :=
  returnsCorrectly_of_objectReturns (res := .uint32) _
    (fun | none => IsSome.isSome'.codegen.returns.1 | some n => IsSome.isSome'.codegen.returns.2 n)
    base

/-- In `IsScalarRuntimeLayer.extend base` for every `base`, every represented call of
`getOr0.codegen.function` has a run returning the Clight value of `getOr0` on the input, from the
conjuncts of `getOr0.codegen.returns` (its `some` arm projects and unboxes, which
`Readback.denote` does not cover). -/
theorem getOr0_returnsCorrectly (base : Concrete.Runtime.Interface) :
    ReturnsCorrectly
      (clightRun GetOr0.getOr0.codegen.program (IsScalarRuntimeLayer.extend base)
        GetOr0.getOr0.codegen.function)
      (objectInputs GetOr0.getOr0.codegen.program (IsScalarRuntimeLayer.extend base))
      (clightOutputs GetOr0.getOr0.codegen.program (IsScalarRuntimeLayer.extend base)
        (fun b => scalarValue (.uint32 b)) fun _ _ h => by cases h; rfl)
      GetOr0.getOr0 :=
  returnsCorrectly_of_objectReturns (res := .uint32) _
    (fun | none => GetOr0.getOr0.codegen.returns.1 | some n => GetOr0.getOr0.codegen.returns.2 n)
    base

/-! ## Clight, level 3

`totalCorrect_of_callFree` on the existential forms above: the body of each emitted function has
no call and no builtin (`Clight.Statement.callFree`, by `rfl`), so the executions of its calls are
deterministic (`Source.Claim.clightSystem_deterministic`). -/

/-- Level 3 at Clight for `identity`: in every runtime interface, every execution of a call of
`identity.codegen.function` with a call continuation ends and returns the Clight value of `identity`
on the input, from `identity_returnsCorrectly` and the call-free body. -/
theorem identity_totalCorrect (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem identity.codegen.program runtime identity.codegen.function)
      (clightCallInputs identity.codegen.program runtime fun x : UInt32 =>
        List.map scalarValue [.uint32 x])
      (clightOutputs identity.codegen.program runtime (fun b => scalarValue (.uint32 b))
        fun _ _ h => by cases h; rfl)
      identity :=
  totalCorrect_of_callFree (fun _ _ h => h) (by rfl) (identity_returnsCorrectly runtime)

/-- Level 3 at Clight for `answer`: in every runtime interface, every execution of a call of
`answer.codegen.function` with a call continuation ends and returns the Clight value of `answer` on
the input, from `answer_returnsCorrectly` and the call-free body. -/
theorem answer_totalCorrect (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem answer.codegen.program runtime answer.codegen.function)
      (clightCallInputs answer.codegen.program runtime fun x : UInt32 =>
        List.map scalarValue [.uint32 x])
      (clightOutputs answer.codegen.program runtime (fun b => scalarValue (.uint32 b))
        fun _ _ h => by cases h; rfl)
      answer :=
  totalCorrect_of_callFree (fun _ _ h => h) (by rfl) (answer_returnsCorrectly runtime)

/-- Level 3 at Clight for `second`: in every runtime interface, every execution of a call of
`second.codegen.function` with a call continuation ends and returns the Clight value of `second` on
the input, from `second_returnsCorrectly` and the call-free body. -/
theorem second_totalCorrect (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem second.codegen.program runtime second.codegen.function)
      (clightCallInputs second.codegen.program runtime fun a : UInt16 × USize =>
        List.map scalarValue [.uint16 a.1, .usize a.2.toUInt64])
      (clightOutputs second.codegen.program runtime
        (fun b : USize => scalarValue (.usize b.toUInt64))
        fun _ _ h => by injection h with h; exact USize.toUInt64_inj.1 h)
      (fun a => second a.1 a.2) :=
  totalCorrect_of_callFree (fun _ _ h => h) (by rfl) (second_returnsCorrectly runtime)

/-- Level 3 at Clight for `mask`: in every runtime interface, every execution of a call of
`mask.codegen.function` with a call continuation ends and returns the Clight value of `mask` on the
input, from `mask_returnsCorrectly` and the call-free body. -/
theorem mask_totalCorrect (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem mask.codegen.program runtime mask.codegen.function)
      (clightCallInputs mask.codegen.program runtime fun a : UInt8 × UInt64 =>
        List.map scalarValue [.uint8 a.1, .uint64 a.2])
      (clightOutputs mask.codegen.program runtime (fun b => scalarValue (.uint64 b))
        fun _ _ h => by cases h; rfl)
      (fun a => mask a.1 a.2) :=
  totalCorrect_of_callFree (fun _ _ h => h) (by rfl) (mask_returnsCorrectly runtime)

/-- Level 3 at Clight for `choose`: in every runtime interface, every execution of a call of
`choose.codegen.function` with a call continuation ends and returns the Clight value of `choose` on
the input, from `choose_returnsCorrectly` and the call-free body. -/
theorem choose_totalCorrect (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem choose.codegen.program runtime choose.codegen.function)
      (clightCallInputs choose.codegen.program runtime fun a : Bool × UInt32 × UInt32 =>
        List.map scalarValue [.uint8 a.1.toUInt8, .uint32 a.2.1, .uint32 a.2.2])
      (clightOutputs choose.codegen.program runtime (fun b => scalarValue (.uint32 b))
        fun _ _ h => by cases h; rfl)
      (fun a => choose a.1 a.2.1 a.2.2) :=
  totalCorrect_of_callFree (fun _ _ h => h) (by rfl) (choose_returnsCorrectly runtime)

/-- Level 3 at Clight for `colorCode`: in every runtime interface, every execution of a call of
`colorCode.codegen.function` with a call continuation ends and returns the Clight value of
`colorCode` on the input, from `colorCode_returnsCorrectly` and the call-free body. -/
theorem colorCode_totalCorrect (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem colorCode.codegen.program runtime colorCode.codegen.function)
      (clightCallInputs colorCode.codegen.program runtime fun c : Color =>
        List.map scalarValue [.uint8 c.tag])
      (clightOutputs colorCode.codegen.program runtime (fun b => scalarValue (.uint32 b))
        fun _ _ h => by cases h; rfl)
      colorCode :=
  totalCorrect_of_callFree (fun _ _ h => h) (by rfl) (colorCode_returnsCorrectly runtime)

/-- Level 3 at Clight for `pick`: in every runtime interface, every execution of a call of
`pick.codegen.function` with a call continuation ends and returns the Clight value of `pick` on the
input, from `pick_returnsCorrectly` and the call-free body. -/
theorem pick_totalCorrect (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem pick.codegen.program runtime pick.codegen.function)
      (clightCallInputs pick.codegen.program runtime fun a : Color × UInt32 × UInt32 × UInt32 =>
        List.map scalarValue [.uint8 a.1.tag, .uint32 a.2.1, .uint32 a.2.2.1, .uint32 a.2.2.2])
      (clightOutputs pick.codegen.program runtime (fun b => scalarValue (.uint32 b))
        fun _ _ h => by cases h; rfl)
      (fun a => pick a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  totalCorrect_of_callFree (fun _ _ h => h) (by rfl) (pick_returnsCorrectly runtime)

/-- Level 3 at Clight for `classify`: in every runtime interface, every execution of a call of
`classify.codegen.function` with a call continuation ends and returns the Clight value of `classify`
on the input, from `classify_returnsCorrectly` and the call-free body. -/
theorem classify_totalCorrect (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem classify.codegen.program runtime classify.codegen.function)
      (clightCallInputs classify.codegen.program runtime fun a : Color × Color × UInt32 × UInt32 =>
        List.map scalarValue [.uint8 a.1.tag, .uint8 a.2.1.tag, .uint32 a.2.2.1, .uint32 a.2.2.2])
      (clightOutputs classify.codegen.program runtime (fun b => scalarValue (.uint32 b))
        fun _ _ h => by cases h; rfl)
      (fun a => classify a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  totalCorrect_of_callFree (fun _ _ h => h) (by rfl) (classify_returnsCorrectly runtime)

/-- Level 3 at Clight for `mixed`: in every runtime interface, every execution of a call of
`mixed.codegen.function` with a call continuation ends and returns the Clight value of `mixed` on
the input, from `mixed_returnsCorrectly` and the call-free body. -/
theorem mixed_totalCorrect (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem mixed.codegen.program runtime mixed.codegen.function)
      (clightCallInputs mixed.codegen.program runtime fun a : Color × Bool =>
        List.map scalarValue [.uint8 a.1.tag, .uint8 a.2.toUInt8])
      (clightOutputs mixed.codegen.program runtime (fun b => scalarValue (.uint32 b))
        fun _ _ h => by cases h; rfl)
      (fun a => mixed a.1 a.2) :=
  totalCorrect_of_callFree (fun _ _ h => h) (by rfl) (mixed_returnsCorrectly runtime)

#print axioms choose_returnsCorrectly
#print axioms choose_totalCorrect
#print axioms classify_totalCorrect
#print axioms classify_returnsCorrectly
#print axioms isSome_returnsCorrectly
#print axioms getOr0_returnsCorrectly

end LeanCodegenTest.Readback
