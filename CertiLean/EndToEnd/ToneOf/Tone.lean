/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.ToneOf.Certificate
import CertiLean.Simulation.Concrete.Call.Module

/-!
# The source runs of `tone`'s body, and the parameter of its C function

`tone : Color → UInt32` compiles to a C function `toneLowered.function` with one `uint8_t`
parameter `v_c_1_` and three `uint32_t` locals (`toneLowered_parameters`,
`toneLowered_variables`).

On the source side, with the literal relation of `Source.Model.prims`, `tone`'s internalized
body `cases c | red => … | green => … | blue => …` on the argument `.scalar (.uint8 v)` of a case
tag `v < 3` has a run that returns the `UInt32` scalar `toneWord v` (`toneBody_run`).

On the Clight side, the only parameter of `tone`'s C function has type `uint8_t`
(`toneLowered_parameterTypes`).
-/

namespace CertiLean.EndToEnd.ToneOf

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

-- The Clight type `uint8_t`.
export CertiLean.EmitC.ScalarClight (uint8Type)

-- The Clight type `uint32_t`.
export CertiLean.EmitC.ScalarClight (uint32Type)

/-- The word `tone` returns for the constructor index `v` of a `Color`. -/
def toneWord (v : UInt8) : UInt32 :=
  if v = 0 then 10 else if v = 1 then 20 else 30

/-- The parameter of `tone`'s C function: `uint8_t v_c_1_`. -/
certilean_certificate lowered_parameters (name := toneLowered_parameters) (lowered := toneLowered)
    (parameters := [(LP64ClightContext.sourceIdentifier "v_c_1_", uint8Type)])

/-- The locals of `tone`'s C function: the `uint32_t` results of the three alternatives. -/
certilean_certificate lowered_variables (name := toneLowered_variables) (lowered := toneLowered)
    (variables := [(LP64ClightContext.sourceIdentifier "v___x_2_", uint32Type),
        (LP64ClightContext.sourceIdentifier "v___x_3_", uint32Type),
        (LP64ClightContext.sourceIdentifier "v___x_4_", uint32Type)])

/-! ## The source run -/

section CallRun

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime

/-! ## The parameter of `tone`'s C function -/

/-- The only parameter of `tone`'s C function has type `uint8_t`. -/
theorem toneLowered_parameterTypes :
    toneLowered.function.parameters.map Prod.snd = [.int .i8 .unsigned Clight.noAttr] := by
  kernel_rfl

/-! ## A source run -/

/-- With literals evaluated by the concrete literal relation of `Source.Model.prims`, the
alternative `let x := n; return x` returns the `UInt32` scalar `n`. -/
theorem toneAlternative_run
    {R : Source.CallRel (CertiLean.Runtime.model Source.Model.prims)}
    {state : CertiLean.Runtime.State} {decl : LetDecl .impure} {n : UInt32}
    (value_eq : decl.value = .lit (.uint32 n)) :
    Exec (Source.withCall (CertiLean.Runtime.model Source.Model.prims) R) .empty state
      (.let decl (.return decl.fvarId))
      (.returned (.scalar (.uint32 n)) (state.write decl.fvarId (.scalar (.uint32 n)))) :=
  .letStep (by rw [value_eq]; exact .literal .uint32)
    (.return
      (by
        simp [Source.withCall, CertiLean.Runtime.model, CertiLean.Runtime.State.write,
          CertiLean.Runtime.State.read]))

/-- With literals evaluated by the concrete literal relation of `Source.Model.prims`, `tone`'s
internalized body on a constructor index `v < 3` returns the `UInt32` scalar `toneWord v`. -/
theorem toneBody_run
    {R : Source.CallRel (CertiLean.Runtime.model Source.Model.prims)}
    (state : CertiLean.Runtime.State) {v : UInt8} (index : v.toNat < 3) :
    ∃ bodyState,
      Exec (Source.withCall (CertiLean.Runtime.model Source.Model.prims) R) .empty
        (state.write internalToneParameter.fvarId (.scalar (.uint8 v)))
        (.cases internalCaseInfo) (.returned (.scalar (.uint32 (toneWord v))) bodyState) := by
  have read :
      (Source.withCall (CertiLean.Runtime.model Source.Model.prims) R).read
          (state.write internalToneParameter.fvarId (.scalar (.uint8 v)))
          internalToneParameter.fvarId =
        some (.scalar (.uint8 v)) := by
    simp [Source.withCall, CertiLean.Runtime.model, CertiLean.Runtime.State.write,
      CertiLean.Runtime.State.read]
  have cases : v.toNat = 0 ∨ v.toNat = 1 ∨ v.toNat = 2 := by omega
  rcases cases with zero | one | two
  · have zero : v = 0 := UInt8.toNat_inj.mp (zero.trans (by decide))
    subst zero
    exact
      ⟨_, .cases (tag := 0) (body := .let EndToEnd.redLet (.return EndToEnd.redLet.fvarId))
        read rfl rfl (toneAlternative_run rfl)⟩
  · have one : v = 1 := UInt8.toNat_inj.mp (one.trans (by decide))
    subst one
    exact
      ⟨_, .cases (tag := 1) (body := .let EndToEnd.greenLet (.return EndToEnd.greenLet.fvarId))
        read rfl rfl (toneAlternative_run rfl)⟩
  · have two : v = 2 := UInt8.toNat_inj.mp (two.trans (by decide))
    subst two
    exact
      ⟨_, .cases (tag := 2) (body := .let EndToEnd.blueLet (.return EndToEnd.blueLet.fvarId))
        read rfl rfl (toneAlternative_run rfl)⟩

end CallRun

/-! ## Calling `toneOf` from a fresh entry -/

/-- The identifier of the entry, `certilean_entry`. -/
def entryIdentifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier "certilean_entry"

/-- `entryIdentifier` names no definition of `assembled`. -/
theorem entryIdentifier_fresh : entryIdentifier ∉ assembled.definitions.map Prod.fst := by
  decide +kernel

/-- The lowered callee takes one `uint8_t` and returns a `uint32_t`. -/
theorem toneOfLowered_signature :
    toneOfLowered.function.parameters.map Prod.snd = [uint8Type] ∧
      toneOfLowered.function.returnType = uint32Type :=
  ⟨by kernel_rfl, by kernel_rfl⟩

end CertiLean.EndToEnd.ToneOf
