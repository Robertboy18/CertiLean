/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.EndToEnd.JoinLit.Placement
import CertiLean.Simulation.Concrete.Call.Let
import CertiLean.Simulation.Concrete.StraightLine.UInt8DecEq

/-!
# The call of `UInt8.decEq` in `joinLit`

`decEqCall` is the `ExternCallLet` of the `let` `_x.6 := UInt8.decEq _y.4 _x.5` of `joinLit`'s
join body, over the checked program `checked` of the module: the emitter's function table entry
`decEqInformation`, which calls `UInt8.decEq` as the standard extern `lean_uint8_dec_eq`, the
emitted arguments `_y.4` and `_x.5`, and the header's internal function `lean_uint8_dec_eq`, which
`checked` defines (`uint8DecEq_mem`). Every field is computed by the kernel (`kernel_rfl`,
`decide +kernel`) from the recorded data.

`primitives` are the primitives of the top half with the modeled externs (`Source.Model.prim`)
as calls (`primitives_call`).
-/

namespace CertiLean.EndToEnd.JoinLit

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

noncomputable section

/-- The Clight functions of the calls of `joinLit`: the header's `lean_uint8_dec_eq` for
`UInt8.decEq`, with parameters `a1` and `a2`. -/
abbrev functions : Name → Option Clight.Function :=
  UInt8DecEq.functions (LP64ClightContext.sourceIdentifier "a1")
    (LP64ClightContext.sourceIdentifier "a2")

/-- The `ExternCallLet` of the `let` of `joinLit`'s join body that calls `UInt8.decEq`. -/
def decEqCall :
    ExternCallLet checked directContext lowered.function functions (testLet (.num `_x 6)) where
  name := ``UInt8.decEq
  arguments := #[.fvar (uniqFVarId 3), .fvar (uniqFVarId 4)]
  value_eq := rfl
  info := decEqInformation
  infoRequired := by kernel_rfl
  cName := "lean_uint8_dec_eq"
  callMode := rfl
  parametersPresent := by decide +kernel
  surfaceArguments := [.local "v___y_4_" .uint8, .local "v___x_5_" .uint8]
  argumentsEmission := by kernel_rfl
  resultSurfaceType := .uint8
  resultEmission := by kernel_rfl
  infoResult := by kernel_rfl
  identifier := LP64ClightContext.sourceIdentifier "lean_uint8_dec_eq"
  identifierResolution := by kernel_rfl
  function :=
    UInt8DecEqHeaderClight.function (LP64ClightContext.sourceIdentifier "a1")
      (LP64ClightContext.sourceIdentifier "a2")
  functionLookup := by simp [UInt8DecEq.functions]
  functionTypeTranslation := by kernel_rfl
  member := by
    rw [checked_input]
    exact uint8DecEq_mem
  definitionNamesNodup := by
    rw [checked_input]
    exact programCertificate.definitionNamesNodup
  identifierAbsent := by decide +kernel
  parameterCount := rfl
  argumentTypes :=
    .cons (sourceType := uint8) (surfaceType := .uint8) (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl)
      (.cons (sourceType := uint8) (surfaceType := .uint8) (by kernel_rfl) (by kernel_rfl)
        (by kernel_rfl) .nil)
  resultTranslation := by kernel_rfl

/-- The primitives of `joinLit`'s execution: those of the top half (`Source.Model.prims`), with the
modeled externs (`Source.Model.prim`) as calls. -/
def primitives : Runtime.Primitives := { Source.Model.prims with call := Source.Model.prim }

/-- The calls of `primitives` are the modeled externs. -/
theorem primitives_call : primitives.call = Source.Model.prim := rfl

end

end CertiLean.EndToEnd.JoinLit
