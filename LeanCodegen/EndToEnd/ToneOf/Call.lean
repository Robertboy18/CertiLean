/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.ToneOf.Tone
import LeanCodegen.Simulation.Concrete.Call.Let

/-!
# The compiler side of the call of `tone` in `toneOf`

`toneCall` is the `CallLet` of the `let` of `toneOf` that calls `tone`, over the checked
program `checked` of the module: the emitter's function table entry `toneInformation` of
`tone`, its global designator of type `uint32_t (uint8_t)`, the identifier `toneIdentifier`
under which `checked` defines `tone`'s lowered function, and the argument and result types.
Every field is computed by the kernel (`kernel_rfl`, `decide +kernel`) from the recorded data.
-/

namespace LeanCodegen.EndToEnd.ToneOf

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC

/-- The emitter context inside `toneOf`. -/
abbrev toneOfContext : Direct.Context :=
  FunctionContext.forDeclaration (resolved.context runtime) internalToneOfDeclaration

/-- The Clight functions of the module's declarations: the lowered functions of `tone` and
`toneOf`. -/
def functions (name : Name) : Option Clight.Function :=
  if name = ``tone then some toneLowered.function
  else if name = ``toneOf then some toneOfLowered.function
  else none

/-- The Surface C type of `tone`'s C function, `uint32_t (uint8_t)`. -/
def toneSurfaceType : Surface.CType :=
  .function .uint32 [.uint8]

/-- The `CallLet` of the `let` of `toneOf` that calls `tone`. -/
def toneCall :
    CallLet checked toneOfContext toneOfLowered.function functions internalCallLet where
  name := ``tone
  arguments := #[.fvar internalToneOfParameter.fvarId]
  value_eq := rfl
  info := toneInformation
  infoRequired := by kernel_rfl
  callMode := rfl
  referenceMode := rfl
  parametersPresent := by decide +kernel
  functionSurfaceType := toneSurfaceType
  globalEmission := by kernel_rfl
  identifier := toneIdentifier
  identifierResolution := by kernel_rfl
  function := toneLowered.function
  functionLookup := by simp [functions]
  functionTypeTranslation := by kernel_rfl
  member := toneFunction_mem
  definitionNamesNodup := by
    rw [checked_input]
    exact programCertificate.definitionNamesNodup
  identifierAbsent := by decide +kernel
  parameterCount := by kernel_rfl
  parametersNonempty := by
    intro empty
    have types := toneLowered_parameterTypes
    rw [empty] at types
    cases types
  argumentTypes := by
    rw [toneLowered_parameterTypes]
    exact .cons (sourceType := uint8) (surfaceType := .uint8) (by kernel_rfl) (by kernel_rfl)
      (by kernel_rfl) .nil
  resultSurfaceType := .uint32
  resultEmission := by kernel_rfl
  resultTranslation := by kernel_rfl

/-- The argument of the `let` of `toneOf` that calls `tone` has the type of `tone`'s parameter
(`CallParameterTypes`). -/
theorem toneCall_parameterTypes :
    ∀ d ∈ [internalToneDeclaration], d.name = toneCall.name →
      CallParameterTypes toneOfContext toneCall.arguments.toList d.params.toList :=
  CallParameterTypes.of_checkModule (by kernel_rfl)

end LeanCodegen.EndToEnd.ToneOf
