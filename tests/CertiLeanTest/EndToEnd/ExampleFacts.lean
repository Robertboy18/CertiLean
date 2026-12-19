/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.CallChain.Mid
import CertiLean.EndToEnd.DropExport.Certificate
import CertiLean.EndToEnd.FirstExport.Certificate
import CertiLean.EndToEnd.JoinLit.Certificate
import CertiLean.EndToEnd.KeepOpt.Certificate
import CertiLean.EndToEnd.MkPair32.Certificate
import CertiLean.EndToEnd.PairWith.Certificate
import CertiLean.EndToEnd.ToneOf.Certificate
import CertiLean.EndToEnd.EmptyByte.Certificate
import CertiLean.EndToEnd.ExitSeven.Certificate
import CertiLean.EndToEnd.FieldOf.Field
import CertiLean.EndToEnd.FlipLoop.Certificate
import CertiLean.EndToEnd.FlipLoop.Execution
import CertiLean.EndToEnd.ShiftLoop.Certificate
import CertiLean.EndToEnd.ShiftLoop.Execution
import CertiLean.EndToEnd.WrapOf.Execution

/-!
# Facts of the closed examples

Each example below states a fact of a closed example in the example's namespace, with the opens of
the file that stated it:

* the declaration names passed to `emitCForDecls` for `ExitSeven`, `FlipLoop`, `ShiftLoop` and
  `WrapOf`, the name of `shiftLoop`'s C function and the arity of `ExitSeven.entryPoint`, each by
  `decide +kernel` (the arity at the named derived instance `EntryPointClight.instDecidableEqMainArity`);
* the membership of `emptyByte`'s C function in the checked program, `Evaluation.Valid.mem_program`
  at `EmptyByte.lookup_identifier`;
* the run of `wrapOf`'s body on `x` under `closedPrimitives`, `WrapOf.wrapOfClosedSourceRun` with
  its final state left existential;
* the emitted-name certificates (`OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate`)
  of the lowered C functions of `leaf`, `mid`, `field` and `wrap`, for every runtime and
  continuation, from their placements, emissions and kernel-checked declaration facts;
* the parameters of the emitter context at `_start` of `FlipLoop` and `ShiftLoop`, by
  `kernel_rfl`.

These statements restate the retired declarations `ExitSeven.declarationNames_eq`,
`FlipLoop.declarationNames_eq`, `ShiftLoop.declarationNames_eq`, `WrapOf.declarationNames_eq`,
`ShiftLoop.function_name`, `ExitSeven.entryPoint_arity`, `EmptyByte.function_mem`,
`WrapOf.wrapOfClosedSourceExecution`, `CallChain.leafFunctionNames`, `CallChain.midFunctionNames`,
`FieldOf.fieldFunctionNames`, `WrapOf.wrapFunctionNames`, `FlipLoop.currentParameters_eq` and
`ShiftLoop.currentParameters_eq`, which no declaration of the library uses.
-/

namespace CertiLean.EndToEnd.ExitSeven

open Lean

/-- The declaration names passed to `emitCForDecls` are `main` and its boxed constant. -/
example : declarationNames = #[`main, `main._boxed_const_1] := by
  decide +kernel

end CertiLean.EndToEnd.ExitSeven

namespace CertiLean.EndToEnd.ExitSeven

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

/-- The generated `run_main` calls `_lean_main` with no list of arguments. The derived `DecidableEq`
instance of `EntryPointClight.MainArity` decides it; no declaration of the library uses that
instance, and type-class synthesis leaves no trace in a compiled term or an `.ilean` file, so the
example names it. -/
example : entryPoint.arity = .one :=
  @of_decide_eq_true _ (EntryPointClight.instDecidableEqMainArity _ _) (by decide +kernel)

end CertiLean.EndToEnd.ExitSeven

namespace CertiLean.EndToEnd.FlipLoop

open Lean

/-- The declaration names passed to `emitCForDecls` are `flipLoop`. -/
example : declarationNames = #[``flipLoop] := by
  decide +kernel

end CertiLean.EndToEnd.FlipLoop

namespace CertiLean.EndToEnd.ShiftLoop

open Lean

/-- The declaration names passed to `emitCForDecls` are `shiftLoop`. -/
example : declarationNames = #[``shiftLoop] := by
  decide +kernel

end CertiLean.EndToEnd.ShiftLoop

namespace CertiLean.EndToEnd.ShiftLoop

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The C name of `shiftLoop`'s function. -/
example :
    function.definition.name = "lp_certiLean_CertiLean_EndToEnd_ShiftLoop_shiftLoop" := by
  decide +kernel

end CertiLean.EndToEnd.ShiftLoop

namespace CertiLean.EndToEnd.WrapOf

open Lean

/-- The declaration names passed to `emitCForDecls` are `wrapOf` and `wrap`, in this order. -/
example : declarationNames = #[``wrapOf, ``wrap] := by
  decide +kernel

end CertiLean.EndToEnd.WrapOf

namespace CertiLean.EndToEnd.EmptyByte

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- `emptyByte`'s C function is a definition of the checked program. -/
example :
    (identifier, .function (.internal lowered.function)) ∈
      checked.input.definitions :=
  valid.mem_program Config.lp64Facts checks (mem_of_lookup lookup_identifier)

end CertiLean.EndToEnd.EmptyByte

namespace CertiLean.EndToEnd.WrapOf

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/-- The run of `wrapOf`'s body on `x` under `closedPrimitives` returns the object that `wrap`'s
body allocates, in some final state. -/
example (x : UInt32) :
    ∃ finalState,
      Exec (CertiLean.Runtime.model closedPrimitives) JoinEnv.empty (wrapOfEntryState x)
        wrapOfCode
        (.returned (wrapOutcome (Source.Model.enter (wrapOfEntryState x)) x).1 finalState) :=
  ⟨_, wrapOfClosedSourceRun x⟩

end CertiLean.EndToEnd.WrapOf

namespace CertiLean.EndToEnd.CallChain

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

noncomputable section

/-- The emitted function of `leaf`, with the emission and placement data from which its
separation from runtime helper names is derived. -/
example
    (runtime : Concrete.Runtime.Interface)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel checked runtime)
      (clightContext := LP64ClightContext.context)
      leafContext leafLowered.function where
  code := boxSomeCode boxLet
  lowered := leafLowered
  continuation := continuation
  placement := leafPlacement runtime continuation
  function_eq := rfl
  baseContext := resolved.context CallChain.runtime
  declaration := leafDeclaration
  info := leafInformation
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := leafRequireFunction_eq
  active := by decide +kernel
  value_eq := leafValue_eq
  emission := leafDefinition_eq

/-- The emitted function of `mid`, with the emission and placement data from which its
separation from runtime helper names is derived. -/
example
    (runtime : Concrete.Runtime.Interface)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel checked runtime)
      (clightContext := LP64ClightContext.context)
      midContext midLowered.function where
  code := midCode
  lowered := midLowered
  continuation := continuation
  placement := midPlacement runtime continuation
  function_eq := rfl
  baseContext := resolved.context CallChain.runtime
  declaration := midDeclaration
  info := midInformation
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := midRequireFunction_eq
  active := by decide +kernel
  value_eq := midValue_eq
  emission := midDefinition_eq

end

end CertiLean.EndToEnd.CallChain

namespace CertiLean.EndToEnd.FieldOf

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

noncomputable section

/-- The emitted function of `field`, with the emission and placement data from which its
separation from runtime helper names is derived. -/
example
    (runtime : Concrete.Runtime.Interface)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel checked runtime)
      (clightContext := LP64ClightContext.context)
      fieldContext fieldLowered.function where
  code := fieldCode
  lowered := fieldLowered
  continuation := continuation
  placement := fieldPlacement runtime continuation
  function_eq := rfl
  baseContext := resolved.context FieldOf.runtime
  declaration := fieldDeclaration
  info := fieldInformation
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := fieldRequireFunction_eq
  active := by decide +kernel
  value_eq := fieldValue_eq
  emission := fieldDefinition_eq

end

end CertiLean.EndToEnd.FieldOf

namespace CertiLean.EndToEnd.WrapOf

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

noncomputable section

/-- The emitted function of `wrap`, with the emission and placement data from which its
separation from runtime helper names is derived. -/
example
    (runtime : Concrete.Runtime.Interface)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel checked runtime)
      (clightContext := LP64ClightContext.context)
      wrapContext wrapLowered.function where
  code := boxSomeCode boxLet
  lowered := wrapLowered
  continuation := continuation
  placement := wrapPlacement runtime continuation
  function_eq := rfl
  baseContext := resolved.context WrapOf.runtime
  declaration := wrapDeclaration
  info := wrapInformation
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := wrapRequireFunction_eq
  active := by decide +kernel
  value_eq := wrapValue_eq
  emission := wrapDefinition_eq

end

end CertiLean.EndToEnd.WrapOf

namespace CertiLean.EndToEnd.FlipLoop

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge (fvarId_eq_of_name_eq)
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd.LoopParameters

/-- The parameters of the emitter context at `_start` are `b` and `x`. -/
example :
    directContext.currentParameters.toList = [bParameter, xParameter] := by
  kernel_rfl

end CertiLean.EndToEnd.FlipLoop

namespace CertiLean.EndToEnd.ShiftLoop

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge (fvarId_eq_of_name_eq)
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd.LoopParameters

/-- The parameters of the emitter context at `_start` are `b`, `x` and `y`. -/
example :
    directContext.currentParameters.toList = [bParameter, xParameter, yParameter] := by
  kernel_rfl

end CertiLean.EndToEnd.ShiftLoop

namespace CertiLean.EndToEnd

#guard DropExport.recording.output.toOption == some DropExport.output
#guard FirstExport.recording.output.toOption == some FirstExport.output
#guard JoinLit.recording.output.toOption == some JoinLit.output
#guard KeepOpt.recording.output.toOption == some KeepOpt.output
#guard MkPair32.recording.output.toOption == some MkPair32.output
#guard PairWith.recording.output.toOption == some PairWith.output
#guard ToneOf.recording.output.toOption == some ToneOf.output

end CertiLean.EndToEnd
