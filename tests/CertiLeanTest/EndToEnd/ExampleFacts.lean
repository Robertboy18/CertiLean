/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.EmptyByte.Certificate
import CertiLean.EndToEnd.ExitSeven.Certificate
import CertiLean.EndToEnd.FlipLoop.Certificate
import CertiLean.EndToEnd.ShiftLoop.Certificate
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
  its final state left existential.

These statements restate the retired theorems `ExitSeven.declarationNames_eq`,
`FlipLoop.declarationNames_eq`, `ShiftLoop.declarationNames_eq`, `WrapOf.declarationNames_eq`,
`ShiftLoop.function_name`, `ExitSeven.entryPoint_arity`, `EmptyByte.function_mem` and
`WrapOf.wrapOfClosedSourceExecution`, which no declaration of the library uses.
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
