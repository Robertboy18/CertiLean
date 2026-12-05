/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.EmptyByte.Certificate
import LeanCodegen.EndToEnd.ExitSeven.Certificate
import LeanCodegen.EndToEnd.FlipLoop.Source
import LeanCodegen.EndToEnd.ShiftLoop.Certificate
import LeanCodegen.EndToEnd.WrapOf.Execution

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

namespace LeanCodegen.EndToEnd.ExitSeven

open Lean

/-- The declaration names passed to `emitCForDecls` are `main` and its boxed constant. -/
example : declarationNames = #[`main, `main._boxed_const_1] := by
  decide +kernel

end LeanCodegen.EndToEnd.ExitSeven

namespace LeanCodegen.EndToEnd.ExitSeven

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain

/-- The generated `run_main` calls `_lean_main` with no list of arguments. The derived `DecidableEq`
instance of `EntryPointClight.MainArity` decides it; no declaration of the library uses that
instance, and type-class synthesis leaves no trace in a compiled term or an `.ilean` file, so the
example names it. -/
example : entryPoint.arity = .one :=
  @of_decide_eq_true _ (EntryPointClight.instDecidableEqMainArity _ _) (by decide +kernel)

end LeanCodegen.EndToEnd.ExitSeven

namespace LeanCodegen.EndToEnd.FlipLoop

open Lean

/-- The declaration names passed to `emitCForDecls` are `flipLoop`. -/
example : declarationNames = #[``flipLoop] := by
  decide +kernel

end LeanCodegen.EndToEnd.FlipLoop

namespace LeanCodegen.EndToEnd.ShiftLoop

open Lean

/-- The declaration names passed to `emitCForDecls` are `shiftLoop`. -/
example : declarationNames = #[``shiftLoop] := by
  decide +kernel

end LeanCodegen.EndToEnd.ShiftLoop

namespace LeanCodegen.EndToEnd.ShiftLoop

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/-- The C name of `shiftLoop`'s function. -/
example :
    function.definition.name = "lp_leanCodegen_LeanCodegen_EndToEnd_ShiftLoop_shiftLoop" := by
  decide +kernel

end LeanCodegen.EndToEnd.ShiftLoop

namespace LeanCodegen.EndToEnd.WrapOf

open Lean

/-- The declaration names passed to `emitCForDecls` are `wrapOf` and `wrap`, in this order. -/
example : declarationNames = #[``wrapOf, ``wrap] := by
  decide +kernel

end LeanCodegen.EndToEnd.WrapOf

namespace LeanCodegen.EndToEnd.EmptyByte

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/-- `emptyByte`'s C function is a definition of the checked program. -/
example :
    (identifier, .function (.internal lowered.function)) ∈
      checked.input.definitions :=
  valid.mem_program Config.lp64Facts checks (mem_of_lookup lookup_identifier)

end LeanCodegen.EndToEnd.EmptyByte

namespace LeanCodegen.EndToEnd.WrapOf

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement

/-- The run of `wrapOf`'s body on `x` under `closedPrimitives` returns the object that `wrap`'s
body allocates, in some final state. -/
example (x : UInt32) :
    ∃ finalState,
      Exec (LeanCodegen.Runtime.model closedPrimitives) JoinEnv.empty (wrapOfEntryState x)
        wrapOfCode
        (.returned (wrapOutcome (Source.Model.enter (wrapOfEntryState x)) x).1 finalState) :=
  ⟨_, wrapOfClosedSourceRun x⟩

end LeanCodegen.EndToEnd.WrapOf
