/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.EndToEnd.ToneOf.Execution
import LeanCodegen.EndToEnd.Entry

/-!
# The `int (void)` entry of `toneOf` and its run from every initial state

`entryFunction` is the Clight function of

    int lean_codegen_entry(void) { $3 = toneOf((uint8_t) 1); return $3; }

(`EntryPointClight.callEntry` of `toneOf`'s function on the scalar `1`), and `entryChecked` is
the checked program `checked` of `tone` and `toneOf` with `entryFunction` appended under the
fresh identifier `entryIdentifier` and made its `main` (`EndToEnd.entryProgram`).

`entry_runs`: for every runtime interface, every initial state of `entryChecked` (the call of
`main` in `ClightSemantics.InitialState`) runs to the final state with result `20`
(`toneWord 1`). It is one application of `EndToEnd.entryProgram_runs` to `returns`, the call of
`toneOf` on `1` in `checked`.
-/

namespace LeanCodegen.EndToEnd.ToneOf

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.EmitC.EntryPointClight

/-- The identifier of the entry, `lean_codegen_entry`. -/
def entryIdentifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier "lean_codegen_entry"

/-- `int lean_codegen_entry(void) { $3 = toneOf((uint8_t) 1); return $3; }`. -/
def entryFunction : Clight.Function :=
  callEntry toneOfIdentifier (LP64ClightContext.freshIdentifier 0) toneOfLowered.function [.uint8 1]

/-- `checked` with `entryFunction` appended at `entryIdentifier` as its `main`. -/
def entryChecked : CheckedProgram :=
  entryProgram checked entryIdentifier entryFunction

/-- `entryIdentifier` names no definition of `assembled`. -/
theorem entryIdentifier_fresh : entryIdentifier ∉ assembled.definitions.map Prod.fst := by
  decide +kernel

/-- The names of the definitions of `assembled` are distinct. -/
theorem assembled_namesNodup : (assembled.definitions.map Prod.fst).Nodup := by
  decide +kernel

/-- **The entry program runs from every initial state to the return of `20`.**

For every runtime interface and every initial state of `entryChecked`
(`ClightSemantics.InitialState`: the call of its `main`, the entry, with no arguments and the
empty continuation, at the initial memory of the program), the Clight steps of
`clightModel entryChecked runtime` at `Clight1FunctionEntry` reach a final state
(`ClightSemantics.FinalState`) with result `20`, `toneWord 1`.

The program declares the external functions of the `lean.h` header slice, as `assembled` does,
and calls none of them: every call of the run is internal (the entry calls `toneOf`, and `toneOf`
calls `tone`); no premise on the runtime interface is used. The traces of the run are not
stated. One application of `EndToEnd.entryProgram_runs`. -/
theorem entry_runs (runtime : Concrete.Runtime.Interface)
    (state : ClightSemantics.State (clightModel entryChecked runtime))
    (initial :
      ClightSemantics.InitialState (clightModel entryChecked runtime) entryChecked.input state) :
    ∃ traces final,
      ClightSemantics.Steps (clightModel entryChecked runtime)
        (Clight1FunctionEntry entryChecked runtime) state traces final ∧
      ClightSemantics.FinalState (clightModel entryChecked runtime) final 20 :=
  entryProgram_runs (result := .uint32 20) (size := .i32) (signedness := .unsigned)
    (attr := Clight.noAttr)
    (fun runtime memory continuation => returns runtime (v := 1) (by decide) memory continuation)
    (checked_input ▸ toneOfFunction_mem) (checked_input ▸ assembled_namesNodup)
    (checked_input ▸ entryIdentifier_fresh) (by kernel_rfl) (by kernel_rfl) rfl runtime state
    initial

end LeanCodegen.EndToEnd.ToneOf
