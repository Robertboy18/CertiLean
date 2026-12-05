/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import BridgeWrapOf
import LeanCodegen.EndToEnd.CallChain.IncludesFor

/-!
# The CallChain field entry for the Rocq composition (a second program that calls the runtime)

`EndToEnd.CallChain.checked` is the program of `top x := mid x`, `mid x := leaf x` and
`leaf x := some x` (`x : UInt8`): the C function of `top` calls the one of `mid`, which calls
the one of `leaf`, which boxes `x` with the header's inline `lean_box` and calls two external
functions of the generated runtime (`lean_alloc_ctor`, `lean_ctor_set`). Its entry reads field
`0` of the object that the call returns:
`int lean_codegen_entry(void) { $3 = top(x); return lean_unbox(lean_ctor_get($3, 0)); }`
(`EntryPointClight.callFieldEntry`). It is the second program with a field entry, after
`WrapOfEntryStatement.lean` (BridgeWrapOf), whose literal externals and rule table it uses.

This file is compiled outside the Lake build, as `WrapOfEntryStatement.lean` is (compose/run.sh,
which checks the axioms of its theorems and that the closure of `FieldRunsOfRulesOn` is
refused-free). CallChain's C export (CallChainWrap.c) has its Rocq table theorem
and route in ExportTables.v; its names table and the export simulation are not written.

* `callChainInput`, `topCallee`, `topClight`: the input of `checked`, the identifier of `top`'s C
  function and that function, as literals of `RocqExport.assembled?` (`callChain_checked_input`,
  `top_identifier` and `top_lowered_function`: one application each of the general
  `BridgeGeneralEntry.input_of_assembled` and `function_of_assembled`).
* `topFieldMain x`: the entry function on the byte `x`.
* `TopFieldRunsAt runtime`: at every byte `x`, `BridgeGeneralEntry.MainRunsAt` at
  `callChainInput`, `lean_codegen_entry`, `topFieldMain x`, the result `x.toUInt32` and
  `runtime`.
* `topFieldRuns`: Lean's kernel proves `TopFieldRunsAt runtime` at every runtime interface
  `runtime` with `EndToEnd.CallChain.IncludesFor runtime ids` (the helper contracts at the two
  external functions), from `EndToEnd.CallChain.topEntry_runs`. One program, every byte, every
  runtime interface with `IncludesFor`.
* `CallChainExternal`: CallChain's two externals as BridgeWrapOf's literals (`calledExternal_iff`:
  `EndToEnd.CallChain.CalledExternal` is it).
* `FieldRunsOfRulesOn` and its proof `fieldRunsOfRulesOn`: at every runtime interface with the
  table's rules at `CallChainExternal` (`BridgeWrapOf.RulesOn CallChainExternal`),
  `TopFieldRunsAt` (`topFieldRuns` at `BridgeWrapOf.includesOn_of_externalRules`). One program,
  every byte.
-/

namespace BridgeCallChain

open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC.EntryPointClight

/-- CallChain's assembled program as a literal, from `RocqExport.assembled?` (the certificate's
own definitions are noncomputable). -/
kernel_eval callChainInput : Clight.ProgramInput :=
  EndToEnd.RocqExport.assembled? EndToEnd.Config.lp64 EndToEnd.CallChain.recording

/-- The input of CallChain's checked program is `callChainInput` (`input_of_assembled`). -/
theorem callChain_checked_input : EndToEnd.CallChain.checked.input = callChainInput :=
  BridgeGeneralEntry.input_of_assembled EndToEnd.CallChain.evaluation_eq EndToEnd.CallChain.valid
    EndToEnd.CallChain.checks callChainInput_eq

/-- The C name of `top`'s function. -/
theorem top_function_name : EndToEnd.CallChain.topFunction.definition.name =
    "lp_leanCodegen_LeanCodegen_EndToEnd_CallChain_top" := by
  decide +kernel

/-- `top`'s identifier as a literal. -/
kernel_eval +compile topCallee : Clight.Ident :=
  EmitC.LP64ClightContext.sourceIdentifier "lp_leanCodegen_LeanCodegen_EndToEnd_CallChain_top"

theorem top_identifier : EndToEnd.CallChain.topIdentifier = topCallee := by
  show EmitC.LP64ClightContext.sourceIdentifier EndToEnd.CallChain.topFunction.definition.name =
    topCallee
  rw [← topCallee_eq, top_function_name]

/-- `top`'s Clight function as a literal: the internal function under `topCallee`. -/
kernel_eval topClight : Clight.Function :=
  (EndToEnd.RocqExport.assembled? EndToEnd.Config.lp64 EndToEnd.CallChain.recording).bind
    (BridgeGeneralEntry.internalFunction topCallee)

theorem top_lowered_function : EndToEnd.CallChain.topLowered.function = topClight :=
  BridgeGeneralEntry.function_of_assembled EndToEnd.CallChain.evaluation_eq EndToEnd.CallChain.valid
    EndToEnd.CallChain.checks
    (by rw [← top_identifier]; exact EndToEnd.CallChain.lookup_topIdentifier) topClight_eq

/-- The entry `int lean_codegen_entry(void) { $3 = top(x); return
lean_unbox(lean_ctor_get($3, 0)); }` on the byte `x`. -/
noncomputable def topFieldMain (x : UInt8) : Clight.Function :=
  callFieldEntry topCallee BridgeShortPath.entryTemp topClight [.uint8 x] 0

/-- At every byte `x`, every initial state at `runtime` of every checked program whose input is
`callChainInput` with `topFieldMain x` appended as `main` at `lean_codegen_entry` runs to a final
state with result `x.toUInt32` (`BridgeGeneralEntry.MainRunsAt`). -/
def TopFieldRunsAt (runtime : Concrete.Runtime.Interface) : Prop :=
  ∀ x : UInt8, BridgeGeneralEntry.MainRunsAt callChainInput BridgeShortPath.entryIdentifier
    (topFieldMain x) x.toUInt32 runtime

/-- Lean's kernel proves `TopFieldRunsAt` at every runtime interface with
`EndToEnd.CallChain.IncludesFor`: `EndToEnd.CallChain.topEntry_runs` at the literals. -/
theorem topFieldRuns {runtime : Concrete.Runtime.Interface} {ids}
    (includes : EndToEnd.CallChain.IncludesFor runtime ids) : TopFieldRunsAt runtime := by
  intro x
  have fresh : BridgeShortPath.entryIdentifier ∉
      EndToEnd.CallChain.checked.input.definitions.map Prod.fst := by
    rw [callChain_checked_input]
    decide +kernel
  have runs := EndToEnd.CallChain.topEntry_runs runtime ids includes x
    (temp := BridgeShortPath.entryTemp) fresh
  rw [callChain_checked_input, top_identifier, top_lowered_function] at runs
  exact runs

/-- CallChain's two externals as BridgeWrapOf's literals, the keys of the table's second and
third entries: the predicate `EndToEnd.CallChain.CalledExternal` without
`LP64ClightContext.context`. -/
def CallChainExternal (external : Clight.ExternalFunction) : Prop :=
  external = BridgeWrapOf.allocCtorExternal ∨ external = BridgeWrapOf.ctorSetExternal

/-- `EndToEnd.CallChain.CalledExternal` is `CallChainExternal`, by the two literals' equations. -/
theorem calledExternal_iff {external : Clight.ExternalFunction} :
    EndToEnd.CallChain.CalledExternal external ↔ CallChainExternal external := by
  simp only [EndToEnd.CallChain.CalledExternal, CallChainExternal,
    BridgeWrapOf.allocCtorExternal_eq, BridgeWrapOf.ctorSetExternal_eq]

/-- **The general run statement at CallChain**: at every runtime interface with the table's
rules at CallChain's externals (`BridgeWrapOf.RulesOn CallChainExternal`), every byte runs. Over
the literals. -/
def FieldRunsOfRulesOn : Prop :=
  ∀ runtime : Concrete.Runtime.Interface, BridgeWrapOf.RulesOn CallChainExternal runtime →
    TopFieldRunsAt runtime

/-- Lean's kernel proves `FieldRunsOfRulesOn`: `topFieldRuns` at
`BridgeWrapOf.includesOn_of_externalRules` at `EndToEnd.CallChain.CalledExternal`. -/
theorem fieldRunsOfRulesOn : FieldRunsOfRulesOn := fun _ rules =>
  topFieldRuns (ids := EndToEnd.dispatcherIds)
    (BridgeWrapOf.includesOn_of_externalRules (fun entry member called => rules entry member
      (calledExternal_iff.1 called)) EndToEnd.CallChain.checked _)

end BridgeCallChain

#print axioms BridgeCallChain.callChain_checked_input
#print axioms BridgeCallChain.top_lowered_function
#print axioms BridgeCallChain.topFieldRuns
#print axioms BridgeCallChain.fieldRunsOfRulesOn
