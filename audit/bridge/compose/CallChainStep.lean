/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import BridgeCallChain

/-!
# CallChain's field entry for the Rocq composition: what a Rocq file imports of it

`BridgeCallChain` (compose/CallChainEntryStatement.lean) states the run of CallChain's field
entry (`top x := mid x`, `mid x := leaf x`, `leaf x := some x`, `x : UInt8`) at every runtime
interface with the table's rules at CallChain's two externals, `lean_alloc_ctor` and
`lean_ctor_set` (`FieldRunsOfRulesOn`), and Lean's kernel proves it. This module adds the
statement in the form of `BridgeWrapOf.FieldRunsOfRules`, the one the Rocq side takes, and the
theorem `sound` whose export compose/callchain-table.sh imports on top of Bridge.ImportStep
(delta.py: every declaration the step already declares is the same there and is left out). No
proof is imported: compose/callchain-table.sh binds `fieldRunsOfRules` to `FieldRunsOfRules`
(bind_statement.py), as compose/run.sh binds `BridgeWrapOf.fieldRunsOfRules`.

* `FieldRunsOfRules`: at every runtime interface with the rules of `lean_box_uint32`,
  `lean_alloc_ctor` and `lean_ctor_set` (`BridgeWrapOf.BoxRule`, `AllocRule`, `SetRule`, the
  premises of `BridgeWrapOf.FieldRunsOfRules`), every byte runs (`BridgeCallChain.TopFieldRunsAt`).
* `fieldRunsOfRules`: Lean's kernel proves it: `BridgeCallChain.fieldRunsOfRulesOn` at the three
  rules, by `BridgeWrapOf.rulesOn_calledExternal` (CallChain's two externals are two of WrapOf's
  three). The rule of `lean_box_uint32`, which CallChain does not call, is a premise so that the
  Rocq side meets it as it meets WrapOf's (ContractEntry.contract_box_rule).
* `sound`: `True`, at `callChainInput`, `topFieldMain` and `FieldRunsOfRules`: its export is the
  closure of those three, the constants that compose/CallChainTable.v names.
-/

namespace BridgeCallChainStep

open LeanCodegen LeanCodegen.CompCert.V318

/-- At every runtime interface with the rules of the three externals of `BridgeWrapOf`'s
statement, every byte runs: `BridgeWrapOf.FieldRunsOfRules` at CallChain. -/
def FieldRunsOfRules : Prop :=
  ∀ runtime : Concrete.Runtime.Interface, BridgeWrapOf.BoxRule runtime →
    BridgeWrapOf.AllocRule runtime → BridgeWrapOf.SetRule runtime →
    BridgeCallChain.TopFieldRunsAt runtime

/-- Lean's kernel proves `FieldRunsOfRules`: `BridgeCallChain.fieldRunsOfRulesOn` with the table's
rules at CallChain's externals from `BridgeWrapOf.rulesOn_calledExternal` (each of the two is one
of WrapOf's three, `BridgeWrapOf.calledExternal_iff`). -/
theorem fieldRunsOfRules : FieldRunsOfRules := fun runtime box alloc set =>
  BridgeCallChain.fieldRunsOfRulesOn runtime (fun entry member called =>
    BridgeWrapOf.rulesOn_calledExternal box alloc set entry member
      (BridgeWrapOf.calledExternal_iff.2 (Or.inr called)))

/-- The export root of compose/callchain-table.sh: `True`, at the literals `callChainInput` and
`topFieldMain` and the statement `FieldRunsOfRules`. -/
theorem sound : True :=
  (fun (_ : Clight.ProgramInput) (_ : UInt8 → Clight.Function) (_ : Prop) => trivial)
    BridgeCallChain.callChainInput BridgeCallChain.topFieldMain FieldRunsOfRules

end BridgeCallChainStep

#print axioms BridgeCallChainStep.fieldRunsOfRules
#print axioms BridgeCallChainStep.sound
