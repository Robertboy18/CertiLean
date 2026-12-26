/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Covered.LeafModule
import CertiLeanTest.Heap.CheckedDecRun
import CertiLean.Tactic.Axioms

/-!
# The claim of the leaf route at the runtime with the Nat contracts, at a recorded input

Scope: `Closing.Input.leafEntryRefines_selected` at the recorded input of `dropOption`
(`Heap.CheckedDecRun`), one example.

* `dropOption_leafEntryRefines`: at the inline-closure header of `dropOption`, the empty selection
  of Nat operations, the runtime `Closing.Input.headerLeafRuntime` at every table of digits and
  every entry heap, and the
  profile `BodyProfile.headerContractAt` at the data rules of `contractLayer_extend_includes`, the
  module of that one input has a counted signature of `dropOption` with its declaration, its
  Clight function and cost 0 at which `CoveredEntryRefines` holds. Its body, a `dec` of the owned
  `Option` parameter followed by the return of the scalar parameter, passes `checkLeafBodyAt true`
  (the check that also takes projection `let`s in front) at 0 `let`s in front with fuel 2 and
  budget 0 (one kernel evaluation). The premises of a nonempty
  selection have their instances in `Header/NatArithLeaf.lean` (`natAdd_selectedExterns`).
-/

namespace CertiLeanTest.EndToEnd.LeafEntrySelected

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd
open CertiLeanTest.Heap.CheckedDecRun

/-- **`dropOption` has the claim of the covered route at the runtime of the leaf route (one
example).** For every table of digits and every entry heap, at `Closing.Input.headerLeafRuntime` of the recorded input of
`dropOption`, the module of that one input has a counted signature of `dropOption` with its
declaration, its Clight function and cost 0 at which `CoveredEntryRefines` holds
(`Closing.Input.leafEntryRefines_selected` at the empty selection). -/
theorem dropOption_leafEntryRefines (digits : DigitTable) (entryHeap : CertiLean.Runtime.Heap) :
    ∃ signature : CountedSignature dropOption.certified.input.programCertificate
        (dropOption.certified.input.headerProgram dropOption.certified.inline_closure)
        (dropOption.certified.input.headerLeafRuntime dropOption.certified.inline_closure
          digits entryHeap),
      signature.callee.declaration = dropOption.certified.input.declaration ∧
        signature.callee.lowered.function = dropOption.certified.input.function ∧
        signature.cost = 0 ∧
        CoveredEntryRefines Program.GeneratedMainInlineHeader.identifiers.projection
          (Source.Model.prims.withPartialApply
            (GlobalInfo.ofDecls [dropOption.certified.input.declaration]))
          [dropOption.certified.input.declaration] dropOption.certified.input.declaration.name
          signature := by
  have nodup : ([dropOption.certified.input].map (·.declaration.name)).Nodup := by decide +kernel
  exact Closing.Input.leafEntryRefines_selected dropOption.certified.input
    dropOption.certified.inline_closure true (members := [dropOption.certified.input]) (selected := [])
    (by decide) (fun _ mem => nomatch mem) digits entryHeap
    (BodyProfile.headerContractAt dropOption.certified.input dropOption.certified.inline_closure
      (GlobalInfo.ofDecls [dropOption.certified.input.declaration]) rfl
      (Tactic.Header.NatArithRun.contractLayer_extend_includes
        (DataRuntimeIncludes.dataRuntime EndToEnd.dispatcherBase _ _) _).1)
    {} {} (fun _ => 0) (fun _ _ _ mem => nomatch mem)
    (List.forall_mem_cons.mpr ⟨⟨dropOption.certified.ready.callee _ _, rfl, rfl,
      (Closing.moduleFunctions_of_mem nodup (List.Mem.head _)).trans rfl, 2, 0, 0, Nat.le_refl _,
      by validate_rfl⟩, List.forall_mem_nil _⟩)
    (by decide +kernel) nodup (by decide +kernel) dropOption.certified.input (List.Mem.head _)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms dropOption_leafEntryRefines

end CertiLeanTest.EndToEnd.LeafEntrySelected
