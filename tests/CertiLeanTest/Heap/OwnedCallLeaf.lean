/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Covered.LeafModule
import CertiLeanTest.Heap.OwnedCallCovered
import CertiLean.Tactic.Axioms

/-!
# The signatures of a covered module with big-number leaves at the header program

Scope: `CoveredLeafModule.exists_of_header` at the module `Heap.OwnedCall` (one example).

* `fieldOfOwned_leafModule`: at the checked program of the replacement runtime header, its data
  runtime and the primitives with the partial applications at the arities of `fieldDeclarations`,
  the checks of `fieldDeclarations_premises` (no extern `let`, so `checkLeafBody` at 0 extern
  `let`s, which is `checkCoveredBody`) build signatures at cost 0 that make the module a
  `CoveredLeafModule` at the empty extern function map and `MpzTied ghost entry`, for every ghost
  of the route at every entry world (`MpzGhost.withWord entry entryHeap` is one).
* `fieldOfOwned_leafEntryRefines`: at the headed ghost of `MpzGhost.withMalloc` at the world
  `BlockAllocation.entry .one`, those signatures have the claim of the covered route
  `CoveredEntryRefines` (`CoveredLeafModule.coveredEntryRefines`). The premise `ops` of an extern
  map with an operation has its instance in `Header/NatArithLeaf.lean` (`natAdd_leafExterns`), and
  an accepted extern `let` in `Heap/CoveredLeafCheck.lean` (`sum_accepted`).
-/

namespace CertiLeanTest.Heap.OwnedCallLeaf

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLeanTest.Heap.OwnedCall
open CertiLeanTest.Heap.OwnedCallCovered (moduleTarget basePrimitives fieldDeclarations_premises)

/-- **`Heap.OwnedCall` is a covered module with big-number leaves at the header program (one
example).** For every ghost `ghost` of the route at every entry world `entry`, some signatures
that map `field` and `fieldOfOwned` to callees of their declarations at cost 0 make
`fieldDeclarations` a `CoveredLeafModule` at the empty extern function map and
`MpzTied ghost entry` (`CoveredLeafModule.exists_of_header`, the checks of
`fieldDeclarations_premises` at 0 extern `let`s). -/
theorem fieldOfOwned_leafModule (ghost : MpzGhost) (entry : BlockAllocation) [ghost.Route entry] :
    ∃ signatures : Name → Option (CountedSignature programCertificate checked
        (DataRuntime EndToEnd.dispatcherBase checked
          Program.GeneratedMainInlineHeader.identifiers.projection)),
      CoveredLeafModule Program.GeneratedMainInlineHeader.identifiers.projection basePrimitives
          fieldDeclarations (fun _ => none)
          (fun allocation state memory =>
            MpzTied ghost entry allocation state memory ∧ True)
          signatures ∧
        ∀ d ∈ fieldDeclarations, ∃ signature, signatures d.name = some signature ∧
          signature.callee.declaration = d ∧ signature.cost = 0 := by
  obtain ⟨callees, nodup, mapped, primitive, distinct⟩ := fieldDeclarations_premises
  exact (CoveredLeafModule.exists_of_header false programCertificate []
    EndToEnd.Config.lp64InlineClosureFacts.header_eq (GlobalInfo.ofDecls fieldDeclarations)
    (DataRuntimeIncludes.dataRuntime EndToEnd.dispatcherBase _ _) {}
    { targets := [moduleTarget] } { targets := [] } (fun _ => 0) (ghost := ghost) (entry := entry)
    (tie := fun _ _ _ => True)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ lookup => by cases lookup)
    (fun d member => (callees d member).imp fun _ checks =>
      ⟨checks.1, checks.2.1, checks.2.2.1, checks.2.2.2.imp fun _ ⟨budget, within, body⟩ =>
        ⟨budget, 0, within, body⟩⟩)
    nodup mapped primitive distinct).imp
    fun _ facts => ⟨facts.1, fun d member => (facts.2.1 d member).imp fun _ named =>
      ⟨named.1, named.2.1, named.2.2.1⟩⟩

/-- **`Heap.OwnedCall` has the claim of the covered route through the leaf route (one example).**
At the headed ghost of `MpzGhost.withMalloc (BlockAllocation.entry .one) entryHeap`, a ghost of the
route (`MpzGhost.mallocHeaded_route`), the signatures of `fieldOfOwned_leafModule` map `field` and
`fieldOfOwned` to callees of their declarations at cost 0 with `CoveredEntryRefines`
(`CoveredLeafModule.coveredEntryRefines`). -/
theorem fieldOfOwned_leafEntryRefines (entryHeap : CertiLean.Runtime.Heap) :
    ∃ signatures : Name → Option (CountedSignature programCertificate checked
        (DataRuntime EndToEnd.dispatcherBase checked
          Program.GeneratedMainInlineHeader.identifiers.projection)),
      ∀ d ∈ fieldDeclarations, ∃ signature, signatures d.name = some signature ∧
        signature.callee.declaration = d ∧ signature.cost = 0 ∧
        CoveredEntryRefines Program.GeneratedMainInlineHeader.identifiers.projection
          basePrimitives fieldDeclarations d.name signature :=
  have route := MpzGhost.mallocHeaded_route (BlockAllocation.entry .one) entryHeap
  (fieldOfOwned_leafModule (MpzGhost.withMalloc (BlockAllocation.entry .one) entryHeap).headed
      (BlockAllocation.entry .one)).imp fun _ facts d member => (facts.2 d member).imp
    fun _ named => ⟨named.1, named.2.1, named.2.2,
      facts.1.coveredEntryRefines route.framed named.1⟩

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms fieldOfOwned_leafModule fieldOfOwned_leafEntryRefines

end CertiLeanTest.Heap.OwnedCallLeaf
