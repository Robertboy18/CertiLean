/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Covered.LeafModule
import CertiLeanTest.Heap.OwnedCallCovered
import CertiLean.Tactic.Axioms
import CertiLean.Contract.Owned.Costs
import CertiLean.Simulation.Concrete.Heap.OwnedFlowCheck
import CertiLeanTest.Heap.ResetCell

section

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

end

section

/-!
# Instances of the costs of the owned-locals flow of a module

* `module_costsTable`: in the module `[f, g]` with `g p := inc p; dec[ref] p; return p` and
  `f p := let y := g p; return y`, `OwnedFlow.costsTable?` finds `g` (headroom 1) in its first round
  and `f` (the cost 1 of its call of `g`) in the second.
* `module_costsCheck`: `OwnedFlow.costsCheck` accepts those costs, and
  `module_moduleCostsCheck`: `OwnedFlow.moduleCostsCheck` accepts the module.
* `self_costsTable`: a declaration whose `let` calls itself has no table.
* `module_moduleCallTypesCheck`: `OwnedFlow.moduleCallTypesCheck` accepts the module in a context
  that gives every local the object type; `untyped_moduleCallTypesCheck`: it rejects the module in a
  context that gives no local a type.

Each instance is one module; the check and its soundness hold for every module.
-/

namespace CertiLeanTest.Heap.OwnedCosts

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The owned object parameter `name`. -/
def owned (name : Name) : Param .impure where
  fvarId := .mk name
  binderName := name
  type := ImpureType.object
  borrow := false

/-- The declaration `name` with one owned object parameter `p` and the code `code`. -/
def unary (name : Name) (code : Code .impure) : Decl .impure where
  toSignature := { name, levelParams := [], type := ImpureType.object, params := #[owned `p] }
  value := .code code
  recursive := false
  inlineAttr? := none

/-- `let y := callee p`. -/
def callLet (callee : Name) : LetDecl .impure where
  fvarId := .mk `y
  binderName := `y
  type := ImpureType.object
  value := .fap callee #[.fvar (.mk `p)]

/-- `let y := callee p; return y`. -/
def callOf (callee : Name) : Code .impure :=
  .let (callLet callee) (.return (.mk `y))

/-- `g p := inc p; dec[ref] p; return p` (headroom 1) and `f p := let y := g p; return y`, the
caller first. -/
def module : List (Decl .impure) :=
  [unary `f (callOf `g),
    unary `g (.inc (.mk `p) 1 true false (.dec (.mk `p) 1 true false none (.return (.mk `p))))]

/-- The table: `g` in the first round with its headroom 1, then `f` with the cost 1 of its call. -/
theorem module_costsTable : OwnedFlow.costsTable? module 4 = some [(`g, 1), (`f, 1)] := by
  decide +kernel

/-- The check accepts the costs of the table. -/
theorem module_costsCheck :
    OwnedFlow.costsCheck module (OwnedFlow.costsOfTable [(`g, 1), (`f, 1)]) 4 = true := by
  decide +kernel

/-- The table that `OwnedFlow.costsTable?` finds passes the check. -/
theorem module_moduleCostsCheck : OwnedFlow.moduleCostsCheck module 4 = true := by decide +kernel

/-- A `let` call of a declaration of itself has no costs: they add up. -/
theorem self_costsTable : OwnedFlow.costsTable? [unary `h (callOf `h)] 4 = none := by decide +kernel

/-- The emitter context at the LP64 target whose locals have the type `localType`. -/
def context (localType : FVarId → Option Expr) : Direct.Context where
  localName := fun _ => none
  localType := localType
  functionInfo := fun _ => none
  joinInfo := fun _ => none
  currentFunction := `f
  currentParameters := #[]
  closureMaxArgs := 16
  target := .lp64
  targetValid := by simp [Surface.TargetModel.Valid, Surface.TargetModel.lp64,
    Surface.IntegerModel.Valid, Surface.IntegerModel.lp64]
  inlineExpansion := fun _ _ _ => none

/-- With every local of the object type, the argument `p` of the call of `g` in `f` has the type
of the parameter of `g`. -/
theorem module_moduleCallTypesCheck :
    OwnedFlow.moduleCallTypesCheck (context fun _ => some ImpureType.object) module = true := by
  decide +kernel

/-- With no local typed, the argument `p` of the call of `g` in `f` has no type. -/
theorem untyped_moduleCallTypesCheck :
    OwnedFlow.moduleCallTypesCheck (context fun _ => none) module = false := by
  decide +kernel

end CertiLeanTest.Heap.OwnedCosts

end

section

/-!
# Instances of the owned locals along the code

The state is `twoCell` (`CertiLeanTest.Ownership.Invariant`): the local `p` reads `.heap 0`, the
object `outerCell` at 0 has count 1 and the one field `.heap 1`, and the object `cell` at 1 has
count 1 and no field.

* `projectThenDec_ownedFlow`: the body `let z := oproj[0] p; inc z; dec[ref] p; return z` has an
  `OwnedFlow` from the owned local `p` with headroom 1, from `ownedFlowCheck`: the projection keeps
  `[p]`, `inc z` owns `z` and `dec p` drops `p`.
* `twoCell_boxed`: the owned local `p` of `twoCell` holds no unboxed scalar, in every context.
* `twoCell_holds`: `OwnedFlow.Holds` of that body at `twoCell`, in every context.
* `dropThenUnreach_holds` and `dropP_decrementReady`: at `dec[ref] p; unreach` from `twoCell`, `p`
  is `DecrementReady` (`OwnedFlow.Holds.decrementReady`): its `dec` frees `outerCell` and, through
  its field, `cell`.
* `moveThenDec_holds`: `inc p; let z := C[p]; dec[ref] p; return z` has `OwnedFlow.Holds` at
  `twoCell`: `inc p` owns a second copy of `p`, the constructor moves one into the field of `z`,
  and `dec p` drops the other. After the move `p` still reads an object whose one reference is a
  field, so no fact of the state alone makes this `dec` ready; the fact indexed by the code does.
  Its `OwnedFlow` comes from `ownedFlowCheck`.
* `dropP_unowned`, `dropTwice_rejected` and `dropP_rejected`: `ownedFlowCheck` rejects `dec[ref] p`
  without an owned copy of `p`, a second `dec[ref] p` after the only copy is dropped, and
  `dec[ref] p; return p`, whose `return` passes a reference that the `dec` dropped.

Each instance is one code and one state; the lemmas hold for every program, code and state.
-/

namespace CertiLeanTest.Heap.OwnedFlow

open Lean
open Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime
open CertiLeanTest.Ownership.Invariant
open CertiLean.CompCert.V318.Concrete.Runtime
  (OwnedFlow CountsFit DecrementReady ObjectLocalsBoxed ownedFlowCheck ownedFlowCheck_sound)

open CertiLean.CompCert.V318.Concrete.Runtime.OwnedFlow (Holds)

/-- `let z := oproj[0] p; inc z; dec[ref] p; return z` has an ownership flow from `[p]` with
headroom 1, from `ownedFlowCheck`. -/
theorem projectThenDec_ownedFlow : OwnedFlow (fun _ => none) 1 [uniqFVarId 1] projectThenDec :=
  ownedFlowCheck_sound (fuel := 4) (by decide)

/-- The counts of `twoCell` have room for one increment. -/
theorem twoCell_countsFit : CountsFit 1 twoCell := by
  intro address object lookup
  simp only [twoCell] at lookup
  split at lookup
  · cases lookup
    simp [outerCell, RefCount.IncrementFits]
  · split at lookup
    · cases lookup
      simp [cell, RefCount.IncrementFits]
    · cases lookup

/-- The owned local `p` of `twoCell` reads `.heap 0`, no unboxed scalar, so `ObjectLocalsBoxed`
holds at `[p]` in every context. -/
theorem twoCell_boxed (context : EmitC.Direct.Context) :
    ObjectLocalsBoxed context [uniqFVarId 1] twoCell := by
  intro id scalar type member read _
  rw [List.mem_singleton] at member
  subst member
  have pRead : twoCell.read (uniqFVarId 1) = some (.heap 0) := rfl
  rw [pRead] at read
  cases read

/-- **`OwnedFlow.Holds` at `twoCell`.** The body `projectThenDec` from the owned local `p`, in
every context. -/
theorem twoCell_holds (context : EmitC.Direct.Context) :
    Holds (fun _ => none) context [] projectThenDec twoCell :=
  ⟨1, [uniqFVarId 1], projectThenDec_ownedFlow, CertiLeanTest.Heap.ResetCell.twoCell_coveredFact,
    twoCell_boxed context, twoCell_countsFit, by decide⟩

/-- `dec[ref] p; return p`. -/
def dropP : Code .impure :=
  .dec (uniqFVarId 1) 1 false false none (.return (uniqFVarId 1))

/-- `dec[ref] p; unreach`. -/
def dropThenUnreach : Code .impure :=
  .dec (uniqFVarId 1) 1 false false none (.unreach (.const ``Unit []))

/-- `OwnedFlow.Holds` of `dropThenUnreach` at `twoCell`, from the owned local `p`, in every
context. -/
theorem dropThenUnreach_holds (context : EmitC.Direct.Context) :
    Holds (fun _ => none) context [] dropThenUnreach twoCell :=
  ⟨0, [uniqFVarId 1], .dec (List.Perm.refl _) (.unreach _),
    CertiLeanTest.Heap.ResetCell.twoCell_coveredFact, twoCell_boxed context,
    twoCell_countsFit.mono (by decide), by decide⟩

/-- **`OwnedFlow.Holds.decrementReady` at `twoCell`.** `p` is ready for its final `dec`, which
frees `outerCell` and `cell` (from `Holds` in any context `context`). -/
theorem dropP_decrementReady (context : EmitC.Direct.Context) :
    DecrementReady (uniqFVarId 1) twoCell :=
  (dropThenUnreach_holds context).decrementReady

/-- `inc p; let z := C[p]; dec[ref] p; return z`. -/
def moveThenDec : Code .impure :=
  .inc (uniqFVarId 1) 1 true false
    (.let wrapP (.dec (uniqFVarId 1) 1 false false none (.return (uniqFVarId 2))))

/-- `moveThenDec` has an ownership flow from `[p]` with headroom 1, from `ownedFlowCheck`: `inc p`
gives `[p, p]`, the constructor consumes one `p` and owns `z`, and `dec p` drops the other `p`. -/
theorem moveThenDec_ownedFlow : OwnedFlow (fun _ => none) 1 [uniqFVarId 1] moveThenDec :=
  ownedFlowCheck_sound (fuel := 4) (by decide)

/-- **`OwnedFlow.Holds` of `moveThenDec` at `twoCell`**, from the owned local `p`, in every
context. -/
theorem moveThenDec_holds (context : EmitC.Direct.Context) :
    Holds (fun _ => none) context [] moveThenDec twoCell :=
  ⟨1, [uniqFVarId 1], moveThenDec_ownedFlow, CertiLeanTest.Heap.ResetCell.twoCell_coveredFact,
    twoCell_boxed context, twoCell_countsFit, by decide⟩

/-- `ownedFlowCheck` rejects `dropP` when `p` is not owned. -/
theorem dropP_unowned : ownedFlowCheck (fun _ => none) 4 [] dropP = none := by decide

/-- `ownedFlowCheck` rejects `dec[ref] p; dec[ref] p; return p` from one owned copy of `p`. -/
theorem dropTwice_rejected :
    ownedFlowCheck (fun _ => none) 4 [uniqFVarId 1]
      (.dec (uniqFVarId 1) 1 false false none dropP) = none := by decide

/-- `ownedFlowCheck` rejects `dropP` from the owned local `p`: after `dec[ref] p` drops the only
copy, `return p` returns no owned reference. -/
theorem dropP_rejected : ownedFlowCheck (fun _ => none) 4 [uniqFVarId 1] dropP = none := by
  decide

end CertiLeanTest.Heap.OwnedFlow

end
