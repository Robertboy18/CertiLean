/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Decision
public import CertiLean.Tactic.Certify.Place
public import CertiLean.Tactic.Closing.GroundPublished

/-!
# The published-image claims of the once and ground routes

Both functions add `ns.refines_published`, which states what the reader `f` does once a value is
published, for any well-formed constructor image given as an input. The initializer that computes
the value is outside the claim.

* `addPublished?` handles a once cell. It needs the cell table `ns.cells` to have one entry. It
  applies `OnceImageRuns.of_checked` to `ns.refines`; in that lemma the image is allocated above the
  global frontier, marked persistent and published. Its two premises must hold by kernel conversion.
  It then applies `OnceImageRuns.getter` (the reader returns the root) when the three premises of
  that lemma also hold by kernel conversion. Otherwise it keeps the run of `of_checked`.
* `addGroundPublished?` handles a ground static. It needs `ns.refines` to state a
  `GroundCallRefines` and `ns.statics` to have one entry. It applies `GroundImageReturns.of_checked`;
  there the graph's root is stored in the slot and marked, and the reader then returns the root.

Each returns `none` when the constants do not have this shape or a premise of `of_checked` does not
hold by kernel conversion.
-/

public meta section

namespace CertiLean.Tactic.Certify.Once
open Lean Meta Elab CertiLean.EndToEnd

/-- Discharge a prefix of equalities by kernel conversion, lookups in the lowered file at the places
of the definitions (`Place.reducedPremise`). A failed check leaves the more general reader
certificate available. -/
private def specialize? (term : Expr) (count : Nat) : MetaM (Option Expr) := do
  let mut proof := term
  for _ in [:count] do
    let .forallE _ premise _ _ ← inferType proof | return none
    let (needed, prove) ← Place.reducedPremise premise
    let some (_, lhs, rhs) := needed.eq? | return none
    unless ← kernelEqual (.mkSimple "published image") lhs rhs do return none
    proof := mkApp proof (prove (← mkEqRefl rhs))
  return some proof

/-- Attach the post-publication claim only for a checked singleton object
table. Extraction is a hint. Kernel conversion checks the actual singleton,
object representation, global definitions and the original reader proof. -/
def addPublished? (ns : Name) : TermElabM (Option (Name × KernelCost)) := do
  let some (.defnInfo cells) := (← getEnv).find? (ns ++ `cells) | return none
  let (``List.cons, #[_, entry, rest]) := cells.value.getAppFnArgs | return none
  unless rest.isAppOf ``List.nil do return none
  let (``Prod.mk, #[_, _, name, data]) := entry.getAppFnArgs | return none
  let (``Prod.mk, #[_, _, ty, ids]) := data.getAppFnArgs | return none
  let (``Prod.mk, #[_, _, slot, cell]) := ids.getAppFnArgs | return none
  let lemma := mkAppN (mkConst ``OnceImageRuns.of_checked)
    #[mkConst (ns ++ `input), name, ty, slot, cell]
  let some base ← specialize? lemma 2 | return none
  let run := mkApp base (mkConst (ns ++ `refines))
  let getter := mkAppN (mkConst ``OnceImageRuns.getter) ((← inferType run).getAppArgs.push run)
  let proof := (← specialize? getter 3).getD run
  let result := ns ++ `refines_published
  let cost ← addTheorem result (← inferType proof) proof
    "After placing and publishing any well-formed constructor image, the reader uses the resulting memory. \
     The image is an input. The cell initializer is outside this theorem."
  return some (result, cost)

/-- Only the pointer-valued fallback has a placement premise. Check the actual
slot and body before specializing the published-image return theorem. -/
def addGroundPublished? (ns : Name) : TermElabM (Option (Name × KernelCost)) := do
  let refines := mkConst (ns ++ `refines)
  let .forallE _ _ claim _ ← inferType refines | return none
  unless claim.isAppOf ``GroundCallRefines do return none
  let some (.defnInfo table) := (← getEnv).find? (ns ++ `statics) | return none
  let (``List.cons, #[_, entry, rest]) := table.value.getAppFnArgs | return none
  unless rest.isAppOf ``List.nil do return none
  let (``Prod.mk, #[_, _, name, id]) := entry.getAppFnArgs | return none
  let lemma := mkAppN (mkConst ``GroundImageReturns.of_checked)
    #[mkConst (ns ++ `input), name, id]
  let some base ← specialize? lemma 2 | return none
  let proof := mkApp base refines
  let result := ns ++ `refines_published
  let cost ← addTheorem result (← inferType proof) proof
    "After storing and marking any well-formed constructor graph, this reader returns its root. \
     The graph is an input. The module initializer is outside this theorem."
  return some (result, cost)

end CertiLean.Tactic.Certify.Once
