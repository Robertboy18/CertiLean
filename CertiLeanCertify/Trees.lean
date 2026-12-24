/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import Lean

/-!
# The claims from argument trees, as certify reports them

Beside a claim from reached memories, certify can add its corollary from argument trees,
`f.certified.refines_trees` (`claimTrees?`): for every forest of argument trees it constructs the
arguments and the memory that holds them, and gives the run from there. `treesForm?` reads the
premises and the scope of such a claim from its statement, which has no head of `claimForm?`.
-/

namespace CertiLeanCertify

open Lean

/-- The claim from argument trees of the certified function whose refinement theorem is `refines`:
the theorem `refines_trees` named after it, when it is among the theorems that the certification
added (`addedTheorems`), none otherwise. For every forest of buildable argument
trees it constructs the caller memory and the arguments (`Tactic.Certify.Counted.addTrees` on the
counted route, `AccumulatorWrapperRootsRefines.onTrees` and `ClosureWrapperRootsRefines.onTrees`
on the forwarding route). An earlier successful pass can supply the principal claim and a later
counted pass the argument trees. The report keeps them separate. -/
def claimTrees? (refines : Name) (added : Array Name) : Option Name :=
  let trees := refines.appendAfter "_trees"
  if added.contains trees then some trees else none

/-- What the scope of a claim at arguments built from argument trees, or held as roots of emitted
allocations, says of their scalar fields: a tree has a constructor and its object fields only, and
its layout allocates the object with every scalar and `size_t` field zero (`ArgumentTree.layout`,
`State.allocateConstructor`), as does `ClosureRootsReached.construct`. The memories of
`ClosureEntryReached` and `ClosureStaticReached` have scalar fields of any values (`setScalar`). -/
def zeroScalars : String :=
  "every scalar and size_t field of their constructor objects is zero"

/-- The hypotheses of `type` before its conclusion, through its binders, `let`s and the
alternatives of a `match` (the function that is the last argument of an application whose head
is not a constant of `stops`), and that conclusion. Bound variables stay loose. -/
partial def hypotheses (stops : List Name) (type : Expr) : List Expr × Expr :=
  match type.consumeMData with
  | .forallE _ domain body _ =>
      let (rest, conclusion) := hypotheses stops body
      (domain.consumeMData :: rest, conclusion)
  | .letE _ _ value body _ => hypotheses stops (body.instantiate1 value)
  | .lam _ _ body _ => hypotheses stops body
  | e =>
      let arguments := e.getAppArgs
      match e.getAppFn.constName?, arguments.back? with
      | some head, some last@(.lam ..) => if stops.contains head then ([], e) else hypotheses stops last
      | _, _ => ([], e)

/-- The premises and the scope of the claim from argument trees with the statement `type`, none
for another statement:
* on the forwarding route (`ClosureWrapperRootsRefines.onTrees`,
  `AccumulatorWrapperRootsRefines.onTrees`, conclusion `EndToEnd.ClosureRootsRun`), the trees
  have the spines that the wrapper forwards (`ArgumentTree.Spine`), and the arguments laid out
  from them the types of the parameters (`ParametersTyped`), in place of `ParametersSpines` of the
  claim from reached memories;
* on the counted route (`EndToEnd.CountedTreeRuns`), there is one tree per parameter and each
  builds (`ArgumentTree.Builds`).

The scope of both says that the scalar fields of the trees are zero (`zeroScalars`). -/
def treesForm? (type : Expr) : Option (Array String × String) :=
  let run := `CertiLean.EndToEnd.ClosureRootsRun
  let counted := `CertiLean.EndToEnd.CountedTreeRuns
  let (premises, conclusion) := hypotheses [run, counted] type
  let mentions (premise : Expr) (n : Name) := (premise.find? (·.isAppOf n)).isSome
  if conclusion.isAppOf counted then
    some (#["one argument tree per parameter", "ArgumentTree.Builds on each tree"],
      s!"the run from the initial world, with the caller memory and the arguments laid out from \
        the trees (EndToEnd.CountedTreeRuns); {zeroScalars}")
  else if conclusion.isAppOf run &&
      premises.any (mentions · `CertiLean.Runtime.ArgumentTree.Spine) &&
      premises.any (·.isAppOf `CertiLean.CompCert.V318.Concrete.Runtime.ParametersTyped) then
    some (#["ArgumentTree.Spine on the trees at the forwarded spines",
      "ParametersTyped on the arguments laid out from the trees"],
      s!"the run of the wrapper from the arguments laid out from the trees from any memory \
        (ArgumentTree.layoutAll), whose forwarded values are owned roots \
        (EndToEnd.ClosureRootsRun); {zeroScalars}")
  else none

end CertiLeanCertify
