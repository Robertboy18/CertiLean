/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Trees
public import CertiLean.EndToEnd.Closing.ForwardLayout
public import CertiLean.Tactic.Certify.Report.ClosureRuns

/-!
# The claims from argument trees, as certify reports them

Beside a claim from reached memories, certify can add its corollary from argument trees,
`f.certified.refines_trees` (`claimTrees?`): for every forest of argument trees it constructs the
arguments and the memory that holds them, and gives the run from there. `treesForm?` reads the
premises and the scope of such a claim from its statement, which has no head of `claimForm?`.
-/

public meta section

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

/-- The rules that turn a claim from reached memories into the one from argument trees on the forwarding
route. Every claim whose conclusion is `EndToEnd.ClosureRootsRun` for a forest of trees is made by one of them. -/
def treeRules : List Name := [
  ``CertiLean.EndToEnd.ClosureWrapperRootsRefines.onTrees,
  ``CertiLean.EndToEnd.AccumulatorWrapperRootsRefines.onTrees]

/-- What the theorem with the statement `type` gives for a forest of trees, a template whose arguments are
its variables before `trees`. -/
def treesTemplate? (type : Expr) : Option Template := Id.run do
  let mut holes := 0
  let mut rest := type.consumeMData
  while true do
    let .forallE name _ body _ := rest | return none
    if name == `trees then return some { holes, pattern := withoutLets rest }
    holes := holes + 1
    rest := body.consumeMData
  return none

/-- The number of leading binders of a claim from argument trees with the statement `type` (`leadingBinders`) that
come before what one of `treeRules` gives for the forest. The rest of the statement is that and nothing else: its
hypotheses are the two that `treesForm?` names and the source run that the claim is about. -/
def treesClaim? (env : Environment) (type : Expr) : Option Nat := do
  let templates := treeRules.filterMap fun rule => (env.find? rule).bind (treesTemplate? ·.type)
  let mut rest := withoutLets type
  for position in [0:(leadingBinders type).size] do
    if templates.any fun template => (template.arguments? rest).isSome then return position
    let .forallE _ _ body _ := rest | none
    rest := body
  none

/-- The premises and the scope of the claim from argument trees with the statement `type`, none
for another statement:
* on the forwarding route (`treeRules`, conclusion `EndToEnd.ClosureRootsRun`), the trees
  have the spines that the wrapper forwards (`ArgumentTree.Spine`), and the arguments laid out
  from them the types of the parameters (`ParametersTyped`), in place of `ParametersSpines` of the
  claim from reached memories;
* on the counted route (`EndToEnd.CountedTreeRuns`), there is one tree per parameter and each
  builds (`ArgumentTree.Builds`).

The scope of both says that the scalar fields of the trees are zero (`zeroScalars`). -/
def treesForm? (env : Environment) (type : Expr) : Option (Array String × String) :=
  if (withoutLets type).getForallBody.consumeMData.isAppOf ``CertiLean.EndToEnd.CountedTreeRuns then
    some (#["one argument tree per parameter", "ArgumentTree.Builds on each tree"],
      s!"the run from the initial world, with the caller memory and the arguments laid out from \
        the trees (EndToEnd.CountedTreeRuns); {zeroScalars}")
  else if (treesClaim? env type).isSome then
    some (#["ArgumentTree.Spine on the trees at the forwarded spines",
      "ParametersTyped on the arguments laid out from the trees"],
      s!"the run of the wrapper from the arguments laid out from the trees from any memory \
        (ArgumentTree.layoutAll), whose forwarded values are owned roots \
        (EndToEnd.ClosureRootsRun); {zeroScalars}")
  else none

end CertiLeanCertify
