/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Contract.HeaderWarmShapedGround
import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Shaped bodies of the contract route that read ground statics

`isNum?` has the body of `Nat.Internal.Linear.Poly.isNum?`: an object `cases` on a list of pairs
whose arm compares the variable of the single pair with `Nat.Internal.Linear.fixedVar` by
`Nat.decEq`. Lean extracts that constant as the closed term `isNum?._closed_0`, a ground static
of the module (an object built at initialization, not a once cell), which the arm reads before
the comparison.

The search of the shaped contract route reads the ground statics of the body as `read` nodes
(`Body.SearchContext.staticNames`), and `certilean` takes the body at the warm claim of a
shaped body at the table of ground statics `isNum?.certified.statics` and no once cell
(`Closing.Input.CalleeEntryReady.headerContractWarmShapedCallRefines_linked`), from which it states
`isNum?.certified.refines` from the initial memory of the program:
`EndToEnd.HeaderWarmShapedStaticInitialRuns`, by
`EndToEnd.HeaderContractWarmShapedCallRefines.staticInitialRuns` after the kernel's checks of the
pointer global, the object and the object type of the static. Its only premise is the shape of the
argument (`ParametersShaped`): the static is placed and the counts and the tie of the ghost hold
at the world of the initial memory. `isNum?` is one example: the route takes every counted body
with object `cases` whose arms call comparisons of the contract registry and read ground statics
or once cells, without self calls outside tail position, and the theorems it instantiates hold for
every program, every table of statics that passes the kernel's checks and every stored value.

`pairNoInc` has no object `cases`, and its comparison is outside the leaf check of the contract
route. That route rejects it, and the counted route (`Tactic.Certify.CountedRoute`), one of the last
passes, certifies it. It reads the ground static of `some 0`, so `refines` is stated at every value
of the statics.
-/

namespace CertiLean.Tactic.ContractWarmStaticTests

open CertiLean.CompCert.V318.Concrete.Runtime (Contract.registry)

/-- The constant of a linear polynomial over `Nat`, as `Nat.Internal.Linear.Poly.isNum?`. -/
def isNum? (p : Nat.Internal.Linear.Poly) : Option Nat :=
  match p with
  | [] => some 0
  | [(k, v)] => bif v == Nat.Internal.Linear.fixedVar then some k else none
  | _ => none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean isNum?

/-- The claim of `isNum?` is the run from the initial memory of its program, with no premise
about the caller world. -/
example : EndToEnd.HeaderWarmShapedStaticInitialRuns
      (fun entry entryHeap => CompCert.V318.Concrete.Runtime.MpzTied
        (CompCert.V318.Concrete.Runtime.MpzGhost.withWord entry entryHeap) entry)
      isNum?.certified.program isNum?.certified.input.recording.internalized.declarations.toList
      isNum?.certified.statics [] isNum?.certified.shapes isNum?.certified.function
      isNum?.certified.declaration isNum?.certified.code :=
  isNum?.certified.refines

/-- The table of `isNum?` is its one ground static `isNum?._closed_0`. -/
example : isNum?.certified.statics.map Prod.fst =
    [`CertiLean.Tactic.ContractWarmStaticTests.isNum?._closed_0] :=
  rfl

/-- Whether the second component is a fixed number: no object `cases`. -/
def pairNoInc (q : Nat × Nat) : Option Nat :=
  bif q.2 == 100000000 then some 0 else none

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.ContractWarmStaticTests.pairNoInc (witness hole): let snd.4 := proj[1] q.3; the hole calls `Nat.decEq`, a comparison of the contract registry (`CallResultType.contractNames`): the lowered unit defines `lean_nat_dec_eq` (`ToClight.natCompareBodies`), but it has a call run only under the memory-reading invariant (`MpzTied`, `ClightCallRunAt`), and the contract route of the validator takes only bodies that pass `ContractLine.check` (lets of erased values, projections, literals other than strings and `Nat` literals at or above `2 ^ 63`, full applications of names that no declaration of the module has, constructors and the boxes of `UInt8`, `UInt16` and `UInt32`; persistent increments, byte cases lowered to an `if` or a `switch`, `return`s and `unreachable`s) or, in a body without a header comparison, cell read, `Nat` to `Int` call or `Int` arithmetic node, `ContractLine.checkCounted` (the same with increments of any count and scalar setters), which this body does not; the search with node checks leaves a hole at it or above it; the residual CertiLean.Tactic.ContractWarmStaticTests.pairNoInc.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ pairNoInc.certified.holes → CompCert.V318.Concrete.Runtime.CalleeBodyReady pairNoInc.certified.input.programCertificate pairNoInc.certified.program (EndToEnd.dispatcher pairNoInc.certified.program) EndToEnd.dispatcherIds [pairNoInc.certified.declaration] (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [pairNoInc.certified.declaration])) pairNoInc.certified.input.functions (pairNoInc.certified.ready.callee pairNoInc.certified.program (EndToEnd.dispatcher pairNoInc.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
certilean_before_passes pairNoInc

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pairNoInc

example :=
  (pairNoInc.certified.refines :
    ∀ value, _ → EndToEnd.HeaderRouteTablesModuleCallRefines _ _ _ _ _ value _ _ _ _ (asked := Contract.registry))

end CertiLean.Tactic.ContractWarmStaticTests
