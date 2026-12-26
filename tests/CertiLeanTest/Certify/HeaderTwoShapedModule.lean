/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Claim
import CertiLeanTest.Certify.EarlierDecision

/-!
# Members with object `cases` on several parameters, at no once read

A derived `DecidableEq` or `BEq` of an inductive type cases on both of its parameters. The contract
module route certifies such a module by the counted shaped validator at the shape context of the
signature of the module, which claims the constructor shape of the type for every parameter that a
member cases on (`Module.ShapedMember.others`), at the empty table of once cells.

- `eqDy` calls `instDecidableEqDy.decEq`, which cases on both values of `Dy`.
- `eqPair` calls `instBEqPair.beq`, which cases on both values of `Pair` and calls the derived
  `BEq` of the structure `Mono`.
- `isUnitPair` passes a once read of a closed `Pair` to `instBEqPair.beq`. Its shape
  context gives no shape for the local, so the shaped route rejects the call.
  The counted route accepts it.

The claim is `EndToEnd.HeaderContractOnceShapedModuleCallRefines`, from
`Closing.Input.CalleeEntryReady.contractOnceShapedModuleCallRefinesTied_linked`, for every value of
the (empty) table of cells, on shaped arguments. The theorem and the certifier hold for every
module of this shape; the functions here are examples.

The claim `f.certified.refines` itself takes `ParametersShaped entry`, `CountsReady caller` and
`MpzTied caller`: its run is at `WithCounts 0` of its tie, whose counts and tie are caller
premises. The report (`CertiLeanCertify.claimPremises`) reads the claim at the reached memories
that certify adds beside it, `f.certified.refines_reached` (`CertiLeanCertify.claimTheorem`), and
lists only `ParametersShaped entry`: the counts hold at every memory reached from an initial world
with statics, the caller's tie is its own big-number ghost, and its scope states `CountsReady entry`
for any other memory. At the empty table of cells it lists no `OnceStatics.Warm caller`, which every
memory satisfies there (`OnceStatics.warm_nil`).
-/

namespace CertiLeanTest.Certify.HeaderTwoShapedModule

/-- Zero or a pair of integers, a type with a derived `DecidableEq`. -/
inductive Dy where
  | zero
  | ofOdd (n : Int) (k : Int)
  deriving DecidableEq

/-- Equality of two values of `Dy`, decided. -/
def eqDy (x y : Dy) : Bool := decide (x = y)

/-- A monomial: a coefficient times a variable. -/
structure Mono where
  k : Int
  v : Nat
  deriving BEq

/-- No monomial or one monomial, a type with a derived `BEq`. -/
inductive Pair where
  | none
  | some (m : Mono)
  deriving BEq

/-- The derived `BEq` of `Pair`, called. -/
def eqPair (x y : Pair) : Bool := x == y

/-- Whether `x` is the monomial `-1 * x_0`: a read of a closed `Pair` passed to the derived `BEq`. -/
def isUnitPair (x : Pair) : Bool := x == .some ⟨-1, 0⟩

end CertiLeanTest.Certify.HeaderTwoShapedModule

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean CertiLeanTest.Certify.HeaderTwoShapedModule.eqDy

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean CertiLeanTest.Certify.HeaderTwoShapedModule.eqPair

/-- error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.HeaderTwoShapedModule.isUnitPair (witness read (hole), without node checks): let _x.28 := CertiLeanTest.Certify.HeaderTwoShapedModule.instBEqPair.beq x.26 _uniq.27; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation; the contract module route fails: the witness hole of the member CertiLeanTest.Certify.HeaderTwoShapedModule.instBEqPair.beq has holes under the contract profile with node checks: cases on x.9 : tobj; the body validator takes a `cases` only on a discriminant of the type `UInt8` (`checkCases`), and a `cases` on an object is a node of the validator of bodies with object `cases` (`BodyModule.validateShaped`), which the route does not run; with the shaped validator: the call of CertiLeanTest.Certify.HeaderTwoShapedModule.instBEqPair.beq in the body of CertiLeanTest.Certify.HeaderTwoShapedModule.isUnitPair passes the local _uniq.27 at a parameter whose shape the signature of the module claims, and the shape context of CertiLeanTest.Certify.HeaderTwoShapedModule.isUnitPair claims no shape for that local, so the shape checker (`checkModule`) rejects the call (`argumentsFit`) -/
#guard_msgs in
certilean_before_passes CertiLeanTest.Certify.HeaderTwoShapedModule.isUnitPair

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean CertiLeanTest.Certify.HeaderTwoShapedModule.isUnitPair
example := fun value typed => (CertiLeanTest.Certify.HeaderTwoShapedModule.isUnitPair.certified.refines value typed :
  CertiLean.EndToEnd.HeaderRouteTablesModuleCallRefines
    { drops := false, closures := false, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ _ _ _ _ .none true (asked := CertiLean.CompCert.V318.Concrete.Runtime.Contract.registry))

-- The claim of `eqDy` over the module of `eqDy` and `instDecidableEqDy.decEq`, at the
-- inline-closure header, on the shapes of the signature of the module, at no cells.
example := (CertiLeanTest.Certify.HeaderTwoShapedModule.eqDy.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.HeaderContractOnceShapedModuleCallRefines
    CertiLeanTest.Certify.HeaderTwoShapedModule.eqDy.certified.program ⟨_, value⟩
    (CertiLeanTest.Certify.HeaderTwoShapedModule.eqDy.certified.signature.locals _) _
    CertiLeanTest.Certify.HeaderTwoShapedModule.eqDy.certified.function _ _)

-- The claim of `eqPair` over the module of `eqPair`, `instBEqPair.beq` and `instBEqMono.beq`.
example := (CertiLeanTest.Certify.HeaderTwoShapedModule.eqPair.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.HeaderContractOnceShapedModuleCallRefines
    CertiLeanTest.Certify.HeaderTwoShapedModule.eqPair.certified.program ⟨_, value⟩
    (CertiLeanTest.Certify.HeaderTwoShapedModule.eqPair.certified.signature.locals _) _
    CertiLeanTest.Certify.HeaderTwoShapedModule.eqPair.certified.function _ _)

-- The reports of the claims of `eqDy` and `eqPair` at the empty table of cells, read at their
-- claims at the reached memories: the shapes as the premise, the counts in the scope for any other
-- memory, no tie and no warm cells.
/--
info: #["#[ParametersShaped entry] | generated-main data runtime with the assumed big-number contracts, from every memory reached from an initial world with statics by emitted closure placements, constructor objects and stores into the reserved blocks, at reserved blocks that are pointer blocks of the statics or valid blocks of no object of the world (ClosureStaticReached; the initial memory of every closing input is one at the empty table of statics, ClosureStaticReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry; in a model that permits every outcome of each number contract",
  "#[ParametersShaped entry] | generated-main data runtime with the assumed big-number contracts, from every memory reached from an initial world with statics by emitted closure placements, constructor objects and stores into the reserved blocks, at reserved blocks that are pointer blocks of the statics or valid blocks of no object of the world (ClosureStaticReached; the initial memory of every closing input is one at the empty table of statics, ClosureStaticReached.of_found at Closing.Input.emptyInitialWorld); from any other memory, under CountsReady entry; in a model that permits every outcome of each number contract"]
-/
#guard_msgs in
#eval show Lean.CoreM (Array String) from do
  let env ← Lean.getEnv
  return #[``CertiLeanTest.Certify.HeaderTwoShapedModule.eqDy.certified.refines,
      ``CertiLeanTest.Certify.HeaderTwoShapedModule.eqPair.certified.refines].map fun claim =>
    s!"{(CertiLeanCertify.claimPremises env claim).getD #[]} | \
      {CertiLeanCertify.claimScope env claim}"
