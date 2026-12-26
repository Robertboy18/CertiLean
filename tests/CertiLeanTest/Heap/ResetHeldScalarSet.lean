/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Reset blocks with a scalar or machine-word set before the reuse switch

Lean 4.35 compiles a structure update that writes a constructor with a scalar field to an object
field, as `setPort` below (`{ b with port := .value port }`), to a reset block whose body builds the
constructor and then stores the scalar into it before the reuse join point:
`jp resetjp _x isShared := (let p := ctor_2.0.2[Port.value]; sset p[0, 0] := port;
jp reusejp z := return z; cases isShared | false => oset _x [2] := p; goto reusejp _x
| true => let c := ctor scheme host p path; goto reusejp c)`. The constructor `let` at the head of
the body (`resetLets`) makes `p` owned; `resetHeldSteps` takes the scalar set into `p`
(`ResetHeldReady.scalarSet`: a scalar set into an owned local at a byte offset that fits in 32 bits
and is aligned for its type keeps the owned locals), so the block is the constructor
`CoveredJoinsReadyWith.resetReuseHeld`.

certify takes `setPort` by the covered route with reset blocks; the step is
`ScalarSetters.countedScalarSetRecursiveWith` with `ResetReuseEntryHeldCells.scalarSet`, which hold
for every program, and `setPort` is one example of them. A constructor with a `USize` field, as
`setSize` below, stores it with a machine-word set `uset p[0] := count` before the reuse join
point; `resetHeldSteps` takes a machine-word set into an owned local at an index that fits in 32
bits (`ResetHeldReady.usizeSet`), and the step is `ScalarSetters.countedUSizeSetRecursiveWith` with
`ResetReuseEntryHeldCells.usizeSet`, for every program.

A pair update that stores a scalar argument into a polymorphic field, as `setFlag` below
(`(p.1, b)` on `Nat × Bool`), boxes it inside the reset block: `let _x := box b` before the reuse
join point. A `UInt8`, `UInt16` or `UInt32` box is a tagged scalar, not an allocation, and
`resetHeldStepsAt` at `boxes = true` takes it (`ResetHeldReady.taggedBox`); certify asks the check
`checkCoveredJoinsOnAt true` of a call-free body that the checks without the box step reject, and
the claim is `Closing.Input.coveredJoinsEntryRefinesAt` at `boxes = true`, whose box facts
(`TaggedBoxFacts`) hold at the inline-closure header, for every program. A `UInt64` box allocates,
so `setWord` below is outside these routes (`certilean_before_passes`), and the counted route, one of
the last passes, certifies it. A pair update whose new flag is computed from the old pair, as
`flip` below (`(p.1, !p.2)`), unboxes the flag and takes cases on it before the reset block, which
only the scalar joins check takes: certify then asks `checkScalarCasesOnAt true`, which passes the
box step on to the reset blocks of the arms, and the claim is
`Closing.Input.coveredScalarJoinsEntryRefinesWithAt` at `boxes = true`, for every program.
`setFlagVia` below calls the member `keepFlag` of its module in the reset block before the box: the
same searches at `boxes = true` with the call check of the module take it, and the claim is
`Closing.Input.coveredJoinsMembersRefinesAt` at `boxes = true`, for every program.

An update of both fields of a pair of references, as `flipBoth` below, inlines `Fanin.flip` twice.
It compiles to join points that take parameters, declared before the reset block of `pair.lhs`:
`jp _jp.13 y := (cases on the flags of rhs ...; goto _jp.1 y gate)`, and then
`jp resetjp _x isShared := (jp keep := (...; jp reusejp z := (sset z[1, 0] := 1; goto _jp.13 z);
cases isShared ...); jp delete := (...; goto _jp.13 a); cases invert ...)`. The keep and delete join
points of the reset block end in a jump to a join point declared outside it. The reset checks take
neither such a jump nor a join point with parameters; certify then asks, last, the check
`checkShapedJumpsOnAt` of a call-free body whose join points are reached by jumps, with the owned
locals and the headroom of each join point that the route computes, and the claim of `flipBoth` is
`Closing.Input.coveredJumpsEntryRefines` (stated in `CoveredScalarJoinsEntryRefines`), for every
program. That check rejects `setWord` too: its `UInt64` box allocates.

The same update on references that carry a proof of a bound on the gate, as `BoundedPair.invert`
below, takes the gate bound `n` as an implicit argument that the compiled body does not use. Lean
compiles it to a body `BoundedPair.invert._redArg` without `n`, the same join points as `flipBoth`,
and a wrapper `BoundedPair.invert` that calls it. certify takes the module of the two by the
covered wrapper route with the check `checkShapedJumpsOnAt` of the member body, and the claim of
`BoundedPair.invert` is `Closing.Input.coveredJumpsWrapperPresentRefines` (stated in
`CoveredJoinsEntryRefines`), which holds for every wrapper whose member passes that check.
`ArrayPair.invert` below bounds the gates by the size of an array of a type `α`: its wrapper takes
`α` at a void parameter, which the call of the member does not pass, and the claim is the same.
-/

namespace CertiLeanTest.Heap.ResetHeldScalarSet

/-- A port: none, empty, or a number. -/
inductive Port where
  /-- No port. -/
  | omitted
  /-- An empty port. -/
  | empty
  /-- A port number. -/
  | value (port : UInt16)

/-- An address builder: a scheme, a host, a port and a path. -/
structure Builder where
  /-- The scheme. -/
  scheme : Option String := none
  /-- The host. -/
  host : Option String := none
  /-- The port. -/
  port : Port := .omitted
  /-- The path segments. -/
  path : Array String := #[]

/-- The builder `b` with the port number `port`. -/
def setPort (b : Builder) (port : UInt16) : Builder := { b with port := .value port }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean setPort

/-- A size: none, or a machine word. -/
inductive Size where
  /-- No size. -/
  | none
  /-- A size in machine words. -/
  | words (count : USize)

/-- A buffer: a name and a size. -/
structure Buffer where
  /-- The name. -/
  name : String
  /-- The size. -/
  size : Size

/-- The buffer `b` with the size `count`. -/
def setSize (b : Buffer) (count : USize) : Buffer := { b with size := .words count }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean setSize

/-- The pair `p` with its flag replaced by `b`. -/
def setFlag (p : Nat × Bool) (b : Bool) : Nat × Bool := (p.1, b)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean setFlag

/-- The pair `p` with its word replaced by `w`. -/
def setWord (p : Nat × UInt64) (w : UInt64) : Nat × UInt64 := (p.1, w)

/--
error: certilean: S (selection): callee: the validator route takes the bodies of the fragment casesLine after increments, field projections, UInt32 unboxes, partial applications and constructors: join point resetjp.4 is not a let, a cases block on a byte or a return
  line: join point resetjp.4 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all) in
certilean_before_passes setWord

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean setWord
example := (setWord.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _ (asked := []))

/-- The pair `p` with its flag negated. -/
def flip (p : Nat × Bool) : Nat × Bool := (p.1, !p.2)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean flip

/-- The flag `b`, behind a call boundary. -/
@[noinline] def keepFlag (b : Bool) : Bool := b

/-- The pair `p` with its flag replaced by `keepFlag b`. -/
def setFlagVia (p : Nat × Bool) (b : Bool) : Nat × Bool := (p.1, keepFlag b)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean setFlagVia

/-- A reference with an inversion flag. -/
structure Fanin where
  /-- The gate. -/
  gate : Nat
  /-- Whether the gate is inverted. -/
  invert : Bool

/-- A pair of references. -/
structure FaninPair where
  /-- The left reference. -/
  lhs : Fanin
  /-- The right reference. -/
  rhs : Fanin

/-- `fanin` with its flag replaced by `inv ^^ fanin.invert`, inlined into its callers. -/
@[inline] def Fanin.flip (fanin : Fanin) (inv : Bool) : Fanin :=
  { fanin with invert := inv ^^ fanin.invert }

/-- `pair` with the flag of `lhs` flipped by `linv` and that of `rhs` by `rinv`. -/
def flipBoth (pair : FaninPair) (linv rinv : Bool) : FaninPair :=
  { pair with lhs := pair.lhs.flip linv, rhs := pair.rhs.flip rinv }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean flipBoth

-- `flipBoth` has the covered claim at the cost of its tables.
run_meta do
  let type := (← Lean.getConstInfo ``flipBoth.certified.refines).type
  unless type.isAppOfArity
        ``CertiLean.CompCert.V318.Concrete.Runtime.CoveredScalarJoinsEntryRefines 10 &&
      type.getAppArgs[7]! == Lean.mkNatLit 4 do
    throwError "flipBoth.certified.refines is not CoveredScalarJoinsEntryRefines at cost 4"

/-- A reference with an inversion flag and a proof that its gate is below `n`. -/
structure BoundedFanin (n : Nat) where
  /-- The gate. -/
  gate : Nat
  /-- Whether the gate is inverted. -/
  invert : Bool
  /-- The gate is below `n`. -/
  bound : gate < n

/-- A pair of references below `n`. -/
structure BoundedPair (n : Nat) where
  /-- The left reference. -/
  lhs : BoundedFanin n
  /-- The right reference. -/
  rhs : BoundedFanin n

/-- `fanin` with its flag replaced by `inv ^^ fanin.invert`, inlined into its callers. -/
@[inline] def BoundedFanin.flip {n : Nat} (fanin : BoundedFanin n) (inv : Bool) :
    BoundedFanin n :=
  { fanin with invert := inv ^^ fanin.invert }

/-- `pair` with the flag of `lhs` flipped by `linv` and that of `rhs` by `rinv`. -/
def BoundedPair.invert {n : Nat} (pair : BoundedPair n) (linv rinv : Bool) : BoundedPair n :=
  { pair with lhs := pair.lhs.flip linv, rhs := pair.rhs.flip rinv }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean BoundedPair.invert

-- `BoundedPair.invert` has the covered claim at the cost of its tables, by the claim of the
-- wrapper route whose member passes the jumps check.
run_meta do
  let .thmInfo info ← Lean.getConstInfo ``BoundedPair.invert.certified.refines
    | throwError "BoundedPair.invert.certified.refines is not a theorem"
  unless info.type.isAppOfArity
        ``CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsEntryRefines 10 &&
      info.type.getAppArgs[7]! == Lean.mkNatLit 4 do
    throwError "BoundedPair.invert.certified.refines is not CoveredJoinsEntryRefines at cost 4"
  unless info.value.getUsedConstants.contains
      ``CertiLean.EndToEnd.Closing.Input.coveredJumpsWrapperPresentRefines do
    throwError "BoundedPair.invert.certified.refines does not use coveredJumpsWrapperPresentRefines"

/-- A reference with an inversion flag and a proof that its gate is below the size of `xs`. -/
structure ArrayFanin {α : Type} (xs : Array α) where
  /-- The gate. -/
  gate : Nat
  /-- Whether the gate is inverted. -/
  invert : Bool
  /-- The gate is below the size of `xs`. -/
  bound : gate < xs.size

/-- A pair of references below the size of `xs`. -/
structure ArrayPair {α : Type} (xs : Array α) where
  /-- The left reference. -/
  lhs : ArrayFanin xs
  /-- The right reference. -/
  rhs : ArrayFanin xs

/-- `fanin` with its flag replaced by `inv ^^ fanin.invert`, inlined into its callers. -/
@[inline] def ArrayFanin.flip {α : Type} {xs : Array α} (fanin : ArrayFanin xs) (inv : Bool) :
    ArrayFanin xs :=
  { fanin with invert := inv ^^ fanin.invert }

/-- `pair` with the flag of `lhs` flipped by `linv` and that of `rhs` by `rinv`. -/
def ArrayPair.invert {α : Type} {xs : Array α} (pair : ArrayPair xs) (linv rinv : Bool) :
    ArrayPair xs :=
  { pair with lhs := pair.lhs.flip linv, rhs := pair.rhs.flip rinv }

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ArrayPair.invert

-- `ArrayPair.invert` has the same claim, with the void parameter `α` of its wrapper.
run_meta do
  let .thmInfo info ← Lean.getConstInfo ``ArrayPair.invert.certified.refines
    | throwError "ArrayPair.invert.certified.refines is not a theorem"
  unless info.type.isAppOf ``CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsEntryRefines ||
      info.type.isAppOf
        ``CertiLean.CompCert.V318.Concrete.Runtime.CoveredJoinsPresentEntryRefines do
    throwError "ArrayPair.invert.certified.refines is not a covered joins claim"
  unless info.value.getUsedConstants.contains
      ``CertiLean.EndToEnd.Closing.Input.coveredJumpsWrapperPresentRefines do
    throwError "ArrayPair.invert.certified.refines does not use coveredJumpsWrapperPresentRefines"

end CertiLeanTest.Heap.ResetHeldScalarSet
