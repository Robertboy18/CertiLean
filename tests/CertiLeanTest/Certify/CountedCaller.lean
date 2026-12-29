/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Callers of a member with count steps

A member that returns one of its borrowed arguments increments it (a nonpersistent `inc`), so the
contract module route certifies its module with count steps (`CalleeBodyReadyAt ... true []` and
`ContractLine.checkCounted`), at the claims of `EndToEnd.CountedContractModuleCallRefinesOver`.
`leastPair` projects the fields of a structure and calls `least` (a call of `Nat.decLe`):
`leastPair.certified.refines` is the `EndToEnd.HeaderCountedContractModuleCallRefines` of the module
`[leastPair, least]` at the inline-closure header, from
`Closing.Input.CalleeEntryReady.countedContractModuleCallRefinesTied_linked`. `addMaxOf` calls
`addMax`, which adds its arguments (a call of `Nat.add`) or returns the second one:
`addMaxOf.certified.refines` is the `EndToEnd.CountedNatArithModuleCallRefines` of
`[addMaxOf, addMax]`, and `addMaxPair.certified.refines`, on the fields of a structure, the
`EndToEnd.HeaderCountedNatArithModuleCallRefines` of `[addMaxPair, addMax]`, both from
`Closing.Input.CalleeEntryReady.countedNatArithModuleCallRefinesOver_linked`. Each is one example
of the route, which takes every module whose bodies pass `ContractLine.checkCounted` and call the
comparisons of the registry and the Nat arithmetic of `lean.h`, with or without the inline-closure
header.

`gapTwiceOf` calls `gapTwice`, which stores the difference of its arguments (a call of `Nat.sub`)
twice in a new pair, so it increments it and allocates a constructor with object fields:
`gapTwiceOf.certified.refines` is the `EndToEnd.CountedNatArithModuleCallRefines` of
`[gapTwiceOf, gapTwice]`, whose constructor step is
`LocatedEntryRelation.countedReferenceConstructorLetRecursiveWith` inside
`CalleeBodyReadyWith.countedFramedLocatedRecursive_at`.

`flagGapOf` calls `flagGap`, which writes the flag byte of its new object with a scalar setter
right after the constructor: `flagGapOf.certified.refines` is the
`EndToEnd.CountedNatArithModuleCallRefines` of `[flagGapOf, flagGap]`, whose setter steps are
`ScalarSetChain.countedRecursiveWith`. `gapPairOrOf` calls `gapPairOr`, which returns `none` (a
constructor without fields, `lean_box(0)`) in one arm and a new pair inside `some` in the other:
`gapPairOrOf.certified.refines` is the `EndToEnd.CountedNatArithModuleCallRefines` of
`[gapPairOrOf, gapPairOr]`, whose `none` step is
`LocatedEntryRelation.countedBoxedScalarLetRecursiveWith`. Each is one example of the steps of
`CalleeBodyReadyWith.countedFramedLocatedRecursive_at`, which hold for every program.
`gapPairOrAlone` is the body of `gapPairOr` certified alone at
`EndToEnd.CountedNatArithCallRefines`: its comparison is a hole that covers the arms of its
`cases`, and the Nat arithmetic of an arm comes from the body (`Calls.callsNatArith`).
`pairGap` increments its arguments before their difference: `Calls.callsNatArith` walks past
count steps and scalar setters. So does `ContractHeader.callsContract`, the test of the contract
module route for a call of the Nat arithmetic: `pairGapOf` calls `pairGapMember`, the same body,
at `EndToEnd.CountedNatArithModuleCallRefines`.

`remainderOf` calls `remainderMember`, a call of `Nat.mod`, whose `lean_nat_mod` returns its first
argument itself on a zero divisor: the claims without count steps exclude it (their premise
`noMod`), so the route certifies the module with count steps, at
`EndToEnd.CountedNatArithModuleCallRefines`. The route takes every module whose bodies pass
`ContractLine.checkCounted` and call `Nat.mod`. In Lean 4.37, `zeroFin`, the zero of `Fin n` at an
instance of `NeZero n`, instead records one declaration that returns the natural literal zero;
there is no `zeroFin._redArg` member. Its supplementary theorem `zeroFin_counted` retains the
counted Nat-arithmetic claim at that singleton module by certifying the literal and return under
the counted runtime. `someZeroFin` exercises the same source expression inside `some`.

`pickOwnedOf` calls `pickOwned`, which has owned arguments and releases the argument it drops (a
`dec` of one reference that is not persistent): `pickOwnedOf.certified.refines` is the
`EndToEnd.CountedDropsModuleCallRefines` of `[pickOwnedOf, pickOwned]`, from
`Closing.Input.CalleeEntryReady.countedDropsModuleCallRefinesOver_linked` at the dispatcher,
whose decrement step is
`BodyReadyWith.externalDec` (the call of `lean_dec`). It is one example of the route with
drops, which takes every module whose bodies pass `ContractLine.checkCountedWith true` and call
the comparisons of the registry and whose `let`s pass `countedBigLetsModule`, at the LP64 header.
`remainderAfter` releases the result of `addMax` after the call of `Nat.mod` (a `dec` that is not
persistent): `remainderAfter.certified.refines` is the
`EndToEnd.Closing.Input.CountedDropsNatArithModuleCallRefines` of its module, from
`Closing.Input.CalleeEntryReady.countedDropsNatArithModuleCallRefines_linked`, one example of the
route with drops and the Nat arithmetic of `lean.h`. `pairGapZero` projects the fields of a
structure, so its module is evaluated with the inline-closure header, and releases their
difference (a call of `Nat.sub`) after the call of `isZeroNat`: `pairGapZero.certified.refines` is
the `EndToEnd.HeaderCountedDropsNatArithModuleCallRefines` of `[pairGapZero, isZeroNat]`, from
`Closing.Input.CalleeEntryReady.countedDropsNatArithModuleCallRefinesOver_linked` at the base
runtime of that header, whose decrement step is the call of the external `lean_dec` of the header
(`BodyProfile.headerNatArithDrops`). It
is one example of the route with drops and the Nat arithmetic at the inline-closure header, which
takes every such module whose bodies pass `ContractLine.checkCountedWith true` and whose `let`s
pass `countedBigLetsModule`; the structure argument, which no body drops or passes to a call of
the module, need not be a big number (`countedBigArguments`).

`pickIfLe` compares the fields of a structure (a call of `Nat.decLe` on its projections), so its
module is evaluated with the inline-closure header, and calls `pickOwned` in one arm and releases
its parameter `n` in the other (a `dec` that is not persistent), with no call of the Nat
arithmetic: `pickIfLe.certified.refines` is the `EndToEnd.HeaderCountedDropsModuleCallRefines` of
`[pickIfLe, pickOwned]`, from
`Closing.Input.CalleeEntryReady.countedDropsModuleCallRefinesOver_linked` at the data runtime of
that header. Its projections are arguments of the primitive `Nat.decLe` only: a projection that
is an argument of a call of the module would have to be a big number (`countedBigLetsModule`).
`pickIfLe.certified.owned_big` is the claim `OwnedBigCallRefinesAtPrims` of the same body at the
owned locals beside the big numbers `m` and `n`, added by the front end from
`Closing.Input.CalleeEntryReady.ownersFieldsOwnedBigCallRefines_linked` with the owners
`[pickIfLe]`: the borrowed parameter `p` is in no list of the readiness, and its fields go to
locals that no list holds (`OwnedBigReadyWith.untrackedProjection`). It is one example of that
theorem, which holds for every program.
-/

namespace CertiLean.Tactic.CountedCallerTests

open CertiLean.EndToEnd

/-- Two naturals. -/
structure NatPair where
  /-- The first natural. -/
  first : Nat
  /-- The second natural. -/
  second : Nat

/-- The smaller of two naturals in a function of its own: it increments the natural it returns. -/
@[noinline] def least (m n : Nat) : Nat := if m ≤ n then m else n

/-- A caller of `least` on the fields of a pair: the module `[leastPair, least]` at the
inline-closure header, certified with count steps. -/
def leastPair (p : NatPair) : Nat := least p.first p.second

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean leastPair

/-- The claim of `leastPair` at its module. -/
example : HeaderCountedContractModuleCallRefines leastPair.certified.program
    (List.map Closing.Input.declaration
      [leastPair.certified.input,
        leastPair.certified.callee.CertiLean.Tactic.CountedCallerTests.least.input])
    leastPair.certified.function leastPair.certified.declaration leastPair.certified.code :=
  leastPair.certified.refines

/-- The second of two naturals if it is the larger, else their sum (a call of `Nat.add`), in a
function of its own: it increments the natural it returns in the first arm. -/
@[noinline] def addMax (m n : Nat) : Nat := if m ≤ n then n else m + n

/-- A caller of `addMax`: the module `[addMaxOf, addMax]`, certified with count steps and the Nat
arithmetic of `lean.h`. -/
def addMaxOf (m n : Nat) : Nat := addMax m n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addMaxOf

/-- The claim of `addMaxOf` at its module. -/
example : CountedNatArithModuleCallRefines addMaxOf.certified.program
    (List.map Closing.Input.declaration
      [addMaxOf.certified.input,
        addMaxOf.certified.callee.CertiLean.Tactic.CountedCallerTests.addMax.input])
    addMaxOf.certified.function addMaxOf.certified.declaration addMaxOf.certified.code :=
  addMaxOf.certified.refines

/-- A caller of `addMax` on the fields of a pair: the module `[addMaxPair, addMax]` at the
inline-closure header, certified with count steps and the Nat arithmetic of `lean.h`. -/
def addMaxPair (p : NatPair) : Nat := addMax p.first p.second

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addMaxPair

/-- The claim of `addMaxPair` at its module. -/
example : HeaderCountedNatArithModuleCallRefines addMaxPair.certified.program
    (List.map Closing.Input.declaration
      [addMaxPair.certified.input,
        addMaxPair.certified.callee.CertiLean.Tactic.CountedCallerTests.addMax.input])
    addMaxPair.certified.function addMaxPair.certified.declaration addMaxPair.certified.code :=
  addMaxPair.certified.refines

/-- `least` with owned arguments: it releases the argument it drops (a `dec` that is not
persistent). -/
@[export certilean_test_counted_caller_pick_owned, noinline]
def pickOwned (m n : Nat) : Nat := if m ≤ n then m else n

/-- A caller of `pickOwned`: the module `[pickOwnedOf, pickOwned]`, certified with count steps
and drops. -/
def pickOwnedOf (m n : Nat) : Nat := pickOwned m n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickOwnedOf

/-- The claim of `pickOwnedOf` at its module, from arguments that are big numbers. -/
example : CountedDropsModuleCallRefines pickOwnedOf.certified.program
    (List.map Closing.Input.declaration
      [pickOwnedOf.certified.input,
        pickOwnedOf.certified.callee.CertiLean.Tactic.CountedCallerTests.pickOwned.input])
    pickOwnedOf.certified.function pickOwnedOf.certified.declaration pickOwnedOf.certified.code :=
  pickOwnedOf.certified.refines

/-- The difference of two naturals twice in a pair, in a function of its own: it increments the
difference (a call of `Nat.sub`), which it stores twice in the new pair (a constructor in a body
with count steps). -/
@[noinline] def gapTwice (m n : Nat) : NatPair := ⟨n - m, n - m⟩

/-- A caller of `gapTwice`: the module `[gapTwiceOf, gapTwice]`, certified with count steps, a
constructor and the Nat arithmetic of `lean.h`. -/
def gapTwiceOf (m n : Nat) : NatPair := gapTwice m n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean gapTwiceOf

/-- The claim of `gapTwiceOf` at its module. -/
example : CountedNatArithModuleCallRefines gapTwiceOf.certified.program
    (List.map Closing.Input.declaration
      [gapTwiceOf.certified.input,
        gapTwiceOf.certified.callee.CertiLean.Tactic.CountedCallerTests.gapTwice.input])
    gapTwiceOf.certified.function gapTwiceOf.certified.declaration gapTwiceOf.certified.code :=
  gapTwiceOf.certified.refines

/-- Two naturals and a flag byte. -/
structure FlaggedPair where
  /-- The first natural. -/
  first : Nat
  /-- The second natural. -/
  second : Nat
  /-- The flag. -/
  flag : UInt8

/-- `gapTwice` with a flag byte, in a function of its own: the constructor is followed by a scalar
setter of the flag. -/
@[noinline] def flagGap (m n : Nat) : FlaggedPair := ⟨n - m, n - m, 1⟩

/-- A caller of `flagGap`: the module `[flagGapOf, flagGap]`, certified with count steps, a
constructor, a scalar setter and the Nat arithmetic of `lean.h`. -/
def flagGapOf (m n : Nat) : FlaggedPair := flagGap m n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean flagGapOf

/-- The claim of `flagGapOf` at its module. -/
example : CountedNatArithModuleCallRefines flagGapOf.certified.program
    (List.map Closing.Input.declaration
      [flagGapOf.certified.input,
        flagGapOf.certified.callee.CertiLean.Tactic.CountedCallerTests.flagGap.input])
    flagGapOf.certified.function flagGapOf.certified.declaration flagGapOf.certified.code :=
  flagGapOf.certified.refines

/-- The difference of two naturals twice in a pair inside `some` when it is a true difference,
else `none`, in a function of its own: one arm allocates no object (`none` is `lean_box(0)`), the
other increments the difference and allocates two constructors. -/
@[noinline] def gapPairOr (m n : Nat) : Option NatPair :=
  if m ≤ n then some ⟨n - m, n - m⟩ else none

/-- A caller of `gapPairOr`: the module `[gapPairOrOf, gapPairOr]`, certified with count steps,
a constructor without fields, two constructors and the Nat arithmetic of `lean.h`. -/
def gapPairOrOf (m n : Nat) : Option NatPair := gapPairOr m n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean gapPairOrOf

/-- The claim of `gapPairOrOf` at its module. -/
example : CountedNatArithModuleCallRefines gapPairOrOf.certified.program
    (List.map Closing.Input.declaration
      [gapPairOrOf.certified.input,
        gapPairOrOf.certified.callee.CertiLean.Tactic.CountedCallerTests.gapPairOr.input])
    gapPairOrOf.certified.function gapPairOrOf.certified.declaration gapPairOrOf.certified.code :=
  gapPairOrOf.certified.refines

/-- `gapPairOr` as a function of its own: the comparison is a hole of the search without counts
that covers the arms of its `cases`, and the Nat arithmetic of an arm is taken from the body. -/
def gapPairOrAlone (m n : Nat) : Option NatPair := if m ≤ n then some ⟨n - m, n - m⟩ else none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean gapPairOrAlone

/-- The claim of `gapPairOrAlone`. -/
example : CountedNatArithCallRefines gapPairOrAlone.certified.program gapPairOrAlone.certified.function
    gapPairOrAlone.certified.declaration gapPairOrAlone.certified.code :=
  gapPairOrAlone.certified.refines

/-- Two borrowed naturals in a new pair, with their difference (a call of `Nat.sub`): the
increments of the naturals come before the difference, so the Nat arithmetic of the body is found
past count steps. -/
def pairGap (m n : @& Nat) : NatPair × Nat := (⟨m, n⟩, n - m)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pairGap

/-- `pairGap` in a function of its own: the member increments its arguments before their
difference. -/
@[noinline] def pairGapMember (m n : @& Nat) : NatPair × Nat := (⟨m, n⟩, n - m)

/-- A caller of `pairGapMember` on borrowed arguments: the module `[pairGapOf, pairGapMember]`,
certified with count steps, constructors and the Nat arithmetic of `lean.h`. -/
def pairGapOf (m n : @& Nat) : NatPair × Nat := pairGapMember m n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pairGapOf

/-- The claim of `pairGapOf` at its module. -/
example : CountedNatArithModuleCallRefines pairGapOf.certified.program
    (List.map Closing.Input.declaration
      [pairGapOf.certified.input,
        pairGapOf.certified.callee.CertiLean.Tactic.CountedCallerTests.pairGapMember.input])
    pairGapOf.certified.function pairGapOf.certified.declaration pairGapOf.certified.code :=
  pairGapOf.certified.refines

/-- The remainder of two naturals (a call of `Nat.mod`) in a function of its own. -/
@[noinline] def remainderMember (m n : Nat) : Nat := m % n

/-- A caller of `remainderMember`: the module `[remainderOf, remainderMember]`, certified with count
steps and the Nat arithmetic of `lean.h`, since the claims without count steps exclude `Nat.mod`. -/
def remainderOf (m n : Nat) : Nat := remainderMember m n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean remainderOf

/-- The claim of `remainderOf` at its module. -/
example : CountedNatArithModuleCallRefines remainderOf.certified.program
    (List.map Closing.Input.declaration
      [remainderOf.certified.input,
        remainderOf.certified.callee.CertiLean.Tactic.CountedCallerTests.remainderMember.input])
    remainderOf.certified.function remainderOf.certified.declaration remainderOf.certified.code :=
  remainderOf.certified.refines

/-- The zero of `Fin n` at an instance of `NeZero n`. The 4.37 body returns a natural literal. -/
@[instance_reducible] def zeroFin (n : Nat) [NeZero n] : Inhabited (Fin n) := ⟨Fin.ofNat n 0⟩

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean zeroFin

#assert_axioms zeroFin.certified.refines zeroFin.certified.total

open Lean.Compiler.LCNF CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC
  CertiLean.Tactic.Header in
/-- A singleton function that binds and returns a small natural literal refines in the counted
Nat-arithmetic runtime. The entry and body facts belong to the same generated input. -/
theorem countedSingletonLiteralReturn {input : Closing.Input} (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {binding : LetDecl .impure} {literal : Nat}
    (shape : input.code = .let binding (.return binding.fvarId))
    (value : binding.value = .lit (.nat literal)) (range : literal < UInt32.size)
    (objectType : Direct.isObjectType binding.type = true) :
    CountedNatArithModuleCallRefines input.program ([input].map Closing.Input.declaration)
      input.function input.declaration input.code := by
  let selection : Closing.ContractSelection := {
    selected := fun _ => false
    ids := Contract.NatComparison.slicesIdentifiers
    ofNatSelected := fun _ _ => false
    ofNatIds := fun _ => OfNatClight.sliceIdentifiers
    ofIntSelected := fun _ => false
    ofIntIds := fun _ => OfNatClight.sliceIdentifiers
    scalarToInt64 := Contract.OfNat.scalarToInt64Identifier
    ofBitVecSelected := fun _ => false
    ofBitVecIds := fun _ => OfNatClight.sliceIdentifiers
    ofBitVecMk := Contract.OfBitVec.mkIdentifiers
    decIds := Contract.OfBitVec.decIdentifiers }
  have sliced : selection.Slices input.program := by constructor <;> simp [selection]
  have mapped : input.contractModuleFunctionsNat [input] [] selection false
      Contract.IntOfNat.lp64Identifiers [] input.declaration.name = some input.function := by
    simp [Closing.Input.contractModuleFunctionsNat, Closing.Input.contractModuleFunctions,
      Closing.moduleFunctions]
  refine ready.countedNatArithModuleCallRefinesOver_linked (members := [input]) [] (by simp)
    (base := dispatcher input.program) (projectionIds := dispatcherIds)
    (dataRuntimeIncludes_dispatcher input.program).isScalar sliced
    (intIds := Contract.IntOfNat.lp64Identifiers) (natSelected := []) (by simp) ?_ ?_
    (checked := []) (excluded := []) ?_ (by simp) ready.value mapped
  · intro entry entryHeap declaration member
    obtain rfl : declaration = input.declaration := by simpa using member
    let ghost := MpzGhost.withWord entry entryHeap
    let runtime := ContractLayer.extend (NatArithRun.extend (dispatcher input.program) ghost) ghost
    let callee := ready.callee body input.program runtime
    refine ⟨callee, rfl, rfl, mapped, ?_⟩
    change CalleeBodyReadyAt _ _ _ _ _ _ _ callee true [] input.code
    rw [shape]
    exact .natural (Classical.choice input.headerCertificates.2)
      (prims_withPartialApply_literalRefinement _) value range objectType (.return _)
  · simpa using ready.notExtern
  · apply Closing.Input.contractModuleLines
    · have small : literal < 2 ^ 63 := Nat.lt_of_lt_of_le range (by decide)
      simp [shape, ContractLine.checkCounted, ContractLine.checkCountedWith,
        value, ContractLine.checkValue, small]
    · simpa using ready.value

/-- The ordinary generated claim of `zeroFin` remains at the dispatcher. -/
example : CallRefines zeroFin.certified.program zeroFin.certified.function
    zeroFin.certified.declaration zeroFin.certified.code := zeroFin.certified.refines

/-- The stronger counted claim of the actual singleton recorded for `zeroFin`. -/
theorem zeroFin_counted : CountedNatArithModuleCallRefines zeroFin.certified.program
    (List.map Closing.Input.declaration [zeroFin.certified.input])
    zeroFin.certified.function zeroFin.certified.declaration zeroFin.certified.code :=
  countedSingletonLiteralReturn zeroFin.certified.ready.toCalleeEntryReady
    zeroFin.certified.ready.calleeBody (literal := 0) rfl rfl (by decide) rfl

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms zeroFin_counted

/-- The zero of `Fin n` inside `some`: a constructor after the call of `Nat.mod`. -/
def someZeroFin (n : Nat) [NeZero n] : Option (Fin n) := some (Fin.ofNat n 0)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean someZeroFin

/-- The remainder of the result of `addMax`, which the caller owns and releases after the call of
`Nat.mod` (a `dec` that is not persistent): certified with drops and the Nat arithmetic. -/
def remainderAfter (m n : Nat) : Nat := addMax m n % n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean remainderAfter

/-- The claim of `remainderAfter` at its module, from arguments that are big numbers. -/
example : Closing.Input.CountedDropsNatArithModuleCallRefines remainderAfter.certified.program
    (List.map Closing.Input.declaration
      [remainderAfter.certified.input,
        remainderAfter.certified.callee.CertiLean.Tactic.CountedCallerTests.addMax.input])
    remainderAfter.certified.function remainderAfter.certified.declaration
    remainderAfter.certified.code :=
  remainderAfter.certified.refines

/-- Whether a natural is zero (a call of `Nat.decEq`). -/
@[noinline] def isZeroNat (n : Nat) : Bool := n == 0

/-- Whether the second field of a pair is at most the first: the difference of the fields (a call
of `Nat.sub`), which the caller owns and releases after the call of `isZeroNat` (a `dec` that is
not persistent), on the fields of a structure: certified with drops and the Nat arithmetic at the
inline-closure header. -/
def pairGapZero (p : NatPair) : Bool := isZeroNat (p.second - p.first)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pairGapZero

/-- The claim of `pairGapZero` at its module, from arguments that are big numbers at the
parameters that the bodies drop or pass to a call of the module (here none). -/
example : HeaderCountedDropsNatArithModuleCallRefines pairGapZero.certified.program
    (List.map Closing.Input.declaration
      [pairGapZero.certified.input,
        pairGapZero.certified.callee.CertiLean.Tactic.CountedCallerTests.isZeroNat.input])
    pairGapZero.certified.function pairGapZero.certified.declaration pairGapZero.certified.code :=
  pairGapZero.certified.refines

/-- The smaller of `m` and `n` (`pickOwned`) if the first field of a pair is at most the second,
else `m`: the caller releases `n` in the second arm, and compares the fields of a structure, so
its module is certified with count steps and drops, without the Nat arithmetic, at the
inline-closure header. -/
def pickIfLe (p : NatPair) (m n : Nat) : Nat := if p.first ≤ p.second then pickOwned m n else m

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickIfLe

/-- The claim of `pickIfLe` at its module, from arguments that are big numbers at the parameters
that the bodies drop or pass to a call of the module (here `m` and `n`). -/
example : HeaderCountedDropsModuleCallRefines pickIfLe.certified.program
    (List.map Closing.Input.declaration
      [pickIfLe.certified.input,
        pickIfLe.certified.callee.CertiLean.Tactic.CountedCallerTests.pickOwned.input])
    pickIfLe.certified.function pickIfLe.certified.declaration pickIfLe.certified.code :=
  pickIfLe.certified.refines

open CertiLean CertiLean.CompCert.V318.Concrete.Runtime in
/-- The owned-big claim of `pickIfLe` at its module, at the big numbers `m` and `n`: the fields of
the borrowed parameter `p` go to locals that no list of the readiness holds. -/
example : OwnedBigCallRefinesAtPrims Source.Model.prims
    (fun _ => DataRuntime dispatcherBase pickIfLe.certified.program
      CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection)
    MpzGhost.withWord pickIfLe.certified.input.program
    CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
    (List.map Closing.Input.declaration
      [pickIfLe.certified.input,
        pickIfLe.certified.callee.CertiLean.Tactic.CountedCallerTests.pickOwned.input])
    pickIfLe.certified.input.function pickIfLe.certified.input.declaration
    [⟨.num `_uniq 5⟩, ⟨.num `_uniq 6⟩] pickIfLe.certified.input.code :=
  pickIfLe.certified.owned_big

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms pickIfLe.certified.owned_big

end CertiLean.Tactic.CountedCallerTests
