/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Body.Search
import CertiLean.EndToEnd.Closing.Route.RunCells
import CertiLean.Tactic.Axioms
import CertiLean.Contract.Route.All
import CertiLean.Tactic.Certify.ReadyReleases
import CertiLean.Tactic.Certify.Route.Arrays
import CertiLean.Tactic.Certify.Route.Reached
import CertiLean.Tactic.Certify.Route.Claim

section

/-!
# The source runs of the initializers of once cells

`CellSource` asks that the body of an initializer runs from every source state where the statics and
the earlier cells can be read. Here four bodies meet it, in every module and with every statics:

* `numZero` builds the object `Expr.num 0` (`CellSource.of_valueWith`);
* `negEarlier` builds an object around the value of an earlier cell;
* `byte` returns the scalar `7` (`CellSource.of_persistent`);
* `forwarded` returns the value of an earlier cell as it is.

A fifth body, `wrapped`, calls the function `wrap` of its module: the evaluation runs the body of
`wrap` too (`CellSource.of_initializerRun`). The evaluation of `CellSource.of_valueWith` rejects a body
with a `del` (`deleted`).

The bodies `one` and `minusOne` are those of `_closed_0 := Int.ofNat 1` and
`_closed_1 := Int.neg _closed_0`: calls of modeled externs on tagged words. The second one computes with
the value of the first (`WordsKnown`), and it is rejected when that value is not known
(`minusOne_unknown`). A call whose result is not a tagged word is rejected (`large_rejected`).

The initializers `numZero` and `negEarlier` meet the hypothesis of `CountedFilledCellRuns`
(`initializersRun`): from every initial world of every program without statics they run one after the
other.
-/

namespace CertiLeanTest.Certify.RouteCellRuns

open Lean Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd

/-- The body of `_closed_0 := Expr.num 0`. -/
def numZero : Code .impure :=
  .let ⟨⟨`x⟩, `x, ImpureType.tagged, .lit (.nat 0)⟩
    (.let ⟨⟨`y⟩, `y, ImpureType.object, .ctor ⟨`Expr.num, 0, 1, 0, 0⟩ #[.fvar ⟨`x⟩]⟩ (.return ⟨`y⟩))

/-- The body of `_closed_1 := Expr.neg _closed_0`. -/
def negEarlier : Code .impure :=
  .let ⟨⟨`x⟩, `x, ImpureType.object, .fap `c #[]⟩
    (.let ⟨⟨`y⟩, `y, ImpureType.object, .ctor ⟨`Expr.neg, 1, 1, 0, 0⟩ #[.fvar ⟨`x⟩]⟩ (.return ⟨`y⟩))

/-- The body of a scalar closed term. -/
def byte : Code .impure :=
  .let ⟨⟨`x⟩, `x, ImpureType.uint8, .lit (.uint8 7)⟩ (.return ⟨`x⟩)

/-- A body that returns the value of an earlier cell. -/
def forwarded : Code .impure := .let ⟨⟨`x⟩, `x, ImpureType.object, .fap `c #[]⟩ (.return ⟨`x⟩)

/-- The function `wrap x := Expr.neg x`. -/
def wrap : Decl .impure where
  name := `wrap
  levelParams := []
  type := ImpureType.object
  params := #[⟨⟨`a⟩, `a, ImpureType.object, false⟩]
  value := .code (.let ⟨⟨`r⟩, `r, ImpureType.object, .ctor ⟨`Expr.neg, 1, 1, 0, 0⟩ #[.fvar ⟨`a⟩]⟩
    (.return ⟨`r⟩))
  inlineAttr? := none

/-- The body of `_closed_2 := wrap (Expr.num 0)`. -/
def wrapped : Code .impure :=
  .let ⟨⟨`x⟩, `x, ImpureType.tagged, .lit (.nat 0)⟩
    (.let ⟨⟨`y⟩, `y, ImpureType.object, .ctor ⟨`Expr.num, 0, 1, 0, 0⟩ #[.fvar ⟨`x⟩]⟩
      (.let ⟨⟨`z⟩, `z, ImpureType.object, .fap `wrap #[.fvar ⟨`y⟩]⟩ (.return ⟨`z⟩)))

/-- A body that frees an object. -/
def deleted : Code .impure :=
  .let ⟨⟨`x⟩, `x, ImpureType.object, .ctor ⟨`Expr.num, 0, 0, 0, 1⟩ #[]⟩ (.del ⟨`x⟩ numZero)

/-- The handler that answers no call is sound. -/
theorem none_sound (P : List (Decl .impure)) (stored : Name → Option Runtime.Value)
    (names : List Name) (value : Name → Runtime.Value) :
    Closing.Pack.SoundWith false P stored names value fun _ _ _ => none :=
  fun _ _ _ found => nomatch found

variable {P : List (Decl .impure)} {base : Nat}
  {pointers : List (Name × CompCert.V318.Clight.Ident)}
  {slot cell otherSlot otherCell : CompCert.V318.Clight.Ident}

/-- The initializer of `Expr.num 0` runs, whatever the statics are. -/
theorem numZero_source :
    CellSource P base pointers [] [] (`c, ImpureType.object, slot, cell) numZero none :=
  .of_valueWith (scalars := false) (names := []) (fun _ => none_sound _ _ _ _)
    (fun _ member => nomatch member) rfl fun _ _ => rfl

/-- The initializer that reads the earlier cell `c` runs after it. -/
theorem negEarlier_source :
    CellSource P base pointers [(`c, ImpureType.object, slot, cell)] []
      (`d, ImpureType.object, otherSlot, otherCell) negEarlier none :=
  .of_valueWith (scalars := false) (names := [`c]) (fun _ => none_sound _ _ _ _)
    (fun _ member => .inr ⟨_, List.mem_cons_self, (List.mem_singleton.mp member).symm, rfl⟩) rfl
    fun _ _ => rfl

/-- The initializer of the scalar `7` runs. -/
theorem byte_source :
    CellSource P base pointers [] [] (`b, ImpureType.uint8, slot, cell) byte none :=
  .of_persistent fun _ _ _ => ⟨.scalar (.uint8 7), _,
    (Exec.let_iff _ _ _ _ _ _).mpr ⟨_, _, .literal .uint8, .return rfl⟩, rfl, .scalar (.uint8 7),
    fun _ same => nomatch same⟩

/-- An initializer that returns the value of the earlier cell `c` runs after it. -/
theorem forwarded_source :
    CellSource P base pointers [(`c, ImpureType.object, slot, cell)] []
      (`d, ImpureType.object, otherSlot, otherCell) forwarded none := by
  refine .of_persistent fun value state roots => ?_
  obtain ⟨typed, persistent⟩ := roots.cells _ List.mem_cons_self
  refine ⟨value `c, _, (Exec.let_iff _ _ _ _ _ _).mpr ⟨Source.Model.enter state, _,
    .fullApply .nil (Source.closedCall_prim ?_), .return rfl⟩, rfl, typed, persistent⟩
  have found : Closing.tablesStored pointers [(`c, ImpureType.object, slot, cell)] value `c =
      some (value `c) := StaticValues.storedWithCells_of_cell (List.mem_singleton_self _)
  exact (Runtime.Primitives.withWarmCells_call_stored found).symm ▸
    Runtime.WarmCellRead.read found persistent

/-- An initializer that calls a function of its module runs, by one evaluation of both bodies. -/
theorem wrapped_source :
    CellSource [wrap] base [] [] [] (`w, ImpureType.object, slot, cell) wrapped none :=
  .of_initializerRun 1 rfl fun _ _ => rfl

/-- The body of `_closed_0 := Int.ofNat 1`. -/
def one : Code .impure :=
  .let ⟨⟨`x⟩, `x, ImpureType.tagged, .lit (.nat 1)⟩
    (.let ⟨⟨`y⟩, `y, ImpureType.tobject, .fap ``Int.ofNat #[.fvar ⟨`x⟩]⟩ (.return ⟨`y⟩))

/-- The body of `_closed_1 := Int.neg _closed_0`. -/
def minusOne : Code .impure :=
  .let ⟨⟨`x⟩, `x, ImpureType.tobject, .fap `c #[]⟩
    (.let ⟨⟨`y⟩, `y, ImpureType.tobject, .fap ``Int.neg #[.fvar ⟨`x⟩]⟩ (.return ⟨`y⟩))

/-- The body of `Int.ofNat (2 ^ 31)`, whose value is a big integer. -/
def large : Code .impure :=
  .let ⟨⟨`x⟩, `x, ImpureType.tagged, .lit (.nat 2147483648)⟩
    (.let ⟨⟨`y⟩, `y, ImpureType.tobject, .fap ``Int.ofNat #[.fvar ⟨`x⟩]⟩ (.return ⟨`y⟩))

/-- The initializer of the integer `1` returns the tagged word `1`. -/
theorem one_source :
    CellSource [] base [] [] [] (`c, ImpureType.tobject, slot, cell) one (some 1) :=
  .of_valueWith (scalars := true) (names := []) (fun _ => Closing.Pack.wordCall?_sound)
    (fun _ member => nomatch member) rfl fun _ _ => rfl

/-- The initializer of `-1` runs after that of `1`, whose word it knows, and returns the word of
`-1`. -/
theorem minusOne_source :
    CellSource [] base [] [(`c, ImpureType.tobject, slot, cell)] [(`c, 1)]
      (`d, ImpureType.tobject, otherSlot, otherCell) minusOne (some 4294967295) :=
  .of_initializerRun 1 rfl fun _ _ => rfl

/-- Without the word of the earlier cell, the evaluation of `-1` has no result. -/
theorem minusOne_unknown (state : Runtime.State) :
    (initializerRun? [] [] [(`c, ImpureType.tobject, slot, cell)] 1 minusOne
      (valuesWithWords [] fun _ => .heap 0) state).isSome = false := rfl

/-- The evaluation rejects a call that allocates a big integer. -/
theorem large_rejected (value : Name → Runtime.Value) (state : Runtime.State) :
    initializerRun? [] [] [] 1 large value state = none := rfl

/-- The initializers of the cell `c` and of the cell `d`, which reads `c`. -/
def units (P : List (Decl .impure)) (slot cell otherSlot otherCell : CompCert.V318.Clight.Ident) :
    List CellUnit :=
  [{ cell := (`c, ImpureType.object, slot, cell), code := numZero, calls := P, pointers := [],
      cells := [] },
    { cell := (`d, ImpureType.object, otherSlot, otherCell), code := negEarlier, calls := P,
      pointers := [], cells := [(`c, ImpureType.object, slot, cell)] }]

/-- Combine two published objects into a fresh array. -/
def pairArray (capacity : Nat) : Code .impure :=
  .let ⟨⟨`x⟩, `x, ImpureType.object, .fap `c #[]⟩ <|
  .let ⟨⟨`y⟩, `y, ImpureType.object, .fap `d #[]⟩ <|
  .let ⟨⟨`n⟩, `n, ImpureType.tagged, .lit (.nat capacity)⟩ <|
  .let ⟨⟨`a⟩, `a, ImpureType.object, .fap ``Array.mkEmpty #[.erased, .fvar ⟨`n⟩]⟩ <|
  .let ⟨⟨`b⟩, `b, ImpureType.object, .fap ``Array.push #[.erased, .fvar ⟨`a⟩, .fvar ⟨`x⟩]⟩ <|
  .let ⟨⟨`r⟩, `r, ImpureType.object, .fap ``Array.push #[.erased, .fvar ⟨`b⟩, .fvar ⟨`y⟩]⟩
    (.return ⟨`r⟩)

/-- The last initializer reads the array after publication, in the same heap. -/
def arrayUnits (capacity : Nat) (a b c d e f g h : CompCert.V318.Clight.Ident) : List CellUnit :=
  let earlier := units [] a b c d
  let array := (`pair, ImpureType.object, e, f)
  earlier ++ [
    { cell := array, code := pairArray capacity, calls := [], pointers := [],
      cells := earlier.map CellUnit.cell, externs := .tables .none },
    { cell := (`copy, ImpureType.object, g, h), calls := [], pointers := [], cells := [array],
      code := .let ⟨⟨`x⟩, `x, ImpureType.object, .fap `pair #[]⟩ (.return ⟨`x⟩) }]

example (a b c d e f g h) : CellReplay.check 3 (arrayUnits 2 a b c d e f g h) = true := by
  validate_rfl

-- The second push would need reallocation.
example (a b c d e f g h) : CellReplay.check 3 (arrayUnits 1 a b c d e f g h) = false := by
  validate_rfl

-- Concrete replay checks the publication of each value and the read order.
example : CellReplay.check 2 (units [] slot cell otherSlot otherCell) = true := by validate_rfl

example : CellReplay.check 1 (units [] slot cell otherSlot otherCell) = false := rfl

example : CellReplay.check 2 (units [] slot cell otherSlot otherCell).reverse = false := rfl

-- A scalar has no publication worklist.
example : CellReplay.check 0
    [{ cell := (`b, ImpureType.uint8, slot, cell),
       code := byte, calls := [], pointers := [], cells := [] }] = true := rfl

/-- **The hypothesis of `CountedFilledCellRuns` can be met**: the two initializers run from the source
state of every initial world without statics, and return values. -/
theorem initializersRun {program : CompCert.V318.Concrete.CheckedProgram}
    {declarations : List (Decl .impure)} {strings : List (Name × String)}
    {memory : CompCert.V318.Concrete.Memory.State} {address : Name → SourceAddress}
    {allocation : BlockAllocation} {objects : SourceAddress → Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations [] strings memory address allocation
      objects) :
    ∃ value state, InitializersRun value (units P slot cell otherSlot otherCell)
      (GroundStatics.initialSourceOf allocation.sourceNext objects) state :=
  let sources (base : Nat) : CellsSource base [] [] [] (units P slot cell otherSlot otherCell) :=
    ⟨none, ⟨⟨rfl, List.nil_subset _, List.nil_subset _⟩, numZero_source⟩,
      none, ⟨⟨rfl, List.nil_subset _, List.Subset.refl _⟩, negEarlier_source⟩, trivial⟩
  let ⟨value, state, _, runs⟩ := world.exists_initializersRun sources nofun
    (show [`c, `d].Nodup by decide)
  ⟨value, state, runs⟩

/-- The evaluation rejects a body with a `del`. -/
theorem deleted_rejected (stored : Name → Option Runtime.Value) (value : Name → Runtime.Value)
    (state : Runtime.State) :
    Closing.Pack.runWith? false (fun _ _ _ => none) P stored [] value (Source.Model.enter state)
      deleted = none := rfl

-- A four-byte scalar fits after growing the initially empty string.
example :
    let (s, text) := CertiLean.Runtime.State.empty.allocate
      (CertiLean.Source.Model.stringObject "" 1)
    (CellReplay.externalCall ``String.push [text, .scalar (.uint32 0x1F642)] s).isSome = true :=
  rfl

-- Replacing an invalid word by the fallback character would certify a different call.
example (s : CertiLean.Runtime.State) (a : CertiLean.Runtime.Address) :
    CellReplay.pushText s a 0xD800 = none := rfl

/-- info: #assert_axioms: checked 13, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms numZero_source negEarlier_source byte_source forwarded_source wrapped_source
  one_source minusOne_source minusOne_unknown large_rejected
  deleted_rejected initializersRun GroundValueInitialWorld.exists_initializersRun RouteTie.reenter

end CertiLeanTest.Certify.RouteCellRuns

end

section

/-! # Constructor setter coverage on the counted route -/

namespace CertiLeanTest.Certify.RouteFilled

open Lean Lean.Compiler.LCNF CertiLean.CompCert.V318.Concrete.Runtime

private def x : FVarId := ⟨`x⟩
private def y : FVarId := ⟨`y⟩
private def info : CtorInfo := { name := `Wide.mk, cidx := 0, size := 0, usize := 1, ssize := 17 }
private def d : LetDecl .impure := ⟨x, `x, ImpureType.object, .ctor info #[]⟩
private def word (off : Nat) (next : Code .impure) : Code .impure :=
  .sset x 1 off y ImpureType.uint64 next

/-- Rewriting the first word does not initialize the second. -/
example : RouteWitness.filled? d (.uset x 0 y (word 0 (word 0 (.return x)))) = none := by
  rfl

/-- Writing a different object's field cannot close the pending constructor. -/
example : RouteWitness.filled? d
    (.uset x 0 y (word 0 (.sset y 1 8 y ImpureType.uint64 (.return x)))) = none := by
  rfl

/-- An object field is outside the range of size_t slots. -/
example : RouteWitness.fill? x { info with size := 1, ssize := 0 } (.initial 0)
    (.uset x 0 y (.return x)) = none := by
  rfl

/-- A scalar setter must start from the correct base word. -/
example : RouteWitness.filled? d
    (.uset x 0 y (word 0 (.sset x 0 8 y ImpureType.uint64 (.return x)))) = none := by
  rfl

/-- The trailing partial word starts initialized. Stores may arrive out of order. -/
example : FillChain x info (.return x) (.initial info.ssize)
    (word 8 (.uset x 0 y (word 0 (.return x)))) :=
  RouteWitness.fill?_sound _ _ _ _ _ rfl

/-- Two adjacent four-byte stores cover a full word. -/
example : RouteWitness.filled? d
    (.sset x 1 0 y ImpureType.uint32 (.sset x 1 4 y ImpureType.uint32
      (word 8 (.uset x 0 y (.return x))))) = some (.return x) := by
  rfl

private def z : FVarId := ⟨`z⟩
private def unpack (obj : FVarId) (ty : Expr) : LetDecl .impure := ⟨z, `z, ty, .unbox obj⟩

/-- A borrowed input and an owned input can supply adjacent words. The latter
has a checked decrement immediately after the unbox. -/
example : FillPath true x info (.return x) (.initial info.ssize)
    (.uset x 0 y (.let (unpack y ImpureType.uint32)
      (.sset x 1 0 z ImpureType.uint32 (.let (unpack y ImpureType.uint32)
        (.dec y 1 true false none (.sset x 1 4 z ImpureType.uint32 (word 8 (.return x)))))))) :=
  RouteWitness.scanFill?_sound _ _ _ _ _ _ rfl

/-- A drop of an unrelated object could release a partially initialized constructor. -/
example : RouteWitness.afterFill? true d (.let (unpack y ImpureType.uint32)
    (.dec x 1 true false none (.uset x 0 y (word 0 (word 8 (.return x)))))) = none := by
  rfl

/-- The tagged argument reasoning does not apply to a heap box. -/
example : RouteWitness.afterFill? true d (.let (unpack y ImpureType.uint64)
    (.dec y 1 true false none (.uset x 0 y (word 0 (word 8 (.return x)))))) = none := by
  rfl

/-- A heap-backed size argument for a constructor with another full word. -/
private def pairInfo : CtorInfo := { info with ssize := 8 }

private def pairBody (source released : FVarId) : Code .impure :=
  .let (unpack source ImpureType.usize)
    (.dec released 1 true false none
      (.uset x 0 z (.sset x 1 0 ⟨`hash⟩ ImpureType.uint64 (.return x))))

example : FillPath true x pairInfo (.return x) (.initial 8) (pairBody y y) true :=
  RouteWitness.scanFill?_sound _ _ _ _ _ _ rfl

/-- The heap-box rule needs both runtime support and the operand's exact decrement. -/
example : RouteWitness.scanFill? true x pairInfo (.initial 8) (pairBody y y) false = none := by rfl
example : RouteWitness.scanFill? true x pairInfo (.initial 8) (pairBody y x) true = none := by rfl
example : RouteWitness.scanFill? true x pairInfo (.initial 8) (pairBody x x) true = none := by rfl

/-- A constructor consisting of one `size_t` field could itself be a heap box.
Different local names alone do not prove that their addresses are distinct. -/
example : RouteWitness.scanFill? true x { info with ssize := 0 } (.initial 0)
    (.let (unpack y ImpureType.usize) (.dec y 1 true false none (.uset x 0 z (.return x))))
    true = none := by rfl

#assert_axioms ScalarReads.of_constructor ScalarReads.store ScalarReads.setWord ScalarReads.close
  ScalarsBut.of_constructor ScalarsBut.store ScalarsBut.scalarSet ScalarsBut.usizeSet ScalarsBut.close
  ScalarsBut.transport RouteStep.filled RouteWitness.fill?_sound RouteWitness.check_sound
  LocatedEntryRelation.countedDecCallGuarded RouteStep.beginFillWith Filling.preserve Filling.assign
  ScalarUnbox.taggedInput FillPath.consecutive FillPath.returns FillPath.letIn
  UnboxEvaluation.small UnboxEvaluation.atHeap BoxReads.ofHeap BoxReads.objectUnbox
  ScalarReads.countStore ScalarsBut.decrement ScalarsBut.release ScalarsBut.boxReads
  ScalarsBut.separate SeparateBox.live SeparateBox.frees
  WhileLive.decrement WhileLive.release WhileLive.preserve
  RouteStep.fillPathWith RouteWitness.scanFill?_sound
  RouteBodyReady.recursive RouteBodyReady.mono RouteNeeds.all_extends
  ScalarReads.agrees PendingConstructorRelationCore.freshValid
  PendingConstructorRelationCore.initialized_fieldAssignment
  LocatedEntryRelation.exists_referenceConstructorStepFilled
  LocatedEntryRelation.exists_scalarSetStepFilled LocatedEntryRelation.exists_usizeSetStepFilled
  LocatedEntryRelation.exists_scalarSetInternalStepFilled
  LocatedEntryRelation.exists_usizeSetInternalStepFilled
  LocatedEntryRelation.countedFramedScalarSetRecursiveStoreTo
  LocatedEntryRelation.countedFramedUSizeSetRecursiveStoreTo
  LocatedEntryRelation.countedFramedScalarSetInternalRecursiveStoreTo
  LocatedEntryRelation.countedFramedUSizeSetInternalRecursiveStoreTo
  LocatedEntryRelation.countedReferenceConstructorLetRecursiveScalarTo
  ScalarSetters.countedScalarSetRecursiveStoreTo ScalarSetters.countedUSizeSetRecursiveStoreTo
  Filling.setter Filling.close RouteStep.scalarSetTo RouteStep.usizeSetTo RouteStep.fill
  FillChain.returns FillChain.letIn WideCovered.next WideCovered.unchanged
  CalleeBodyReadyWith.liftDropsJoined RouteBodyReady.afterFill

end CertiLeanTest.Certify.RouteFilled

end

section

/-!
# The tie of a counted body

Checks of `RouteTie`, the tie of the world, the source state and the memory that the simulation of a
counted body carries, one part for each kind of node:

* `everySwitch`: it holds with every switch on at one closed memory, whose heap has an object for
  each part, so no theorem about it is vacuous;
* `containerRelease`: it holds with every switch on at a closed memory with a counted array of a
  constructor object, a thunk and a reference, whose release frees every object of the heap, and it
  holds after the release;
* `unroundedByteArray`: a byte array of capacity 1 meets its conditions in the block of 25 bytes that
  `lean_alloc_sarray` asks for, whose size is no multiple of 8;
* `scalarHeapReady_laws`: `ScalarHeapReady`, its part for the reads of scalar fields, survives the
  count changes, a release, the setters of scalar fields, a jump and the allocation of a closure;
* the calls of each contract table refine under the counts and the tie;
* it keeps its laws beside a second tie that is asked only when a flag is set.
-/

namespace CertiLeanTest.Certify.RouteTie

open Lean (Name)
open Lean.Compiler.LCNF (Decl)
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd (dispatcherIds)
open CertiLean.Source.Model (intObject)
open CertiLean.Tactic.Certify.ArrayCall (StringsDefined arrayEntries)
open CertiLean.Tactic.Header

/-- The tie holds with every switch on, with the state relation and the counts, at a heap with a
string, a constructor object with a `size_t` field and a scalar byte, a closure that holds it, a big
number, an array, a forced thunk and a byte array. -/
theorem everySwitch :
    ∃ (code : Name → Value) (ghost : MpzGhost) (entry allocation : BlockAllocation)
      (state : CertiLean.Runtime.State) (memory : Memory.State),
      ghost.Framed ∧ ghost.headed.Route entry ∧
      TieReady dispatcherIds
        (RouteTie (⟨true, true, true, true, true, true, true, true, false, true, true, true⟩ : RouteNeeds) code True ghost.headed entry) allocation
        state memory ∧
      state.heap 0 = some (.initialString "Lean") ∧
      state.heap 1 = some ⟨⟨.singleThreaded 1, 1, 2⟩, .constructor [.heap 0, .tagged 5] [7] [9]⟩ ∧
      state.heap 2 = some (.initialClosure `function 2 [.heap 1]) ∧
      state.heap 3 = some (intObject (2 ^ 64)) ∧
      state.heap 4 = some ⟨⟨.uncounted, 246, 0⟩, .array 1 1 [.tagged 5]⟩ ∧
      state.heap 5 = some ⟨⟨.uncounted, 251, 0⟩, .thunk (some (.tagged 5)) none⟩ ∧
      state.heap 6 = some ⟨⟨.uncounted, 248, 1⟩, .scalarArray 1 2 2 [1, 2]⟩ :=
  RouteTie.exists_every_kind dispatcherIds

/-- The tie holds with every switch on at a heap with a counted array of a constructor object that
holds a string, a forced thunk and a reference. The source release of the array empties the heap,
and it is a cold release of the block of the array, after which the tie holds again. -/
theorem containerRelease :
    ∃ (code : Name → Value) (ghost : MpzGhost) (entry allocation : BlockAllocation)
      (state later : CertiLean.Runtime.State) (memory finalMemory : Memory.State),
      ghost.Framed ∧ ghost.headed.Route entry ∧
      TieReady dispatcherIds
        (RouteTie (⟨true, true, true, true, true, true, true, true, false, true, true, true⟩ : RouteNeeds) code True ghost.headed entry) allocation
        state memory ∧
      state.heap 0 = some (.initialString "Lean") ∧
      state.heap 1 = some ⟨⟨.singleThreaded 1, 1, 1⟩, .constructor [.heap 0] [] []⟩ ∧
      state.heap 2 = some ⟨⟨.singleThreaded 1, 251, 0⟩, .thunk (some (.tagged 5)) none⟩ ∧
      state.heap 3 = some ⟨⟨.singleThreaded 1, 253, 0⟩, .ref (some (.tagged 5))⟩ ∧
      state.heap 4 = some ⟨⟨.singleThreaded 1, 246, 0⟩, .array 3 3 [.heap 1, .heap 2, .heap 3]⟩ ∧
      CertiLean.Runtime.SynchronousRelease [.heap 4] state [] later ∧
      (∀ address, later.heap address = none) ∧
      RefCountRuntimeLayer.ColdRelease memory (allocation.embedding 4) finalMemory ∧
      TieReady dispatcherIds
        (RouteTie (⟨true, true, true, true, true, true, true, true, false, true, true, true⟩ : RouteNeeds) code True ghost.headed entry) allocation
        later finalMemory :=
  RouteTie.exists_containerRelease dispatcherIds

/-- The memory with a byte array that holds the byte 7 at its only block, with the capacity 1: the
`24 + 1 * 1` bytes that `lean_alloc_sarray` asks `malloc` for, and the count 0 that
`lean_mark_persistent` leaves. -/
def unroundedMemory : Memory.State :=
  Option.getD
    (do
      let allocated ← Memory.empty.malloc 25
      let counted ← allocated.store .int32 .one 0 (.int 0)
      let headed ← counted.store .int32 .one 4 (.int (setHeaderTagOther 0 248 1))
      let sized ← headed.store .int64 .one 8 (.long 1)
      let bounded ← sized.store .int64 .one 16 (.long 1)
      bounded.store .int8Unsigned .one 24 (.int 7))
    Memory.empty

/-- `unroundedMemory` holds the count, the header word, the size, the capacity and the byte. -/
theorem unroundedMemory_objectBlock :
    ObjectBlock 0 (setHeaderTagOther 0 LeanHeader.constants.scalarArrayTag 1) [1, 1] [7]
      unroundedMemory .one where
  valid := by unfold Memory.State.validBlock; decide
  count := by unfold DecRef.CountAt; decide
  headerRead := by decide
  contents :=
    { usizeRead := fun index _ field => by
        match index with
        | 0 | 1 => cases field; decide
      scalarRead := fun index _ field => by
        match index with
        | 0 => cases field; decide }
  countWritable := by decide
  writable := by decide

/-- **A byte array in a block of 25 bytes meets the conditions of the tie**: `ObjectBlock` says
nothing of the size of the block, which the runtime does not round for a scalar array. -/
theorem unroundedByteArray (need : RouteNeeds) (code : Name → Value) (strings : Prop)
    (ghost : MpzGhost) (allocation : BlockAllocation) :
    RouteTie.Fresh need code strings ghost allocation
      ⟨⟨.uncounted, 248, 1⟩, .scalarArray 1 1 1 [7]⟩ unroundedMemory .one :=
  .byteArray (bytes := [7]) rfl rfl (by decide) unroundedMemory_objectBlock

/-- The scalar areas of the heap survive each node of a counted body, the setters of scalar and
`size_t` fields included. -/
theorem scalarHeapReady_laws (code : Name → Value) :
    KeepsIncrementZero ScalarHeapReady ∧ KeepsDecrement ScalarHeapReady ∧
      KeepsRelease ScalarHeapReady ∧ KeepsErase ScalarHeapReady ∧ KeepsFree ScalarHeapReady ∧
      KeepsJumpUp ScalarHeapReady ∧ KeepsPreserveTarget ScalarHeapReady ∧
      KeepsLetAssign ScalarHeapReady ∧ KeepsScalarStoreExtend ScalarHeapReady ∧
      KeepsClosureAllocation code ScalarHeapReady :=
  have keeps := ScalarHeapReady.keepsRouteStep (projectionIds := dispatcherIds) (code := code)
  ⟨keeps.increment, keeps.decrement, keeps.release, keeps.erase, keeps.free, keeps.jump,
    keeps.preserveTarget, keeps.letAssign, keeps.scalarStore, keeps.closure⟩

variable {need : RouteNeeds} {code : Name → Value} {strings : Prop} {ghost : MpzGhost}
  {entry : BlockAllocation} {projectionIds : ProjectionHeaderClight.Identifiers}

/-! ## Beside a second tie -/

/-- The tie and a tie that is asked only when a flag is set have the laws of the route together. -/
example (framed : ghost.Framed) (off : need.scalars = false) {flag : Bool}
    {other : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : flag = true → RouteKeeps projectionIds code other) :
    RouteKeeps projectionIds code fun allocation state memory =>
      RouteTie need code strings ghost entry allocation state memory ∧
        (flag = true → other allocation state memory) :=
  (RouteTie.keeps framed off).and (.flagged laws)

/-- With the reads of scalar fields they survive every step of the route together. -/
example (framed : ghost.Framed) {flag : Bool}
    {other : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : flag = true → RouteKeeps projectionIds code other) :
    KeepsRouteStep need.scalars projectionIds code fun allocation state memory =>
      RouteTie need code strings ghost entry allocation state memory ∧
        (flag = true → other allocation state memory) :=
  (RouteTie.step (need := need) framed).and (.flagged fun on => (laws on).step)

/-! ## The contract tables -/

section Tables

variable {program : CheckedProgram} {runtime : Runtime.Interface} {directContext : Direct.Context}
  {caller : Clight.Function} {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
  {R : Source.CallRel (CertiLean.Runtime.model primitives)}

/-- The exported `Nat` functions. -/
example (framed : ghost.Framed) [ghost.headed.Route entry]
    (includes : ContractLayer.IncludesOf Contract.NatCall.family.entries runtime ghost.headed)
    (defines :
      ∀ (op : Source.Model.NatCallOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions →
            ∃ parameterTypes resultType convention,
              fundef = .external (Contract.NatCall.family.entry op).external parameterTypes
                resultType convention)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withNatCalls.call Source.Model.enter Source.Model.leave name arguments state
          finalState result) :
    NatCallsRefineAt (WithCounts 0 (RouteTie need code strings ghost.headed entry)) program runtime
      projectionIds P primitives directContext caller R :=
  NatExternal.natCallsRefineAt ((RouteTie.tableKeeps framed).callInvariant projectionIds)
    includes defines closed

/-- The exact quotients of `Nat` and `Int`, in every program that contains the C file `unit`. -/
example {unit : CheckedProgram} (contains : program.input.Contains unit.input)
    (framed : ghost.Framed) [ghost.headed.Route entry] (slices : DivExact.Slices unit)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (layer : ContractLayer.Includes runtime ghost.headed)
    (natContracts :
      ContractLayer.IncludesOf Contract.NatDivExact.family.entries runtime ghost.headed)
    (intContracts : ContractLayer.IncludesOf Contract.IntDivExact.callEntries runtime ghost.headed)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable Source.Model.ExactOp.table).call Source.Model.enter
          Source.Model.leave name arguments state finalState result) :
    TableCallsRefineAt Source.Model.ExactOp.table
      (WithCounts 0 (RouteTie need code strings ghost.headed entry)) program runtime projectionIds P
      primitives directContext caller R (definitions := unit.input.definitions) :=
  (RouteTie.tableKeeps framed).exactCallsRefineAt contains slices isScalar layer natContracts
    intContracts (fun _ _ _ _ _ => id) closed

/-- Every operation of the `Array` table on arrays with any number of references, with the switches
`drops`, `arrays` and `writes`. -/
example (framed : ghost.Framed)
    (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (writes : ContractLayer.IncludesOf Contract.arrayWriteEntries runtime ghost)
    (defines :
      ∀ (op : Source.Model.ArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions →
            fundef = Tactic.Certify.ArrayCall.callee op)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable Source.Model.ArrayOp.countedTable).call Source.Model.enter
          Source.Model.leave name arguments state finalState result) :
    TableCallsRefineAt Source.Model.ArrayOp.countedTable
      (WithCounts 0 (RouteTie { need with drops := true, arrays := true, writes := true } code
        (StringsDefined program) ghost.headed entry)) program runtime projectionIds P primitives
      directContext caller R :=
  RouteTie.arrayCallsRefineAt framed includes (fun _ => writes) defines
    (fun op off =>
      Bool.noConfusion (off.symm.trans (RouteNeeds.hasArrayCall_eq_true rfl rfl rfl op))) id closed

/-- The reads of byte arrays, with the switch `bytes`. -/
example (on : need.bytes = true)
    (includes :
      ∀ (op : Source.Model.ByteArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions →
            ContractLayer.IncludesOf [Tactic.Certify.ByteArrayCall.entry op] runtime ghost)
    (defines :
      ∀ (op : Source.Model.ByteArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions →
            fundef = Tactic.Certify.ByteArrayCall.callee op)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable Source.Model.ByteArrayOp.table).call Source.Model.enter
          Source.Model.leave name arguments state finalState result) :
    TableCallsRefineAt Source.Model.ByteArrayOp.table
      (WithCounts 0 (RouteTie need code strings ghost entry)) program runtime projectionIds P
      primitives directContext caller R :=
  Tactic.Certify.ByteArrayCall.byteArrayCallsRefineAt (fun held => held.2.byteArrays on) includes
    defines (fun _ _ _ _ _ => id) closed

end Tables

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms everySwitch containerRelease unroundedByteArray scalarHeapReady_laws

end CertiLeanTest.Certify.RouteTie

end

section

/-!
# The counted route without writes into an array

`RouteNeeds` has the switch `writes` for a body that writes into an array in place, and `RouteTie`
asks for `ArraysWritable` when it is set. For a body without such a call the switch is off and
nothing more is asked for. The theorems here are about the tie without the switch, for every choice
of the other six, each proved from the theorem of the library:

* `tie`, `fresh`: the tie, and its conditions on a new object, follow from the other parts;
* `everyKind`: the closed instance with an object for each of these parts;
* `withoutScalars`, `reached`, `runFrom`: the tie without the scalar areas, the tie at the reached
  memories, and the runs from them;
* `releasedHeap`: a heap of released kinds stays one when a released object is allocated.
-/

namespace CertiLeanTest.Certify.RouteWrites

open Lean (Name)
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd
open CertiLean.Source.Model (intObject)
open CertiLean.Tactic.Certify.ArrayCall (ReadTie StringsDefined)
open CertiLean.Tactic.Certify.ByteArrayCall (ByteArrayHeld PayloadTie)

-- A closed array can be read even when the program has no permission to write to it.
local instance : ObjectReading := .constant

variable {drops closures tags scalars arrays bytes : Bool} {code : Name → Value} {strings : Prop}
  {ghost : MpzGhost} {entry allocation : BlockAllocation} {state : CertiLean.Runtime.State}
  {memory : Memory.State}

/-- The switches of a body that writes into no array. -/
abbrev switches (drops closures tags scalars arrays bytes : Bool) : RouteNeeds :=
  { drops, closures, tags, scalars, arrays, bytes }

/-- The tie is its parts under the six switches. -/
theorem tie (mpz : MpzTied ghost entry allocation state memory)
    (released : drops = true → ReleasedObjects allocation state memory)
    (scalarHeaders : drops = true →
      PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation state memory)
    (closureHeap : (drops || closures) = true →
      EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
    (others : tags = true → OtherHeaders allocation.embedding state.heap memory)
    (scalarHeap : scalars = true → ScalarHeapReady allocation state memory)
    (reads : arrays = true → ReadTie strings allocation state memory)
    (byteArrays : bytes = true → PayloadTie ByteArrayHeld allocation state memory) :
    RouteTie (switches drops closures tags scalars arrays bytes) code strings ghost entry allocation
      state memory :=
  { mpz, released, scalarHeaders, closureHeap, others, scalarHeap, reads, byteArrays
    byteSpace := nofun
    byteOwner := nofun
    floatArrays := nofun
    arrayWrites := nofun
    externals := nofun
    cellWrites := nofun
    tasks := nofun
    stringCaps := fun _ => nofun
    stringAreas := fun _ => nofun }

/-- The conditions on a new object are those of the parts under the six switches. -/
theorem fresh {object : CertiLean.Runtime.HeapObject} {block : Block} {containers : Bool}
    (released : drops = true → ReleasedObjects.Fresh allocation object memory block containers)
    (mpz : ∀ value, object.payload = .mpz value → ghost.mpzOf memory block = some value)
    (scalarHeaders : drops = true → ∀ kind, object.payload.ScalarOf kind →
      object.header.references ≠ .uncounted → SpecialHeader kind memory block)
    (closureHeap : (drops || closures) = true → ∀ function arity fixedArgs,
      object.payload = .closure function arity fixedArgs →
        ClosureBlockRelation allocation.embedding code object.header function arity fixedArgs memory
          block)
    (others : tags = true →
      (¬ ∃ objectFields usizeFields scalarBytes,
        object.payload = .constructor objectFields usizeFields scalarBytes) →
        memory.validBlock block → HeaderTagRelation memory block object.header.tag)
    (scalarHeap : scalars = true → ∀ objectFields usizeFields scalarBytes,
      object.payload = .constructor objectFields usizeFields scalarBytes →
        ConstructorScalarRelation objectFields usizeFields scalarBytes memory block)
    (reads : arrays = true → ReadTie.Fresh strings allocation object memory block)
    (byteArrays : bytes = true → ByteArrayHeld object.payload memory (.pointer block Offset.zero)) :
    RouteTie.Fresh (switches drops closures tags scalars arrays bytes) code strings ghost allocation
      object memory block containers :=
  { released, mpz, scalarHeaders, closureHeap, others, scalarHeap, reads, byteArrays
    byteSpace := nofun
    byteOwner := nofun
    floatArrays := nofun
    arrayWrites := nofun
    externals := nofun
    cellWrites := nofun
    tasks := nofun
    stringCaps := fun _ => nofun
    stringAreas := fun _ => nofun }

/-- The tie holds with the six switches on at a heap with an object for each part. -/
theorem everyKind (projectionIds : ProjectionHeaderClight.Identifiers) :
    ∃ (code : Name → Value) (ghost : MpzGhost) (entry allocation : BlockAllocation)
      (state : CertiLean.Runtime.State) (memory : Memory.State),
      ghost.Framed ∧ ghost.headed.Route entry ∧
      TieReady projectionIds
        (RouteTie (switches true true true true true true) code True ghost.headed entry) allocation
        state memory ∧
      state.heap 0 = some (.initialString "Lean") ∧
      state.heap 1 = some (ConstructorImage.sourceObject ⟨1, [.ref 0, .tagged 5], [7], [9]⟩
        [.heap 0, .tagged 5]) ∧
      state.heap 2 = some (.initialClosure `function 2 [.heap 1]) ∧
      state.heap 3 = some (intObject (2 ^ 64)) ∧
      state.heap 4 = some ⟨⟨.uncounted, 246, 0⟩, .array 1 1 [.tagged 5]⟩ ∧
      state.heap 5 = some ⟨⟨.uncounted, 251, 0⟩, .thunk (some (.tagged 5)) none⟩ ∧
      state.heap 6 = some ⟨⟨.uncounted, 248, 1⟩, .scalarArray 1 2 2 [1, 2]⟩ := by
  obtain ⟨code, ghost, entry, allocation, state, memory, framed, route, ⟨relation, counts, tied⟩,
    objects⟩ := RouteTie.exists_every_kind projectionIds
  exact ⟨code, ghost, entry, allocation, state, memory, framed, route,
    ⟨relation, counts, { tied with
      arrayWrites := nofun
      externals := nofun
      cellWrites := nofun
      tasks := nofun
      stringCaps := fun _ => nofun
      stringAreas := fun _ => nofun }⟩, objects⟩

/-- The tie holds without its part on the scalar areas. -/
theorem withoutScalars
    (tied : RouteTie (switches drops closures tags scalars arrays bytes) code strings ghost entry
      allocation state memory) :
    RouteTie (switches drops closures tags false arrays bytes) code strings ghost entry allocation
      state memory :=
  tied.withoutScalars

/-- The tie is kept along reached memories. -/
theorem reached {reserved : Block → Prop}
    {initial : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (reached : ReachedFrom initial code reserved allocation state memory)
    (filled : scalars = true → ScalarHeapReady allocation state memory)
    (ready : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, initial allocation state memory →
        ClosureCallerReady projectionIds code allocation state memory reserved ∧
          ∀ block, reserved block → memory.validBlock block)
    (started : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, initial allocation state memory →
        ∃ entry : BlockAllocation, RouteTie (switches drops closures tags false arrays bytes) code strings
          allocation.digits.ghost entry allocation state memory) :
    RouteTie (switches drops closures tags scalars arrays bytes) code strings
      allocation.digits.ghost allocation allocation state memory :=
  reached.routeTie filled ready started

/-- A claim over `StringsDefined`, covering the array operations that read strings or thunks,
gives runs from memories reached under the same predicate. -/
theorem runFrom {codes : Name → Value} {globals : GlobalInfo} {base : MpzGhost → Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {held : CertiLean.Runtime.State → (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    {start : (Block → Prop) → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (refines : RouteWarmModuleCallRefinesAt codes globals
      (switches drops closures tags scalars arrays bytes) base primitives warm program projectionIds P
      function declaration code (StringsDefined program))
    (ready : ∀ {reserved allocation state memory}, start reserved allocation state memory →
      ClosureCallerReady projectionIds codes allocation state memory reserved ∧
        ∀ block, reserved block → memory.validBlock block)
    (tied : ∀ {reserved allocation state memory}, start reserved allocation state memory →
      ∃ entry : BlockAllocation, RouteTie (switches drops closures tags false arrays bytes) codes
        (StringsDefined program) allocation.digits.ghost entry allocation state memory)
    (premise : ReachedPremise (switches drops closures tags scalars arrays bytes) warm held)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model (primitives.closeCallsAt globals P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (CertiLean.Runtime.model (primitives.closeCallsAt globals P)) .empty entryState code
        (.returned result bodyState)) :
    CountedRunFrom start program codes
      (fun entry entryHeap =>
        base (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds (held state) function (GeneratedValueType · declaration.type)
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  refines.runFrom ready tied premise typed bound execution

/-- A heap of released kinds survives the allocation of an object of these kinds. -/
theorem releasedHeap {closures bigs scalars arrays thunks : Bool} :
    KeepsAllocation (fun _ object _ _ => object.Released closures bigs scalars arrays thunks)
      fun _ state _ => state.ReleasedHeap closures bigs scalars arrays thunks :=
  fun _ _ _ _ _ _ _ _ _ _ same _ _ _ released heap => heap.insert same released

/-- info: #assert_axioms: checked 7, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms tie fresh everyKind withoutScalars reached runFrom releasedHeap

end CertiLeanTest.Certify.RouteWrites

end
