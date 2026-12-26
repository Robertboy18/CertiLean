/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Body.Search
import CertiLean.EndToEnd.Closing.Route.RunCells
import CertiLean.Tactic.Axioms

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
