/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for the rows of the externs whose C function is `static inline`

`certilean f` at an extern with a row of `Tactic.Header.Inline` adds `f.certified.refines`, the
claim that the body of the C function implements the source step of `f`. The tests take one row of
each kind: `Nat.land` (arithmetic over the contract of `lean_nat_big_land`), `Nat.beq` (the claim of
`Nat.decEq`, whose C function it has), `Array.size`, `String.decEq` and `ByteArray.uget` (objects),
`Int.divExact` (numbers whose second divides the first), `USize.ofNat` (under
`System.Platform.numBits = 64`) and `Lean.Internal.isStage0` (a constant of the build). A second
`certilean Nat.land` is rejected.

With `certified.callerHeaps` a row whose tie has a condition on the memory of the caller also gets
the claim on every constructed caller graph, which has none. The tests take rows of five ties, and
then check that every such row of the table has the claim. A tie that no instance of `OnGraphs`
proves gives no such claim.

Rejected as rows: a theorem that is not a claim, an extern with another C function, the claim of
`Nat.add` for another extern with its C function, by the source step and, when the statement names
the extern, by the C types, the claims of `Nat.add` and `Nat.modCore` for functions with their C
functions that subtract, also when an instance in scope gives these functions the calls of `Nat.add`
or lets every value stand for every number, or when a table of this file gives them the step of
`Nat.add`, a claim whose tie has a condition that a report cannot name, a code with an external
function that has no contract, an extern with a row, and a claim about some calls of `Nat.beq`,
which has the claim of `Nat.decEq` about all of them, whichever of the two rows comes first.
Rejected as claims: a source step about another function than the one it names, a code whose
contract is about its own function, since the claim would restate the contract, a source step that
no call has, and a tie that no memory satisfies. A code with a call through a cast has no list of
the functions that it calls, and a tie with one of the known conditions at other parameters has no
text.
-/

open Lean Meta
open CertiLean CertiLean.Tactic.Header.Inline
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-! ## Certificates -/

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean ST.Internal.Void.mk

/-- A void result has the object ABI even though void parameters disappear. -/
example : Refines (Source.Model.RefOp.table.Step .token) Untied Token.code :=
  ST.Internal.Void.mk.certified.refines

/-- The rule for tagged arguments cannot justify a call consuming a heap reference. -/
example (ty : CertiLean.Runtime.Value) (p : CertiLean.Runtime.Address) (s t r) :
    ¬ Source.Model.RefOp.table.Step .token [ty, .heap p] s t r := by
  rintro ⟨_, _, same, _⟩
  cases same

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean System.Platform.getTarget

/-- The wrapper reads the target from its own literal, even with unrelated globals. -/
example : RefinesLiteral (Source.Model.FreshCall.table.Step (.build .target))
    Source.Model.BuildText.target.literal
    (BuildString.code Source.Model.BuildText.target.symbol Source.Model.BuildText.target.literal) :=
  System.Platform.getTarget.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Lean.version.getSpecialDesc

/-- The version suffix may be empty. The same allocation proof applies. -/
example : RefinesLiteral (Source.Model.FreshCall.table.Step (.build .specialDesc))
    Source.Model.BuildText.specialDesc.literal (BuildString.code
      Source.Model.BuildText.specialDesc.symbol Source.Model.BuildText.specialDesc.literal) :=
  Lean.version.getSpecialDesc.certified.refines

/-- A stored NUL would truncate a literal. The copy contract excludes that input. -/
example (m out : Concrete.Memory.State) (v : Concrete.Value)
    (ghost : MpzGhost) (args : List Concrete.Value) (s : String) (nul : '\x00' ∈ s.toList) :
    ¬ (BuildString.copy s).rule ghost args m v out := by
  rintro ⟨_, _, ok, _⟩
  exact ok nul


set_option certified.callerHeaps true in
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Task.get

/-- The read transfers ownership to the caller, including on the task's last release. -/
example : Refines (Source.Model.WaitOp.table.Step .get) Tactic.Header.Inline.Task.Tasks
    Tactic.Header.Inline.Task.get :=
  _root_.Task.get.certified.refines

/-- A caller graph supplies the counts and the task layout for that transfer. -/
example : GraphRefines (Source.Model.WaitOp.table.Step .get)
    Tactic.Header.Inline.Task.get Untied :=
  _root_.Task.get.certified.refines_graph

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Nat.land

/-- The header call now also computes the Lean value on every pair of naturals. -/
example : (NatArith.code .land).ComputesNat Nat.land := Nat.land.certified.total

/-- The certificate of `Nat.land` is about the body of `lean_nat_land` and the source step of
`Nat.land`, over contracts that name other functions. -/
example : Refines (Source.Model.Prim ``Nat.land) (NatArith.tie .land) (NatArith.code .land) :=
  Nat.land.certified.refines

/-- info: "lean_nat_land" -/
#guard_msgs in
#eval (NatArith.code .land).symbol

/-- info: ["lean_is_scalar", "lean_nat_big_land"] -/
#guard_msgs in
#eval (NatArith.code .land).externals

/--
error: certilean: R (record): Nat.land.certified.refines exists already; certilean adds it
-/
#guard_msgs in
certilean Nat.land

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Nat.beq

/-- The certificate of `Nat.beq` is about every pair of numbers. -/
example : Refines (Source.Model.Prim ``Nat.beq) MpzTied (Compare.code .eq) :=
  Nat.beq.certified.refines

/-- The C comparison also agrees with the Boolean alias on every pair. -/
example : (Compare.code .eq).Tests Tactic.Header.Inline.Numbers.nat Nat.beq :=
  Nat.beq.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Int.emod

/-- The source statement keeps the signed Euclidean convention at negative inputs. -/
example : (IntArith.code (.division .emod)).ComputesInt Int.emod :=
  Int.emod.certified.total

set_option certified.callerHeaps true in
/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Array.size

/-- The boxed size agrees with the number of elements, for every element type
and every array whose length can be represented by the tag. -/
example (α : Type) :
    Length.Boxed Tactic.Header.Inline.Array.size (.objects α) _root_.Array.size :=
  _root_.Array.size.certified.total α

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms _root_.Array.size.certified.refines_graph

/-- The certificate of `Array.size` uses no contract. -/
example : Tactic.Header.Inline.Array.size.contracts = [] ∧
    Refines (Source.Model.ArrayOp.table.Step .size) Objects Tactic.Header.Inline.Array.size :=
  ⟨rfl, _root_.Array.size.certified.refines⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean String.decEq

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean ByteArray.uget

/-- The erased bound is the bound on the original array index. -/
example : ScalarRead.Gets .byte .word (ScalarArray.get .byte .word)
    ScalarRead.bytes ByteArray.size USize.toNat id (@ByteArray.uget) :=
  ByteArray.uget.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Int.divExact

/-- The lowering handles every signed exact division step. -/
example : Refines (Source.Model.ExactOp.table.Step .int) MpzTied (ExactDivision.code .int) :=
  Int.divExact.certified.refines

/-- Total correctness uses the same divisibility proof as the Lean function. -/
example : (ExactDivision.code .int).ComputesExactQuotient Numbers.int Int.divExact :=
  Int.divExact.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean USize.ofNat

/-- The source theorem covers every natural, with the original LP64 premise. -/
example (width : System.Platform.numBits = 64) :
    (OfNat.code .nat .usize).Converts Numbers.nat id (Word.output USize) USize.ofNat :=
  USize.ofNat.certified.total width

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Lean.Internal.isStage0

/-! ## Rejected rows -/

/-- error: the conclusion of notClaim is not `Refines step tie code` -/
#guard_msgs in
@[inline_row Nat.add]
theorem notClaim : True := trivial

/-- error: Nat.sub is not implemented by the C function lean_nat_add -/
#guard_msgs in
@[inline_row Nat.sub]
theorem otherSymbol : Refines (Source.Model.Prim ``Nat.add) MpzTied (NatArith.code .add) :=
  NatArith.refines .add

/-- An extern with the C function of `Nat.add` that is not `Nat.add`. -/
@[extern "lean_nat_add"]
opaque addWord : UInt32 → UInt32

/-- error: the source step of otherStep is not the one of addWord -/
#guard_msgs in
@[inline_row addWord]
theorem otherStep : Refines (Source.Model.Prim ``Nat.add) MpzTied (NatArith.code .add) :=
  NatArith.refines .add

/-- error: the C function of the claim has other types than a call of addWord -/
#guard_msgs in
@[inline_row addWord]
theorem otherTypes :
    Refines (.given ``addWord (Source.Model.Prim ``Nat.add)) MpzTied (NatArith.code .add) :=
  NatArith.refines .add

/-- An extern with the C function and the type of `Nat.add` that subtracts. -/
@[extern "lean_nat_add"]
def subtract (a b : Nat) : Nat := a - b

/-- error: the source step of notOpaque is not the one of subtract -/
#guard_msgs in
@[inline_row subtract]
theorem notOpaque :
    Refines (.given ``subtract (Source.Model.Prim ``Nat.add)) MpzTied (NatArith.code .add) :=
  NatArith.refines .add

/-- A state without objects. -/
def noObjects : CertiLean.Runtime.State := { Sample.state with heap := fun _ => none }

/-- The addition is not the call of `subtract` on 2 and 1, so no claim about it can be stated as one
about `subtract` (`Step.of`). -/
theorem not_subtract : ¬ Step.Within (Source.Model.Prim ``Nat.add) (.calls subtract) := by
  intro within
  obtain ⟨a, _, _, same, first, b, _, _, same', second, -, result⟩ :=
    within (state := noObjects)
      ⟨fun _ _ found => absurd found.symm (Option.some_ne_none _),
        fun _ _ found => absurd found.symm (Option.some_ne_none _)⟩
      (.natAdd (.small (n := 2) (by decide)) (.small (n := 1) (by decide))
        (.natImmediate (by decide)))
  cases same
  cases same'
  have two : a = 2 := by
    rcases first with first | first
    · exact (CertiLean.Runtime.Value.tagged.inj first).symm
    · exact first.unique (.small (by decide))
  have one : b = 1 := by
    rcases second with second | second
    · exact (CertiLean.Runtime.Value.tagged.inj second).symm
    · exact second.unique (.small (by decide))
  subst two one
  exact absurd (Source.Model.NatRep.unique result (.small (n := 3) (by decide))) (by decide)

/-- An extern with the C function and the type of `Nat.modCore` that subtracts. -/
@[extern "lean_nat_mod"]
def subtractToo (a b : Nat) : Nat := a - b

/-- error: the source step of otherFunction is not the one of subtractToo -/
#guard_msgs in
@[inline_row subtractToo]
theorem otherFunction :
    Refines (.of (.calls Nat.modCore) NatArith.ModCoreStep NatArith.ModCoreStep.within) Counted
      (NatArith.code .mod) :=
  NatArith.modCore_refines

/-! ### Another interpretation of the values

The calls of a Lean function depend on instances. A row may use only those that the library declares
with their classes, whatever instance is in scope. -/

section OtherCalls

/-- The calls of every function of two natural numbers are those of the addition. -/
local instance (priority := 2000) additionCalls : Callable (Nat → Nat → Nat) where
  Call _ := Source.Model.Prim ``Nat.add

/-- error: the source step of otherCalls is not the one of subtract -/
#guard_msgs in
@[inline_row subtract]
theorem otherCalls :
    Refines
      (.of (.calls subtract) (Source.Model.Prim ``Nat.add) (by intro _ _ _ _ _ step; exact step))
      MpzTied (NatArith.code .add) :=
  NatArith.refines .add

end OtherCalls

section OtherNumbers

/-- Every value stands for every natural number. -/
local instance (priority := 2000) anyNumber : Represents Nat where
  Is _ _ _ := True

/-- error: the source step of otherNumbers is not the one of subtractToo -/
#guard_msgs in
@[inline_row subtractToo]
theorem otherNumbers :
    Refines
      (.of (.calls subtractToo) NatArith.ModCoreStep (by
        rintro _ _ _ _ - ⟨_, _, _, _, rfl, -⟩
        exact ⟨0, _, _, rfl, trivial, 0, _, _, rfl, trivial, rfl, trivial⟩))
      Counted (NatArith.code .mod) :=
  NatArith.modCore_refines

end OtherNumbers

/-- The outcomes of natural numbers that the library declares, under another name. -/
@[instance_reducible] def otherOutcome : Outcome Nat := inferInstance

/-- A table that gives `subtract` the step of `Nat.add`. -/
def wrongTable : Source.Model.CallTable Unit :=
  ⟨fun _ => ``subtract, fun _ => "lean_nat_add", fun _ => [], fun _ => Source.Model.Prim ``Nat.add,
    fun _ => rfl⟩

/-- error: the source step of wrongRow is not the one of subtract -/
#guard_msgs in
@[inline_row subtract]
theorem wrongRow : Refines (wrongTable.Step ()) MpzTied (NatArith.code .add) :=
  NatArith.refines .add

/-- Steps, each with the function that it is meant for. -/
def steps : List (Step × Lean.Name) := [
  (Step.unary UInt8.toNat, ``UInt8.toNat),
  (@Step.unary _ _ _ otherOutcome UInt8.toNat, ``UInt8.toNat),
  (Source.Model.ArrayOp.table.Step .size, ``Array.size),
  (wrongTable.Step (), ``subtract)]

/-- info: [true, false, true, false] -/
#guard_msgs in
#eval show MetaM _ from do
  (← elementsOf (mkConst ``steps)).mapM fun pair => do
    isStepOf (pair.getArg! 2) (← nameOf (pair.getArg! 3))

/-- The tie of the big numbers with one more condition, which holds of every state. -/
def Unnamed : Tie := fun ghost entry caller state memory =>
  MpzTied ghost entry caller state memory ∧ state = state

/-- error: the tie of unnamed has a condition that a report cannot name -/
#guard_msgs in
@[inline_row Nat.add]
theorem unnamed : Refines (Source.Model.Prim ``Nat.add) Unnamed (NatArith.code .add) :=
  have same : Unnamed = MpzTied := by
    funext ghost entry caller state memory
    simp [Unnamed]
  same ▸ NatArith.refines .add

/-- The code of `UInt8.toNat` that also declares `lean_big_usize_to_nat`, which the body names and
no small word reaches, as an external function. The claim has no contract of it. -/
def noContract : Code :=
  { ToNat.code .uint8 with callees := (ToNat.code .uint8).callees ++ [ToNat.bigUSize] }

/-- error: declaresMore has no contract of the external function lean_big_usize_to_nat -/
#guard_msgs in
@[inline_row UInt8.toNat]
theorem declaresMore : Refines (Step.unary UInt8.toNat) MpzTied noContract :=
  refines_unary ⟨by decide +kernel, by decide +kernel, nofun⟩ rfl rfl fun setting a _ passed => by
    subst passed
    exact ToNat.returned .uint8 ⟨setting.within.part
      (List.cons_subset_cons _ (List.subset_append_left _ _)) (fun _ => id) (fun _ => id),
      setting.framed, setting.data, setting.contracts, setting.ready⟩ a

/-- error: Nat.add has a row already -/
#guard_msgs in
@[inline_row Nat.add]
theorem secondRow : Refines (Source.Model.Prim ``Nat.add) MpzTied (NatArith.code .add) :=
  NatArith.refines .add

/-- The call of `Nat.beq` on 0 and 0. -/
def Zeros : Step := fun arguments state finalState result =>
  arguments = [.tagged 0, .tagged 0] ∧ finalState = state ∧ result = .scalar (.uint8 1)

/-- It is one. -/
theorem Zeros.within : Zeros.Within (.calls Nat.beq) := by
  rintro _ _ _ _ - ⟨rfl, -, rfl⟩
  exact ⟨0, _, _, rfl, .inl rfl, 0, _, _, rfl, .inl rfl, rfl, rfl⟩

/-- error: Nat.beq has the claim of Nat.decEq already -/
#guard_msgs in
@[inline_row Nat.beq]
theorem fewerCalls : Refines (.of _ Zeros Zeros.within) MpzTied (Compare.code .eq) :=
  (Compare.refines .eq).mono
    (by
      rintro _ _ _ _ ⟨rfl, rfl, rfl⟩
      exact .natDecEq (.small (n := 0) (by decide)) (.small (n := 0) (by decide)))
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.mpzTied
      ⟨[.tagged 0, .tagged 0], Sample.state, _, ⟨rfl, rfl, rfl⟩, by passes⟩)

/-- error: Nat.beq has a row, which the claim of Nat.decEq would replace -/
#guard_msgs in
run_meta withoutModifyingEnv do
  let some row := (rowExtension.getState (← getEnv)).find? (·.function == ``Nat.decEq)
    | throwError "Nat.decEq has no row"
  -- The rows of a file that has one of `Nat.beq` and none of `Nat.decEq`.
  modifyEnv (rowExtension.setState · #[{ row with function := ``Nat.beq }])
  addRow row

/-- With both rows, from two modules that do not import each other, `Nat.beq` has the claim about
all calls. -/
example : True := by
  run_tac withoutModifyingEnv do
    modifyEnv (rowExtension.modifyState · (·.push
      { function := ``Nat.beq, symbol := "lean_nat_dec_eq", claim := ``fewerCalls }))
    let some found ← inlineClaim? ``Nat.beq | throwError "Nat.beq has no claim"
    unless found.row.function == ``Nat.decEq do throwError "the claim is {found.row.claim}"
  trivial

/-! ## The tie of a claim in a report -/

/-- What a report says of the tie of the claim `claim` (`tieText?`). -/
def tieOf (claim : Name) : MetaM (Option (Array String × Array String)) := do
  let some tie := (← getConstInfo claim).type.getForallBody.getAppArgs[1]? | return none
  return tieText? (← getEnv) tie

/-- info: some (#[], #["the MPZ tie at every ghost of the route"]) -/
#guard_msgs in
#eval tieOf ``Nat.land.certified.refines

/--
info: some
  (#["ArrayCall.ArrayTie caller", "StringCall.StringTie caller", "ThunkCall.ThunkTie caller", "CountsReady caller"],
    #[])
-/
#guard_msgs in
#eval tieOf ``Array.size.certified.refines

/--
info: some (#["PayloadTie (ScalarArrayCall.Held .byte) caller (every byte array is at its block)"], #[])
-/
#guard_msgs in
#eval tieOf ``ByteArray.uget.certified.refines

/-- info: some (#[], #[]) -/
#guard_msgs in
#eval tieOf ``Lean.Internal.isStage0.certified.refines

/-- info: none -/
#guard_msgs in
#eval tieOf ``unnamed

/-- Ties with one of the known conditions at parameters that the text does not give: the counts at
least 17 below the largest one, the arrays without their counts, the strings with another reading,
and the big numbers at the world of the caller. -/
def otherParameters : List Tie := [
  fun _ _ => CountsReady 17,
  fun _ _ => Tactic.Certify.ArrayCall.ArrayTieAt fun _ => .uncounted,
  fun _ _ => @Tactic.Certify.StringCall.StringTie ObjectReading.constant,
  fun ghost _ caller => MpzTied ghost caller caller]

/-- info: [none, none, none, none] -/
#guard_msgs in
#eval show MetaM _ from do
  (← elementsOf (mkConst ``otherParameters)).mapM fun tie => return tieText? (← getEnv) tie

/-! ## Fresh arrays and thunks -/

set_option certified.callerHeaps true in
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Array.emptyWithCapacity

set_option certified.callerHeaps true in
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Array.mkEmpty

set_option certified.callerHeaps true in
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Thunk.pure

/-- The array wrappers share the same body and the same allocation primitive. -/
example : reserveArray.contracts = [Contract.allocObjectEntry] ∧
    GraphRefines (Source.Model.ArrayOp.table.Step .emptyWithCapacity) reserveArray Untied ∧
    GraphRefines (Source.Model.ArrayOp.table.Step .mkEmpty) reserveArray Untied :=
  ⟨rfl, _root_.Array.emptyWithCapacity.certified.refines_graph,
    _root_.Array.mkEmpty.certified.refines_graph⟩

/-- The thunk wrapper uses the small-object allocator. -/
example : pureThunk.contracts = [Contract.allocSmallObjectEntry] ∧
    GraphRefines (Source.Model.RefOp.table.Step (.make .forced)) pureThunk Untied :=
  ⟨rfl, _root_.Thunk.pure.certified.refines_graph⟩

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms _root_.Array.emptyWithCapacity.certified.refines_graph
  _root_.Array.mkEmpty.certified.refines_graph _root_.Thunk.pure.certified.refines_graph

/-! ## The claims on constructed caller graphs -/

set_option certified.callerHeaps true in
/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Nat.mod

/-- The header call now also computes the Lean value on every pair of naturals. -/
example : (NatArith.code .mod).ComputesNat Nat.mod := Nat.mod.certified.total

/-- The counts are those of the constructed memory. The big numbers are read by the ghost of the
contracts. -/
example : GraphRefines (Source.Model.Prim ``Nat.mod) (NatArith.code .mod) MpzTied :=
  Nat.mod.certified.refines_graph

set_option certified.callerHeaps true in
/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean ByteArray.get

/-- The erased bound is the bound on the original array index. -/
example : ScalarRead.Gets .byte .boxed (ScalarArray.get .byte .boxed)
    ScalarRead.bytes ByteArray.size id id (@ByteArray.get) :=
  ByteArray.get.certified.total

/-- The bytes of an array of a constructed memory are at its block. -/
example : GraphRefines (Source.Model.ByteArrayOp.table.Step .get) (ScalarArray.get .byte .boxed)
    Untied :=
  ByteArray.get.certified.refines_graph

set_option certified.callerHeaps true in
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean FloatArray.uset

/-- An array of doubles of a constructed memory can be written. -/
example : GraphRefines
    (.of (ScalarArray.setCalls (.float, .word)) (ScalarArray.Set .float .word)
      (ScalarArray.Set.within (.float, .word)))
    (ScalarArray.set .float .word) Untied :=
  FloatArray.uset.certified.refines_graph

set_option certified.callerHeaps true in
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Array.markLinear

/-- The header word of an array of a constructed memory can be read and written. -/
example : GraphRefines
    (.of (Linear.markLinearCalls .array) (MarkLinear .array) (MarkLinear.within .array))
    (Linear.markLinear .array) Untied :=
  _root_.Array.markLinear.certified.refines_graph

set_option certified.callerHeaps true in
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean ByteArray.beq

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Nat.mod.certified.refines_graph ByteArray.get.certified.refines_graph
  FloatArray.uset.certified.refines_graph
  _root_.Array.markLinear.certified.refines_graph ByteArray.beq.certified.refines_graph

/-- Whether the claim `statement` of a row has a condition on the memory of its caller, and whether
the construction of a caller graph proves its tie (`graphProof?`). -/
def onGraphs (statement : Expr) : MetaM (Bool × Bool) := do
  let conditions := (statement.getForallBody.getAppArgs[1]?.bind (tieText? (← getEnv))).map (·.1)
  return (conditions.any (!·.isEmpty),
    (← CertiLean.Tactic.Certify.graphProof? `claim statement).isSome)

/-! No condition on the memory of the caller is left for a row of the table. -/

run_meta do
  let mut proved := 0
  for row in rowExtension.getState (← getEnv) do
    let some found ← inlineClaim? row.function | throwError "{row.function} has no claim"
    let (conditional, built) ← onGraphs found.statement
    if conditional then
      unless built do throwError "{row.function} has no claim on constructed caller graphs"
      proved := proved + 1
  unless 50 ≤ proved do throwError "only {proved} rows have a condition on the memory of the caller"

/-! A tie that no instance of `OnGraphs` proves has no such claim: here those of `otherParameters`
and one with a condition that has no name. -/

/-- info: [false, false, false, false, false] -/
#guard_msgs in
#eval show MetaM _ from do
  let statement := (← getConstInfo ``unnamed).type
  let ties := (← elementsOf (mkConst ``otherParameters)) ++ [mkConst ``Unnamed]
  ties.mapM fun tie => return (← CertiLean.Tactic.Certify.graphProof? ``unnamed
    (mkAppN statement.getAppFn (statement.getAppArgs.set! 1 tie))).isSome

/-! ## The functions that a report names -/

/-- The functions that the body of the C function of `f` calls and that have no body in the code:
the external functions whose contracts the claim has as premises, and those that no covered call
reaches. -/
def reachedBy (f : Name) : MetaM (Option (List String × List String)) :=
  return (← CertiLean.Tactic.Certify.headerRow? f).map fun row => (row.contracts, row.unreached)

/-- info: some (["lean_is_scalar", "lean_nat_big_land"], []) -/
#guard_msgs in
#eval reachedBy ``Nat.land

/-- info: some (["lean_inc"], []) -/
#guard_msgs in
#eval reachedBy ``Array.uget

/-- info: some (["lean_inc"], ["lean_thunk_get_core"]) -/
#guard_msgs in
#eval reachedBy ``Thunk.get

/-- info: some (["lean_is_scalar"], ["lean_copy_expand_array_nonlinear", "lean_dec_ref"]) -/
#guard_msgs in
#eval reachedBy ``Array.uset

/-- info: some ([], ["lean_big_usize_to_nat"]) -/
#guard_msgs in
#eval reachedBy ``UInt8.toNat

/-- The code of `UInt8.toNat` after a test that never holds, with a call of `hidden` by a cast of
its name. -/
def castCall : Code :=
  let type : Clight.CType := .function [] .void Clight.defaultCallingConvention
  let hidden : Clight.Expr := .variable (EmitC.LP64ClightContext.sourceIdentifier "hidden") type
  let code := ToNat.code .uint8
  { code with function := { code.function with
      body := .sequence (.ifThenElse (.constInt 0 EmitC.ScalarClight.signedIntType)
        (.call none (.cast hidden (.pointer type Clight.noAttr)) []) .skip) code.function.body } }

/-- info: "has a call that does not name its function" -/
#guard_msgs in
#eval match castCall.calls with
  | .error reason => reason
  | .ok _ => "accepted"

/-! ## Rejected claims -/

/-- A code whose contract is about its own function has no claim: the claim would restate the
contract. -/
example (step : Step) (tie : Tie) (function : Clight.Function) (contract : Contract.Entry) :
    ¬ Refines step tie { symbol := contract.spec.name, function, contracts := [contract] } :=
  fun claim => claim.foreign contract (.head _) rfl

/-- A source step that no call has has no claim. -/
example (tie : Tie) (code : Code) : ¬ Refines (fun _ _ _ _ => False) tie code := fun claim =>
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, impossible, _⟩ := claim.covered
  impossible

/-- A tie that no memory satisfies has no claim. -/
example (step : Step) (code : Code) : ¬ Refines step (fun _ _ _ _ _ => False) code := fun claim =>
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, impossible, _⟩ := claim.covered
  impossible
