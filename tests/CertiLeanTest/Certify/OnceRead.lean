/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/


import CertiLean.EndToEnd.Closing.Once
import CertiLean.Runtime.Header.Once
import CertiLean.Simulation.Concrete.Body.Once.Cold
import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# The once read on the callee route

Three functions of Lean 4.35's library read an extracted closed term through its once cell
(`lean_obj_once`, lean.h:3821-3826) and return it: `Std.LinearOrderPackage.ofLE._auto_1`
(Init.Data.Order.PackageFactories), the syntax of the default tactic of an auto-bound argument;
`Lean.«term∀__,_»` (Init.BinderPredicates), the parser descriptor of a `syntax` command of the
category `term`; and `Lean.Parser.Attr.cbvSimprocAttr` (Init.CbvSimproc), that of a `syntax`
command of the category `attr`. `certilean` takes only functions compiled in its own
module, so the certify inputs here are the same declarations made in this module, in the
namespace `OnceRead`: `preorderOfLE` and `linearOfLE` with the same default tactic (the body of
`linearOfLE._auto_1` reads the closed term `OnceRead.preorderOfLE._auto_1._closed_42` and returns
it), `onceBinder` (`syntax ... binderPred ... : term`) and `onceAttr` (`syntax ... : attr`).

`certilean` takes the once route (`Tactic.Certify.Once`, fragment `once`) for
`linearOfLE._auto_1`, `onceBinder` and `onceAttr`, whose recordings have 44, 21 and 16
declarations (the recording of `linearOfLE._auto_1` holds the chain of closed terms that build the
syntax it reads): it certifies the whole body with its
once read (`f.certified.body_ready`, one kernel evaluation of the validator at the table
`f.certified.cells` of the closed terms the body reads, with no call target and no ground static;
the validator's node `once i`, `BodyModule.checkOnceRead`, checks the read against the target `i`
of the module, built by `Closing.Input.onceTarget` from the slot, cell and initializer globals of
the closed term in the lowered program) and states and proves `f.certified.refines : ∀ value, (∀
entry ∈ f.certified.cells, GeneratedValueType (value entry.1) entry.2.1) → EndToEnd.OnceCallRefines
...` (`Closing.Input.CalleeEntryReady.onceCellsCallRefines`): compiler IR → C refinement under the premise that
the once cells read are warm (`OnceStatics.Warm` of the caller world: the once cell of each closed
term holds the state 1 and its slot a target value related to `value` at it, the pointer to the
object for a heap object). It takes `onceLong`, a `syntax` command with a binder identifier and
forty atoms, whose declaration and the local declarations it uses are more than
`Once.maxDeclarations`: its recording leaves the chain of closed terms out
(`EmitC.Resolve.collectUsedDeclsCut`) and holds `onceLong` alone, with the closed term it reads
declared by its once cell, its slot and the prototype of its initializer, whose definition the
warm claim does not read. The contract route at once reads takes `onceKeysThenMul`, whose
recording is cut as well and whose body multiplies after the read: its claim is
`EndToEnd.IntArithOnceCallRefines`, with the `Int.mul` a call of the Clight1 `lean_int_mul` over
the contracts of its slow path. It takes `TotalArgs.le_total._autoParam`, the default tactic of a
structure field with the text of `Std.Packages.LinearPreorderOfLEArgs.le_total._autoParam`
(Init.Data.Order.PackageFactories), whose recording has 76 declarations, more than 64 and at most
`Once.maxDeclarations`. The
once route takes `onceScalar`, as
`Int8.maxValueSealed` (Init.Data.Range.Polymorphic.SInt), whose body reads its closed term
through the scalar once read `lean_uint8_once` (lean.h:3830-3835) at the IR type `UInt8`, with the
same theorem `onceCellsCallRefines` at the slot type `uint8_t` (`onceScalar_refines` at the byte 127;
`Certify/OnceScalar.lean` has a closed term at each of the five scalar once reads). At `onceScalar`
it also states `f.certified.refines_cold`, the claim from a caller world whose once cell is cold or
warm (`OnceColdCallRefines`, under the premise `OnceInitRefines` of the initializer), and
`f.certified.refines_initial`, that claim from the initial memory of the program
(`OnceInitialRefines`), where the kernel checks that the lowered file defines the slot as a
1-byte global (`OnceStatics.cellsDefinedCheck`). At the object once read of `onceBinder` it
states `f.certified.refines_cold` alone, the claim `OnceCellsCallRefines` over the source model of
the once cells with the initializer of the closed term, under the premise `ObjectInitRefines` of
that initializer.
It takes `onceTactic`, a `syntax` command of the category `tactic` with the arguments of
`Lean.Parser.Tactic.simpArith` (Init.Meta), also under `maxRecDepth 256`: the kernel's check of
`evaluation_eq` alone stops with deep recursion under that limit, and `certilean` runs the
kernel checks of the once route and of the steps before it under its own limit
(`recordingRecDepth`). The once route does not take `onceThenMul`, whose body after the read of a
closed integer through `lean_obj_once` multiplies (`Int.mul`, a node its search has no case for);
the contract route at once reads takes it, with the claim `EndToEnd.IntArithOnceCallRefines`
(`Closing.Input.CalleeEntryReady.intArithOnceCallRefinesOver_linked`), which holds for every body of
the route with `Int` arithmetic after once reads, these two and `onceThenDiv` (a truncated
quotient, `Int.tdiv`) being examples. It takes `pairBig`, whose body reads a closed integer and
allocates a pair. The once route has no call target, so it does not take `callsPairBig`, whose
body calls `pairBig`: the warm module route takes the module of both, with the claim
`Closing.WarmModuleCallRefinesAt` under `Closing.TablesWarm` at the tables of the module's ground
statics and once cells (`f.certified.tables_statics`, `f.certified.tables_cells`). It takes `staticAndClosed`, whose body reads the ground static `sevens` and a closed integer:
`f.certified.body_ready` is certified at the ground statics `f.certified.statics` and the cells
`f.certified.cells`, and `f.certified.refines` states `EndToEnd.WarmCallRefines` over the stored values
of both tables (`StaticValues.storedWithCells`), compiler IR → C refinement under the premises that the caller world
places the statics (`StaticValues.Placed`) and that the once cells read are warm
(`OnceStatics.Warm`; `Closing.Input.CalleeEntryReady.staticOnceCellsCallRefines`). It takes
`paren`, with the text of `Std.Format.paren` (Init.Data.Format.Basic), whose body reads two ground
statics, the static objects of the texts, beside a closed term through `lean_obj_once`, by the
same theorem. It does not take
`staticThenMul`, whose body reads `sevens` and the closed integer and multiplies: this route rejects
it before the kernel evaluation at the hole after the reads, the `Int.mul`, and the counted route
(`Tactic.Certify.CountedRoute`), one of the last passes, certifies it. `OnceCallRefines` and
`StaticCallRefines` are `WarmCallRefines` at the stored values and the premise of their table, by
definition (`onceCallRefines_iff_warm`, `staticCallRefines_iff_warm`). `staticOnce_placed_warm`
is an instance of the premise of `staticOnceCellsCallRefines`: a memory where a static is placed
and a once cell is warm.

## The warm premise of the once read at a populated frame

`LocatedRecursiveWith.onceReadLet` (Simulation/Concrete/Body/Once/ReadLet.lean) steps a callee body
whose first statement reads one closed term through its once cell (`lean_obj_once`,
lean.h:3821-3826, or a scalar once read, lean.h:3830-3871) under `RootFrame.OnceFilled` of the
frame; `Closing.Input.CalleeEntryReady.onceCellsCallRefines` (EndToEnd/Closing/Once.lean) applies
it at the root frame of a call from a caller world whose once cells read are warm (`OnceStatics.Warm`:
the once cell of the closed term holds the state 1 and its slot a target value related to the
stored value, the pointer to the object for a heap object).

`onceHeap_filled` is an instance of the premise of `onceReadLet` at a populated `some` frame:
`onceHeapInput` has the once cell `l_c_once`, the value slot `l_c`, a block `l_c_object` that
stands for the persistent object of the closed term, and its initializer `_init_l_c`; in the
memory that the two stores of `lean_obj_once_cold` make from its initial memory (the pointer to
the object into the slot, then 1 into the state of the cell), the one-entry table of `c` with
the heap object at the address of `l_c_object` is warm (`onceHeap_warm`, by
`OnceStatics.warm_singleton_of_stores`), and `RootFrame.OnceFilled` holds at the root frame of
that memory with the slot and the cell reserved (`RootFrame.OnceFilled.of_warm`).

## The cold premise at program start

`onceBinder_cold` is an instance, for the certified row `OnceRead.onceBinder`, of the premise
`OnceStatics.ColdOrWarm` that `OnceColdRuntimeLayer.clight1Once_closedConstantRead`
(Simulation/Concrete/Body/Once/Cold.lean) takes: the lowered file of `OnceRead.onceBinder` declares
the slot and the cell of its closed term `_closed_19` as the C emitter does (the kernel's check
`OnceStatics.cellsDefinedCheck`, `onceBinder_cellsDefined`), so in the initial memory of its program
the table of `OnceRead.onceBinder.certified.refines` (`onceBinderStatics`, `onceBinder_refines`) is
cold at every address (`OnceStatics.coldOrWarm_initialMemory_of_cellsDefinedCheck`), with the
8-byte slot chunk `.int64`. The slot of the closed term `_closed_0` of `OnceRead.onceScalar` is a
`static uint8_t c;` of 1 byte: the same check at the chunk `.int8Unsigned` passes on its lowered
file (`onceScalar_cellsDefined`), so its table is cold at every byte (`onceScalar_cold`).
-/

namespace OnceRead

/-- A function with an auto-bound argument, as `Std.PreorderPackage.ofLE`. -/
def preorderOfLE (n : Nat) (_refl : n ≤ n := by exact Nat.le_refl _) : Nat := n

/-- A function with the same default tactic, as `Std.LinearOrderPackage.ofLE`: the body of
`linearOfLE._auto_1` reads the closed term extracted for `preorderOfLE._auto_1`. -/
def linearOfLE (n : Nat) (_refl : n ≤ n := by exact Nat.le_refl _) : Nat := n

open Lean in
/-- A `syntax` command of the category `term` with a binder predicate, as `Lean.«term∀__,_»`. -/
syntax (name := onceBinder) "once∀ " binderIdent binderPred ", " term : term

/-- A `syntax` command of the category `attr`, as `Lean.Parser.Attr.cbvSimprocAttr`. -/
syntax (name := onceAttr) "once_simproc"
  (Lean.Parser.Tactic.simpPre <|> Lean.Parser.Tactic.simpPost)? : attr

open Lean in
/-- A `syntax` command of the category `term` with a binder identifier and forty atoms: the parser
descriptor that its body reads is the last of a chain of closed terms, one for each atom and each
sequence of two parsers, so it and the local declarations it uses are more than
`Once.maxDeclarations`. -/
syntax (name := onceLong) "once_long" binderIdent "a0" "a1" "a2" "a3" "a4" "a5" "a6" "a7" "a8" "a9"
  "b0" "b1" "b2" "b3" "b4" "b5" "b6" "b7" "b8" "b9" "c0" "c1" "c2" "c3" "c4" "c5" "c6" "c7" "c8"
  "c9" "d0" "d1" "d2" "d3" "d4" "d5" "d6" "d7" "d8" "d9" : term

/-- A key: a call that the compiler does not inline. -/
@[noinline] def onceKey (key : String) : String := key ++ "!"

/-- A pair of fifty keys and a product: the list of the keys that the body reads is the last of a
chain of closed terms, one for each call of `onceKey` and each cell of the list, so it and the
local declarations it uses are more than `Once.maxDeclarations`; the body multiplies after the
read. -/
def onceKeysThenMul (n : Int) : List String × Int :=
  ([onceKey "k0", onceKey "k1", onceKey "k2", onceKey "k3", onceKey "k4", onceKey "k5",
    onceKey "k6", onceKey "k7", onceKey "k8", onceKey "k9", onceKey "k10", onceKey "k11",
    onceKey "k12", onceKey "k13", onceKey "k14", onceKey "k15", onceKey "k16", onceKey "k17",
    onceKey "k18", onceKey "k19", onceKey "k20", onceKey "k21", onceKey "k22", onceKey "k23",
    onceKey "k24", onceKey "k25", onceKey "k26", onceKey "k27", onceKey "k28", onceKey "k29",
    onceKey "k30", onceKey "k31", onceKey "k32", onceKey "k33", onceKey "k34", onceKey "k35",
    onceKey "k36", onceKey "k37", onceKey "k38", onceKey "k39", onceKey "k40", onceKey "k41",
    onceKey "k42", onceKey "k43", onceKey "k44", onceKey "k45", onceKey "k46", onceKey "k47",
    onceKey "k48", onceKey "k49"],
   n * 7)

/-- A constant of a scalar type, as `Int8.maxValueSealed`: its body reads the closed term
`onceScalar._closed_0` through the once cell `lean_uint8_once`. -/
def onceScalar : Int8 := Int8.maxValue

/-- A product with a closed integer: the body reads the closed term of the literal through
`lean_obj_once`, then multiplies. -/
def onceThenMul (n : Int) : Int := n * 100000000000000000000

/-- The text of `Std.Time.Millisecond.Offset.toHours` (Std.Time.Time.Unit.Basic): a truncated
quotient by a closed integer, which the body reads through `lean_obj_once`. -/
def onceThenDiv (offset : Int) : Int := offset.tdiv 3600000

/-- A pair with a closed integer: the body reads the closed term of the literal through
`lean_obj_once` (the closed term `onceThenMul._closed_1`, which the compiler shares), then allocates
the pair. -/
@[noinline] def pairBig (n : Int) : Int × Int := (n, 100000000000000000000)

/-- A call of `pairBig`: the body calls a function of the module whose body reads a closed term. -/
def callsPairBig (n : Int) : Int × Int := pairBig n

/-- A constant with a ground static, as `Array.replicate 3 7`. -/
def sevens : Array Nat := Array.replicate 3 7

/-- A triple of a ground static and a closed integer: the body reads `sevens` through its static
and the closed term of the literal through `lean_obj_once`. -/
def staticAndClosed (n : Int) : Array Nat × Int × Int := (sevens, n, 100000000000000000000)

/-- A pair of a ground static and a product with a closed integer: the body reads `sevens` and the
closed term of the literal, then multiplies. -/
def staticThenMul (n : Int) : Array Nat × Int := (sevens, n * 100000000000000000000)

/-- The text of `Std.Format.paren`: the body reads the ground statics of the texts beside the
closed term of the nesting width. -/
def paren (f : Std.Format) : Std.Format :=
  Std.Format.group
    (Std.Format.nest (String.length "(") (Std.Format.text "(" ++ f ++ Std.Format.text ")"))

open Lean.Parser.Tactic in
/-- A `syntax` command of the category `tactic` with the arguments of
`Lean.Parser.Tactic.simpArith`. -/
syntax (name := onceTactic) "once_tactic " optConfig (discharger)? (&" only")?
  (" [" (simpStar <|> simpErase <|> simpLemma),* "]")? (location)? : tactic

/-- A structure with a field whose default tactic has the text of the field `le_total` of
`Std.Packages.LinearPreorderOfLEArgs`: the body of `TotalArgs.le_total._autoParam` reads the syntax
of the tactic, the last of a chain of closed terms. -/
structure TotalArgs where
  le_total :
      ∀ a b : Nat, a ≤ b ∨ b ≤ a := by
    first
    | exact _root_.Std.Total.total
    | fail "Failed to automatically prove that the `LE` instance is total. \
            Please ensure that a `Total` instance can be synthesized or \
            manually provide the field `le_total`."

end OnceRead

-- The kernel's heartbeats of `evaluation_eq` and of the claim count against the command: 153
-- million of the 200 million of the default budget for `onceBinder` under `lean`, over it under
-- `lake build`.
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean OnceRead.onceBinder

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certilean OnceRead.onceAttr

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 1000000 in
certilean OnceRead.linearOfLE._auto_1

-- Under a recursion limit below the one the kernel's checks of the recording need.
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxRecDepth 256 in
set_option maxHeartbeats 1000000 in
certilean OnceRead.onceTactic

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 2000000 in
certilean OnceRead.TotalArgs.le_total._autoParam

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceRead.onceLong

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceRead.onceKeysThenMul

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceRead.onceScalar

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceRead.onceThenMul

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceRead.onceThenDiv

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceRead.pairBig

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceRead.callsPairBig

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceRead.staticAndClosed

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of OnceRead.staticThenMul (witness read (read (hole)), without node checks): let _x.11 := Int.mul n.8 _uniq.10; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes OnceRead.staticThenMul

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceRead.staticThenMul

example := (OnceRead.staticThenMul.certified.refines : ∀ value, _ →
  CertiLean.EndToEnd.HeaderRouteTablesModuleCallRefines _ _ _ _ _ value _ _ _ _)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean OnceRead.paren

#check @OnceRead.linearOfLE._auto_1.certified.refines
#check @OnceRead.onceBinder.certified.refines

#check @OnceRead.onceAttr.certified.refines

#check @OnceRead.onceTactic.certified.refines

#check @OnceRead.onceLong.certified.refines

-- `onceLong` and `onceKeysThenMul` with the local declarations they use are more than
-- `Once.maxDeclarations`, and without the chains of the closed terms they read
-- (`EmitC.Resolve.collectUsedDeclsCut`) within it.
open Lean in
run_meta do
  for f in [`OnceRead.onceLong, `OnceRead.onceKeysThenMul] do
    let (used, _) ← Compiler.LCNF.collectUsedDecls #[f]
    let (cut, _) ← CertiLean.EmitC.Resolve.collectUsedDeclsCut #[f]
    unless used.size > CertiLean.Tactic.Certify.Once.maxDeclarations &&
        cut.size ≤ CertiLean.Tactic.Certify.Once.maxDeclarations do
      throwError "{f}: {used.size} declarations, {cut.size} without the chains"

#check @OnceRead.TotalArgs.le_total._autoParam.certified.refines

#check @OnceRead.onceScalar.certified.refines

#check @OnceRead.pairBig.certified.refines

example := (OnceRead.callsPairBig.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.Closing.WarmModuleCallRefinesAt
    (CertiLean.EndToEnd.Closing.TablesWarm _ _ OnceRead.callsPairBig.certified.tables_statics
      OnceRead.callsPairBig.certified.tables_cells value) _ _ _ _ _ _ _ _)

#check @OnceRead.staticAndClosed.certified.refines

#check @OnceRead.paren.certified.refines

-- The cold claim (`Once.refinesColdClaim`): `certilean` states `refines_cold` at the scalar
-- once read of `onceScalar` (`lean_uint8_once`), and at the object once read of `onceBinder`
-- (`lean_obj_once`, `Once.refinesObjectColdClaim`) with the head `OnceCellsCallRefines`.
#check @OnceRead.onceScalar.certified.refines_cold

-- The claim from the initial memory (`Once.addInitialClaim`): at the 1-byte slot of `onceScalar`,
-- certify states `refines_initial` with the head `OnceInitialRefines`.
open Lean in
run_meta do
  let some info := (← getEnv).find? `OnceRead.onceScalar.certified.refines_initial
    | throwError "certify stated no initial claim at the scalar once read of OnceRead.onceScalar"
  unless info.type.getForallBody.getAppFn.constName? ==
      some ``CertiLean.EndToEnd.OnceInitialRefines do
    throwError "the initial claim of OnceRead.onceScalar is not an OnceInitialRefines claim"

-- The claim from the initial memory on the contract route at once reads (`ContractCells.add` at
-- the module of the declaration alone): at the closed integer `3600000` of `onceThenDiv`, certify
-- states `refines_initial_closed` with the head `ContractOnceClosedCellRuns`, over the `Int`
-- arithmetic runtime of its claim `IntArithOnceCallRefines`.
open Lean in
run_meta do
  let some info := (← getEnv).find? `OnceRead.onceThenDiv.certified.refines_initial_closed
    | throwError "certify stated no initial claim at the closed integer of OnceRead.onceThenDiv"
  unless info.type.getAppFn.constName? ==
        some ``CertiLean.EndToEnd.ContractOnceClosedCellRuns &&
      info.type.getAppArgs[0]!.getAppFn.constName? ==
        some ``CertiLean.Tactic.Header.IntArithRun.extend do
    throwError "the initial claim of OnceRead.onceThenDiv is not a ContractOnceClosedCellRuns claim"

open Lean in
run_meta do
  let some info := (← getEnv).find? `OnceRead.onceBinder.certified.refines_cold
    | throwError "certify stated no cold claim at the object once read of OnceRead.onceBinder"
  unless info.type.getForallBody.getAppFn.constName? ==
      some ``CertiLean.EndToEnd.OnceCellsCallRefines do
    throwError "the cold claim of OnceRead.onceBinder is not an OnceCellsCallRefines claim"
  if (← getEnv).contains `OnceRead.onceBinder.certified.refines_initial then
    throwError "certify stated an initial claim at the object once read of OnceRead.onceBinder"

open Lean
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd

namespace CertiLeanTest.Certify.OnceRead

/-- The identifier of the once cell `l_c_once`. -/
abbrev cellIdent : Clight.Ident := LP64ClightContext.sourceIdentifier "l_c_once"

/-- The identifier of the value slot `l_c`. -/
abbrev slotIdent : Clight.Ident := LP64ClightContext.sourceIdentifier "l_c"

/-- The identifier of the block that stands for the persistent object of the closed term. -/
abbrev objectIdent : Clight.Ident := LP64ClightContext.sourceIdentifier "l_c_object"

/-- The identifier of the initializer `_init_l_c`. -/
abbrev initIdent : Clight.Ident := LP64ClightContext.sourceIdentifier "_init_l_c"

/-- The program of the once cell, the value slot, the object block and the initializer of one
extracted closed term. -/
def onceHeapInput : Clight.ProgramInput where
  compositeTypes := [OnceCellClight.composite LP64ClightContext.onceCellIdentifiers]
  definitions := [
    (cellIdent, .variable
      { info := OnceCellClight.type LP64ClightContext.onceCellIdentifiers
        initializers := OnceCellClight.initializerData
        readonly := false
        volatile := false }),
    (slotIdent, .variable
      { info := RuntimeHeaderClight.objectPointerType LP64ClightContext.context
        initializers := [.space 8]
        readonly := false
        volatile := false }),
    (objectIdent, .variable
      { info := RuntimeHeaderClight.objectPointerType LP64ClightContext.context
        initializers := [.space 8]
        readonly := false
        volatile := false }),
    (initIdent, .function (.internal
      { returnType := RuntimeHeaderClight.objectPointerType LP64ClightContext.context
        callingConvention := Clight.defaultCallingConvention
        parameters := []
        variables := []
        temporaries := []
        body := .skip }))]
  publicNames := []
  main := initIdent

/-- The once cell is the first block. -/
theorem cell_symbol : (Global.ofProgram onceHeapInput).findSymbol cellIdent = some .one := by
  decide +kernel

/-- The value slot is the second block. -/
theorem slot_symbol :
    (Global.ofProgram onceHeapInput).findSymbol slotIdent = some (.bit0 .one) := by
  decide +kernel

/-- The initializer is the fourth block. -/
theorem init_symbol :
    (Global.ofProgram onceHeapInput).findSymbol initIdent = some (.bit0 (.bit0 .one)) := by
  decide +kernel

/-- The memory after the two stores of `lean_obj_once_cold` for the object in the block of
`l_c_object` (the third block): the pointer to it into the slot, then 1 into the state of the
cell. -/
def heapWarmedMemory : Option Memory.State :=
  (Global.initialMemory onceHeapInput).bind fun memory =>
    (memory.store .int64 (.bit0 .one) 0 (.pointer (.bit1 .one) Offset.zero)).bind fun stored =>
      stored.store .int32 .one 0 (.int 1)

/-- The two stores succeed in the initial memory of `onceHeapInput`. -/
theorem heapStores_isSome :
    ((Global.initialMemory onceHeapInput).bind fun memory =>
      (memory.store .int64 (.bit0 .one) 0 (.pointer (.bit1 .one) Offset.zero)).bind
        fun stored => stored.store .int32 .one 0 (.int 1)).isSome = true := by
  decide +kernel

/-- The warmed memory has the four blocks of the globals of `onceHeapInput`. -/
theorem heapWarmed_nextBlock :
    heapWarmedMemory.map (·.nextBlock.toNat) = some 5 := by
  decide +kernel

/-- The heap object of the closed term: the source address `2`, which `BlockAllocation.identity`
maps to the third block. -/
abbrev objectAddress : SourceAddress := 2

/-- The reserved blocks of the frame: the slot and the cell. -/
abbrev onceReserved : Block → Prop := fun block => block = .bit0 .one ∨ block = .one

/--
An instance of `OnceStatics.Warm` at a heap object: in the memory obtained from the initial memory
of `onceHeapInput` by the two stores of `lean_obj_once_cold` for the object in the block of
`l_c_object`, the one-entry table of `c` with the stored value `.heap objectAddress` is warm, with
the slot and the cell as the reserved set, in the world `BlockAllocation.identity` of that memory,
which maps `objectAddress` to that block.
-/
theorem onceHeap_warm :
    ∃ initial stored warmed,
      Global.initialMemory onceHeapInput = some initial ∧
      initial.store .int64 (.bit0 .one) 0 (.pointer (.bit1 .one) Offset.zero) = some stored ∧
      stored.store .int32 .one 0 (.int 1) = some warmed ∧
      heapWarmedMemory = some warmed ∧
      (OnceStatics.mk [(`c, slotIdent, cellIdent)] fun _ => .heap objectAddress).Warm
        onceHeapInput onceReserved (BlockAllocation.identity warmed) warmed := by
  have both := heapStores_isSome
  cases initialized : Global.initialMemory onceHeapInput with
  | none =>
      rw [initialized, Option.bind_none] at both
      cases both
  | some initial =>
      rw [initialized, Option.bind_some] at both
      cases storeSlot :
          initial.store .int64 (.bit0 .one) 0 (.pointer (.bit1 .one) Offset.zero) with
      | none =>
          rw [storeSlot, Option.bind_none] at both
          cases both
      | some stored =>
          rw [storeSlot, Option.bind_some] at both
          obtain ⟨warmed, storeCell⟩ := Option.isSome_iff_exists.mp both
          have memoryEq : heapWarmedMemory = some warmed := by
            unfold heapWarmedMemory
            rw [initialized, Option.bind_some, storeSlot, Option.bind_some, storeCell]
          have next : warmed.nextBlock.toNat = 5 := by
            simpa [memoryEq] using heapWarmed_nextBlock
          have valid : warmed.validBlock (.bit1 .one) := by
            unfold Memory.State.validBlock
            rw [next]
            decide
          obtain ⟨allocated, image⟩ := BlockAllocation.identity_toBlock valid
          exact ⟨initial, stored, warmed, rfl, storeSlot, storeCell, memoryEq,
            OnceStatics.warm_singleton_of_stores slot_symbol cell_symbol (.inl rfl) (.inr rfl)
              (by decide)
              (EmbeddedValueRelation.heap_iff.mpr ⟨allocated,
                congrArg (fun block => Concrete.Value.pointer block Offset.zero) image.symm⟩)
              trivial storeSlot storeCell⟩

/--
THE instance of the premise `filled` of `LocatedRecursiveWith.onceReadLet` at a populated root
frame: at the root frame of the warmed memory of `onceHeapInput`, with the slot and the cell
reserved, for every return type, the once cell of `c` is filled with the object at
`objectAddress` in the world `BlockAllocation.identity` of that memory, the initializer
`_init_l_c` naming a block (`RootFrame.OnceFilled.of_warm` on `onceHeap_warm`).
-/
theorem onceHeap_filled (returnType : Lean.Expr) :
    ∃ warmed, heapWarmedMemory = some warmed ∧
      RootFrame.OnceFilled (some ⟨onceReserved, warmed, returnType⟩) onceHeapInput
        (BlockAllocation.identity warmed) (.heap objectAddress) slotIdent cellIdent initIdent := by
  obtain ⟨_, _, warmed, _, _, _, memoryEq, warm⟩ := onceHeap_warm
  have next : warmed.nextBlock.toNat = 5 := by
    simpa [memoryEq] using heapWarmed_nextBlock
  refine ⟨warmed, memoryEq,
    RootFrame.OnceFilled.of_warm warm (List.mem_singleton_self _) ?_ init_symbol⟩
  intro block reserved
  unfold Memory.State.validBlock
  rcases reserved with rfl | rfl <;> (rw [next]; decide)

/-- The identifier of the global `l_s` of a ground static. -/
abbrev staticIdent : Clight.Ident := LP64ClightContext.sourceIdentifier "l_s"

/-- The program `onceHeapInput` with the global `l_s` of a ground static after its globals. -/
def staticOnceInput : Clight.ProgramInput :=
  { onceHeapInput with
    definitions := onceHeapInput.definitions ++ [
      (staticIdent, .variable
        { info := RuntimeHeaderClight.objectPointerType LP64ClightContext.context
          initializers := [.space 8]
          readonly := false
          volatile := false })] }

/-- In `staticOnceInput`, the once cell is the first block, the value slot the second and the
global of the static the fifth. -/
theorem staticOnce_symbols :
    (Global.ofProgram staticOnceInput).findSymbol cellIdent = some .one ∧
      (Global.ofProgram staticOnceInput).findSymbol slotIdent = some (.bit0 .one) ∧
      (Global.ofProgram staticOnceInput).findSymbol staticIdent = some (.bit1 (.bit0 .one)) := by
  decide +kernel

/-- The memory after the store of the pointer to the object block (the third block) into `l_s`,
then the two stores of `lean_obj_once_cold` for the same object: the pointer into the slot, then 1
into the state of the cell. -/
def staticOnceMemory : Option Memory.State :=
  (Global.initialMemory staticOnceInput).bind fun memory =>
    (memory.store .int64 (.bit1 (.bit0 .one)) 0 (.pointer (.bit1 .one) Offset.zero)).bind
      fun placed =>
        (placed.store .int64 (.bit0 .one) 0 (.pointer (.bit1 .one) Offset.zero)).bind
          fun stored => stored.store .int32 .one 0 (.int 1)

/-- The three stores succeed, the memory has the five blocks of the globals of `staticOnceInput`,
and `l_s` holds the pointer to the object block. -/
theorem staticOnceMemory_facts :
    staticOnceMemory.map (·.nextBlock.toNat) = some 6 ∧
      (staticOnceMemory.bind fun memory => memory.load .int64 (.bit1 (.bit0 .one)) 0) =
        some (.pointer (.bit1 .one) Offset.zero) := by
  decide +kernel

/-- The reserved blocks: the slot, the cell and the global of the static. -/
abbrev staticOnceReserved : Block → Prop := fun block =>
  block = .bit0 .one ∨ block = .one ∨ block = .bit1 (.bit0 .one)

/--
An instance of the premise of `Closing.Input.CalleeEntryReady.staticOnceCellsCallRefines`, both
tables at the same values: in the memory `staticOnceMemory`, the one-entry table of the static `s`
at `l_s` is placed (`StaticValues.Placed`) and the one-entry table of the once cell of `c` is warm
(`OnceStatics.Warm`), both with the stored value `.heap objectAddress`, with the slot, the cell
and `l_s` as the reserved set, in the world `BlockAllocation.identity` of that memory.
-/
theorem staticOnce_placed_warm :
    ∃ memory, staticOnceMemory = some memory ∧
      (StaticValues.mk [(`s, staticIdent)] fun _ => .heap objectAddress).Placed staticOnceInput
          staticOnceReserved (BlockAllocation.identity memory) memory ∧
        (OnceStatics.mk [(`c, slotIdent, cellIdent)] fun _ => .heap objectAddress).Warm
          staticOnceInput staticOnceReserved (BlockAllocation.identity memory) memory := by
  obtain ⟨cellSymbol, slotSymbol, staticSymbol⟩ := staticOnce_symbols
  obtain ⟨nextFact, loadFact⟩ := staticOnceMemory_facts
  cases initialized : Global.initialMemory staticOnceInput with
  | none =>
      unfold staticOnceMemory at nextFact
      rw [initialized, Option.bind_none] at nextFact
      cases nextFact
  | some initial =>
      cases storeStatic :
          initial.store .int64 (.bit1 (.bit0 .one)) 0 (.pointer (.bit1 .one) Offset.zero) with
      | none =>
          unfold staticOnceMemory at nextFact
          rw [initialized, Option.bind_some, storeStatic, Option.bind_none] at nextFact
          cases nextFact
      | some placed =>
          cases storeSlot :
              placed.store .int64 (.bit0 .one) 0 (.pointer (.bit1 .one) Offset.zero) with
          | none =>
              unfold staticOnceMemory at nextFact
              rw [initialized, Option.bind_some, storeStatic, Option.bind_some, storeSlot,
                Option.bind_none] at nextFact
              cases nextFact
          | some stored =>
              cases storeCell : stored.store .int32 .one 0 (.int 1) with
              | none =>
                  unfold staticOnceMemory at nextFact
                  rw [initialized, Option.bind_some, storeStatic, Option.bind_some, storeSlot,
                    Option.bind_some, storeCell] at nextFact
                  cases nextFact
              | some memory =>
                  have memoryEq : staticOnceMemory = some memory := by
                    unfold staticOnceMemory
                    rw [initialized, Option.bind_some, storeStatic, Option.bind_some, storeSlot,
                      Option.bind_some, storeCell]
                  have next : memory.nextBlock.toNat = 6 := by
                    simpa [memoryEq] using nextFact
                  have load : memory.load .int64 (.bit1 (.bit0 .one)) 0 =
                      some (.pointer (.bit1 .one) Offset.zero) := by
                    simpa [memoryEq] using loadFact
                  have valid : memory.validBlock (.bit1 .one) := by
                    unfold Memory.State.validBlock
                    rw [next]
                    decide
                  obtain ⟨allocated, image⟩ := BlockAllocation.identity_toBlock valid
                  have relation : EmbeddedValueRelation (BlockAllocation.identity memory).embedding
                      (.heap objectAddress) (.pointer (.bit1 .one) Offset.zero) :=
                    EmbeddedValueRelation.heap_iff.mpr ⟨allocated,
                      congrArg (fun block => Concrete.Value.pointer block Offset.zero) image.symm⟩
                  refine ⟨memory, memoryEq, ?_, OnceStatics.warm_singleton_of_stores slotSymbol
                    cellSymbol (.inl rfl) (.inr (.inl rfl)) (by decide) relation trivial storeSlot
                    storeCell⟩
                  intro entry member
                  simp only [List.mem_singleton] at member
                  subst member
                  exact ⟨.bit1 (.bit0 .one), _, staticSymbol, .inr (.inr rfl), trivial, load,
                    relation⟩

/-- The C name `c` of the closed term `closed` that the emitter context of `input` resolves (the
empty string when it does not resolve it). -/
noncomputable def closedCName (input : Closing.Input) (closed : Name) : String :=
  match Direct.requireFunction input.directContext closed with
  | .ok info => info.cName
  | .error _ => ""

/-- The one-entry table of the once read of the closed term `closed` of `input` whose slot holds
`value`: `closed` with the identifiers of `c` and `c_once` for its C name `c` (`closedCName`), the
table of the claim `f.certified.refines` of the once route at `value`. -/
noncomputable abbrev onceStatics (input : Closing.Input) (closed : Name) (value : SourceValue) :
    OnceStatics :=
  OnceStatics.mk [(closed, LP64ClightContext.sourceIdentifier (closedCName input closed),
    LP64ClightContext.sourceIdentifier (closedCName input closed ++ "_once"))] fun _ => value

/-- The table of the once read of `OnceRead.onceBinder` at `address`: its closed term `_closed_19`
holding the heap object at `address`. -/
noncomputable abbrev onceBinderStatics (address : SourceAddress) : OnceStatics :=
  onceStatics OnceRead.onceBinder.certified.input `OnceRead.onceBinder._closed_19 (.heap address)

/-- `onceBinderStatics address` is the table of `OnceRead.onceBinder.certified.refines` at the heap
object at `address`, of the object type of the read (`GeneratedValueType.heap`): the refinement
holds at it, by definitional unfolding. -/
theorem onceBinder_refines (address : SourceAddress) :
    OnceCallRefines OnceRead.onceBinder.certified.program (onceBinderStatics address)
      OnceRead.onceBinder.certified.function OnceRead.onceBinder.certified.declaration
      OnceRead.onceBinder.certified.code :=
  OnceRead.onceBinder.certified.refines (fun _ => .heap address) fun _ member => by
    obtain rfl := List.mem_singleton.mp member
    exact .heap address _ rfl

/-- The lowered file of `OnceRead.onceBinder` declares the slot and the cell of its closed term
`_closed_19` as the C emitter does (`OnceStatics.cellsDefinedCheck`), with an 8-byte slot. -/
theorem onceBinder_cellsDefined :
    OnceStatics.cellsDefinedCheck OnceRead.onceBinder.certified.input.evaluation.lowered.definitions
      (onceBinderStatics 0).cells (fun _ => .int64) = true := by
  decide +kernel

/--
An instance of the cold premise of `OnceColdRuntimeLayer.clight1Once_closedConstantRead` at
program start for a certified row: in the initial memory of the program of `OnceRead.onceBinder`,
the table of `OnceRead.onceBinder.certified.refines` is cold (`OnceStatics.ColdOrWarm` with the source
cell empty) at every address and in every world, with the blocks of the global symbols as the
reserved set (`OnceStatics.coldOrWarm_initialMemory_of_cellsDefinedCheck` on
`onceBinder_cellsDefined`).
-/
theorem onceBinder_cold {memory : Memory.State}
    (memoryEquation :
      Global.initialMemory OnceRead.onceBinder.certified.input.program.input = some memory)
    (address : SourceAddress) (allocation : BlockAllocation) :
    (onceBinderStatics address).ColdOrWarm OnceRead.onceBinder.certified.input.program.input
      (fun _ => none)
      (fun block => ∃ identifier,
        (Global.ofProgram OnceRead.onceBinder.certified.input.program.input).findSymbol identifier =
          some block)
      allocation memory :=
  OnceStatics.coldOrWarm_initialMemory_of_cellsDefinedCheck memoryEquation
    OnceRead.onceBinder.certified.input.programCertificate.definitionNamesNodup
    (fun identifier _ found => ⟨identifier, found⟩)
    (fun _ _ => OnceStatics.chunkSize_slotChunk_le _)
    (fun _ _ found final => OnceRead.onceBinder.certified.input.lowered_mem found (.inl final))
    onceBinder_cellsDefined

/-- `OnceRead.onceScalar.certified.refines` at the byte 127 of `Int8.maxValue` in the slot of its
closed term `_closed_0`, of the IR type `UInt8` of the read (`GeneratedValueType.scalar`): the
claim of a once read through `lean_uint8_once`. -/
theorem onceScalar_refines :
    OnceCallRefines OnceRead.onceScalar.certified.program
      (onceStatics OnceRead.onceScalar.certified.input `OnceRead.onceScalar._closed_0
        (.scalar (.uint8 127)))
      OnceRead.onceScalar.certified.function OnceRead.onceScalar.certified.declaration
      OnceRead.onceScalar.certified.code :=
  OnceRead.onceScalar.certified.refines (fun _ => .scalar (.uint8 127)) fun _ member => by
    obtain rfl := List.mem_singleton.mp member
    exact .scalar (.uint8 127)

/-- The table of the once read of `OnceRead.onceScalar` at the byte `byte`: its closed term
`_closed_0` holding `byte`. -/
noncomputable abbrev onceScalarStatics (byte : UInt8) : OnceStatics :=
  onceStatics OnceRead.onceScalar.certified.input `OnceRead.onceScalar._closed_0
    (.scalar (.uint8 byte))

/-- The lowered file of `OnceRead.onceScalar` declares the slot and the cell of its closed term
`_closed_0` as the C emitter does (`OnceStatics.cellsDefinedCheck`), with a 1-byte slot
(`static uint8_t c;`). -/
theorem onceScalar_cellsDefined :
    OnceStatics.cellsDefinedCheck OnceRead.onceScalar.certified.input.evaluation.lowered.definitions
      (onceScalarStatics 0).cells (fun _ => .int8Unsigned) = true := by
  decide +kernel

/-- The once cell of `OnceRead.onceScalar` is cold at program start: in the initial memory of its
program the table `onceScalarStatics byte` is cold (`OnceStatics.ColdOrWarm` with the source cell
empty) at every byte and in every world, with the blocks of the global symbols as the reserved set
(`OnceStatics.coldOrWarm_initialMemory_of_cellsDefinedCheck` on `onceScalar_cellsDefined`, where
the 1-byte chunk is the slot chunk of every byte). -/
theorem onceScalar_cold {memory : Memory.State}
    (memoryEquation :
      Global.initialMemory OnceRead.onceScalar.certified.input.program.input = some memory)
    (byte : UInt8) (allocation : BlockAllocation) :
    (onceScalarStatics byte).ColdOrWarm OnceRead.onceScalar.certified.input.program.input
      (fun _ => none)
      (fun block => ∃ identifier,
        (Global.ofProgram OnceRead.onceScalar.certified.input.program.input).findSymbol identifier =
          some block)
      allocation memory :=
  OnceStatics.coldOrWarm_initialMemory_of_cellsDefinedCheck memoryEquation
    OnceRead.onceScalar.certified.input.programCertificate.definitionNamesNodup
    (fun identifier _ found => ⟨identifier, found⟩) (fun _ _ => Nat.le_refl _)
    (fun _ _ found final => OnceRead.onceScalar.certified.input.lowered_mem found (.inl final))
    onceScalar_cellsDefined

/-- `OnceCallRefines` is `WarmCallRefines` at the stored values of the once cells and the premise
`OnceStatics.Warm`. -/
theorem onceCallRefines_iff_warm (program : CheckedProgram) (statics : OnceStatics)
    (function : Clight.Function) (declaration : Lean.Compiler.LCNF.Decl .impure)
    (code : Lean.Compiler.LCNF.Code .impure) :
    OnceCallRefines program statics function declaration code ↔
      WarmCallRefines program statics.stored (statics.Warm program.input) function declaration
        code :=
  Iff.rfl

/-- `StaticCallRefines` is `WarmCallRefines` at the stored values of the statics and the premise
`StaticValues.Placed`. -/
theorem staticCallRefines_iff_warm (program : CheckedProgram) (statics : StaticValues)
    (function : Clight.Function) (declaration : Lean.Compiler.LCNF.Decl .impure)
    (code : Lean.Compiler.LCNF.Code .impure) :
    StaticCallRefines program statics function declaration code ↔
      WarmCallRefines program statics.stored (statics.Placed program.input) function declaration
        code :=
  Iff.rfl

#assert_axioms onceBinder_refines onceBinder_cold onceScalar_refines onceScalar_cold
  onceCallRefines_iff_warm staticCallRefines_iff_warm staticOnce_placed_warm

end CertiLeanTest.Certify.OnceRead
