/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for `f.certified.total` on an input image

`certilean` states `f.certified.total`, Lean source → C correctness, for a function with one
`Option UInt32` parameter, other `Bool`, unsigned integer or `Nat` parameters and a scalar result,
on the input image of its arguments (`Source.Claim.imageInputs`): the option as `lean_box(0)` for
`none` or a pointer to a constructor block with the field `lean_box(n)` for `some n`, built in the
caller's memory (`Concrete.Runtime.objectImage`), whose Lean value is read back from the source
state of the image (`Tactic.Certify.Total.Values`).

* `constantWord` (the shape of `Corpus.Random.sample15`) and `constantFalse` (`sample22`) ignore
  the option; `belowOr` (`sample34`) matches on it and takes a `Nat` below `2 ^ 63`. The callee
  route states their totals in every runtime interface
  (`Closing.Input.CalleeEntryReady.totalCorrect_of_images`).
* `notOr` (`sample08`) takes the module route: its total is over
  `GeneratedRuntime base program EndToEnd.dispatcherIds` for every `base`, from the refinement of
  the module there (`Tactic.Certify.moduleRefinesAtGenerated?`,
  `Source.Claim.totalCorrect_of_closedBody_images`); its instance at the empty interface is the
  one over `EndToEnd.dispatcher` of its program.
* `subMask` (`Corpus.RandomSeed11.sample101`) and `eqOne` (`sample73`) take the module route
  through `_redArg`, whose body calls the function `lean_uint16_sub` or `lean_uint16_dec_eq` of
  the header table of `lean.h`: the names closed under calls are the C functions of the module
  and these header-table functions (`Tactic.Certify.ModuleRefinement.closedNames?`).
-/

set_option linter.unusedVariables false

namespace CertiLeanTest.Certify.TotalImage

open CertiLean CertiLean.Source.Claim CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime

/-- A constant word, whatever the option. -/
def constantWord (o : Option UInt32) : UInt32 := 1

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean constantWord

/-- Lean source → C correctness for `constantWord` in every runtime interface: every execution of a call of
its Clight function on the input image of `o` ends, and it returns the word `1`. -/
example (runtime : Interface) :
    TotalCorrect (clightSystem constantWord.certified.program runtime constantWord.certified.function)
      ((imageInputs constantWord.certified.program runtime (fun o => (objectImage o).1)
        fun o => [.image (objectImage o).2]).atCalls fun _ _ h => h)
      (clightOutputs constantWord.certified.program runtime
        (fun b : UInt32 => scalarValue (.uint32 b)) uint32Value_injective)
      constantWord :=
  constantWord.certified.total runtime

/--
info: 'CertiLeanTest.Certify.TotalImage.constantWord.certified.total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms constantWord.certified.total

/-- `false`, whatever the option. -/
def constantFalse (o : Option UInt32) : Bool := false

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean constantFalse

#check @constantFalse.certified.total

/-- The byte `200` on both branches of a test on `o`, with an unused `Nat`. -/
def belowOr (x : UInt64) (o : Option UInt32) (_n : Nat) : UInt8 :=
  if x < (match o with | some _ => x | none => 7) then 200 else 200

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean belowOr

#check @belowOr.certified.total

/-- `false`, or `b` when `b` is false. -/
def notOr (b : Bool) (w : UInt32) (o : Option UInt32) : Bool :=
  if !b then b else false

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean notOr

/-- Lean source → C correctness for `notOr` in every generated runtime of its program: every execution of a
call of its Clight function on the input image of its arguments ends, and it returns
`notOr b w o`. -/
example (base : Interface) :
    TotalCorrect
      (clightSystem notOr.certified.program
        (GeneratedRuntime base notOr.certified.program dispatcherIds)
        notOr.certified.function)
      ((imageInputs notOr.certified.program
        (GeneratedRuntime base notOr.certified.program dispatcherIds)
        (fun a : Bool × UInt32 × Option UInt32 => (objectImage a.2.2).1)
        fun a => [.scalar (.uint8 a.1.toUInt8), .scalar (.uint32 a.2.1),
          .image (objectImage a.2.2).2]).atCalls fun _ _ h => h)
      (clightOutputs notOr.certified.program
        (GeneratedRuntime base notOr.certified.program dispatcherIds)
        (fun b : Bool => scalarValue (.uint8 b.toUInt8)) boolValue_injective)
      (fun a : Bool × UInt32 × Option UInt32 => notOr a.1 a.2.1 a.2.2) :=
  notOr.certified.total base

/-- The same over the dispatcher of its program, the generated runtime over the empty interface. -/
example :
    TotalCorrect
      (clightSystem notOr.certified.program (dispatcher notOr.certified.program)
        notOr.certified.function)
      ((imageInputs notOr.certified.program (dispatcher notOr.certified.program)
        (fun a : Bool × UInt32 × Option UInt32 => (objectImage a.2.2).1)
        fun a => [.scalar (.uint8 a.1.toUInt8), .scalar (.uint32 a.2.1),
          .image (objectImage a.2.2).2]).atCalls fun _ _ h => h)
      (clightOutputs notOr.certified.program (dispatcher notOr.certified.program)
        (fun b : Bool => scalarValue (.uint8 b.toUInt8)) boolValue_injective)
      (fun a : Bool × UInt32 × Option UInt32 => notOr a.1 a.2.1 a.2.2) :=
  notOr.certified.total Interface.empty

/--
info: 'CertiLeanTest.Certify.TotalImage.notOr.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms notOr.certified.total

/-- `x - 65534`, whatever the option: `_redArg` subtracts with `lean_uint16_sub`. -/
def subMask (o : Option UInt32) (x : UInt16) : UInt16 :=
  x - (65535 ^^^ 1)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean subMask

/-- Lean source → C correctness for `subMask` over the dispatcher of its program, the instance at the empty
interface of its total in every generated runtime: every execution of a call of its Clight function
on the input image of its arguments ends, and it returns `subMask o x`. -/
example :
    TotalCorrect
      (clightSystem subMask.certified.program (dispatcher subMask.certified.program)
        subMask.certified.function)
      ((imageInputs subMask.certified.program (dispatcher subMask.certified.program)
        (fun a : Option UInt32 × UInt16 => (objectImage a.1).1)
        fun a => [.image (objectImage a.1).2, .scalar (.uint16 a.2)]).atCalls fun _ _ h => h)
      (clightOutputs subMask.certified.program (dispatcher subMask.certified.program)
        (fun b : UInt16 => scalarValue (.uint16 b)) uint16Value_injective)
      (fun a : Option UInt32 × UInt16 => subMask a.1 a.2) :=
  subMask.certified.total Interface.empty

/--
info: 'CertiLeanTest.Certify.TotalImage.subMask.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms subMask.certified.total

/-- Whether `x` is `1`, whatever the option: `_redArg` compares with `lean_uint16_dec_eq`. -/
def eqOne (o : Option UInt32) (x : UInt16) : Bool :=
  (x == 1 : Bool)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean eqOne

/-- Lean source → C correctness for `eqOne` over the dispatcher of its program, the instance at the empty
interface of its total in every generated runtime: every execution of a call of its Clight function
on the input image of its arguments ends, and it returns `eqOne o x`. -/
example :
    TotalCorrect
      (clightSystem eqOne.certified.program (dispatcher eqOne.certified.program)
        eqOne.certified.function)
      ((imageInputs eqOne.certified.program (dispatcher eqOne.certified.program)
        (fun a : Option UInt32 × UInt16 => (objectImage a.1).1)
        fun a => [.image (objectImage a.1).2, .scalar (.uint16 a.2)]).atCalls fun _ _ h => h)
      (clightOutputs eqOne.certified.program (dispatcher eqOne.certified.program)
        (fun b : Bool => scalarValue (.uint8 b.toUInt8)) boolValue_injective)
      (fun a : Option UInt32 × UInt16 => eqOne a.1 a.2) :=
  eqOne.certified.total Interface.empty

/--
info: 'CertiLeanTest.Certify.TotalImage.eqOne.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eqOne.certified.total

end CertiLeanTest.Certify.TotalImage
