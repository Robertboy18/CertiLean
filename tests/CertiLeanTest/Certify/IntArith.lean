/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Certify on the `Int` arithmetic calls

The C of a function that calls `Int.add`, `Int.sub` or `Int.mul` calls `lean_int_add`,
`lean_int_sub` or `lean_int_mul` (lean.h): on two tagged integers it computes the `int64_t` result
inline and boxes it through `lean_int64_to_int`, otherwise it calls the runtime function
`lean_int_big_add`, `lean_int_big_sub` or `lean_int_big_mul`; a call of `Int.neg` calls
`lean_int_neg`, the same on one integer with the runtime function `lean_int_big_neg`. The lowering
defines their Clight1 bodies and declares the big functions (`ToClight.intArithDefinitions`), and
`certilean` certifies `addOf` (`x + y`), `subOf` (`x - y`), `mulOf` (`x * y`) and `negOf`
(`-x`) on the contract route: the generated theorem `f.certified.refines` is
`EndToEnd.IntArithCallRefines` over the generated program, function, declaration and body, claim
compiler IR → C refinement under the contract scope extended by the contracts of `Contract.IntArith.family`, at every
entry world and entry heap whose ghost `MpzGhost.withWord entry entryHeap` ties the source heap.

The slice of the arithmetic in the assembled program is `IntArithRun.Slice.ofInput` at the
generated input, so these claims are instances of every premise of that theorem; `addOf` is
assembled with the LP64 header, whose `lean_unbox` is external.

`width` (`s.stop - s.start`) and `negStart` (`-s.start`) project the fields of a structure before
the call: they are decided at the inline-closure header, whose `lean_unbox` has a Clight1 body,
and their claim is `EndToEnd.HeaderIntArithCallRefines`.

`addOrSub` calls `Int.add` in one arm of a `cases` on a `Bool` and `Int.sub` in the other; its
claim is `EndToEnd.IntArithCallRefines` with the functions of both kinds.

The quotients are kinds of the same table: `divOf` (`x / y`, a call of `Int.ediv`) and `tdivOf`
(`x.tdiv y`, a call of `Int.tdiv`) call `lean_int_ediv` and `lean_int_div`, whose Clight1 bodies
read tagged integers through `lean_scalar_to_int`, return the boxed zero on a zero divisor (Lean's
`x / 0 = 0`) and otherwise call `lean_int_big_ediv` or `lean_int_big_div` on a big integer, and
their claim is `EndToEnd.IntArithCallRefines` too.

The remainders are kinds of the table as well: `modOf` (`x % y`, a call of `Int.emod`) calls
`lean_int_emod`, which returns its first argument itself on a zero divisor (`x % 0 = x`), so it
builds no fresh result (`IntArithClight.Kind.builds`); its claim is
`EndToEnd.CountedIntArithCallRefines`, under the counts of the heap, where the returned argument
holds one more reference. `powOf` (`x ^ n`, a call of `Int.pow`, which is outside the table) is
rejected. `addMul` (`(x + y) * x`) releases the result of the first call (`dec`) after the
second: a body with a `dec` is outside the bodies of the contract route (`ContractLine.check`), and
the contract module route takes it at the module of its definition alone, with the counts of the
heap and the releases; its claim is `EndToEnd.Closing.Input.CountedDropsIntArithModuleCallRefines`.

`negOr` (`if b then -n else n`) calls `Int.neg` in one arm and returns its borrowed argument in the
other, after an increment (`inc`): the contract route takes it with its count steps
(`ContractLine.checkCounted`), and its claim is `EndToEnd.CountedIntArithCallRefines`.
-/

namespace CertiLeanTest.Certify.IntArith

/-- The sum of two integers: its compiled body is the call of `Int.add`. -/
def addOf (x y : Int) : Int := x + y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addOf

/-- The claim of `addOf`: its Clight function refines its body under the contracts of the
big-number functions and of the `Int` arithmetic, and the memory-reading invariant. -/
theorem addOf_intArithCallRefines :
    CertiLean.EndToEnd.IntArithCallRefines addOf.certified.program addOf.certified.function
      addOf.certified.declaration addOf.certified.code :=
  addOf.certified.refines

/-- The program of `addOf` is assembled with the LP64 header. -/
example : addOf.certified.input.inlineClosure = false := rfl

/-- The difference of two integers: its compiled body is the call of `Int.sub`. -/
def subOf (x y : Int) : Int := x - y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean subOf

/-- The claim of `subOf`, as for `addOf`. -/
theorem subOf_intArithCallRefines :
    CertiLean.EndToEnd.IntArithCallRefines subOf.certified.program subOf.certified.function
      subOf.certified.declaration subOf.certified.code :=
  subOf.certified.refines

/-- The product of two integers: its compiled body is the call of `Int.mul`. -/
def mulOf (x y : Int) : Int := x * y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean mulOf

/-- The claim of `mulOf`, as for `addOf`. -/
theorem mulOf_intArithCallRefines :
    CertiLean.EndToEnd.IntArithCallRefines mulOf.certified.program mulOf.certified.function
      mulOf.certified.declaration mulOf.certified.code :=
  mulOf.certified.refines

/-- Two integers as the fields of a structure. -/
structure Span where
  start : Int
  stop : Int

/-- The width of a span: its compiled body projects both fields of the borrowed object before the
call of `Int.sub`, so it is decided at the inline-closure header, whose profile has the projection
facts. -/
def width (s : Span) : Int := s.stop - s.start

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean width

/-- The claim of `width`: its Clight function refines its body at the inline-closure header under
the contracts of the big-number functions and of the `Int` arithmetic. -/
theorem width_headerIntArithCallRefines :
    CertiLean.EndToEnd.HeaderIntArithCallRefines width.certified.program width.certified.function
      width.certified.declaration width.certified.code :=
  width.certified.refines

/-- The program of `width` is assembled with the inline-closure header. -/
example : width.certified.input.inlineClosure = true := rfl

/-- The negation of an integer: its compiled body is the call of `Int.neg`. -/
def negOf (x : Int) : Int := -x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean negOf

/-- The claim of `negOf`, as for `addOf`: the call of `lean_int_neg` takes the fast path on a tagged
integer whose negation is small, calls `lean_big_int64_to_int` on the tagged `-2 ^ 31` and
`lean_int_big_neg` on every other integer. -/
theorem negOf_intArithCallRefines :
    CertiLean.EndToEnd.IntArithCallRefines negOf.certified.program negOf.certified.function
      negOf.certified.declaration negOf.certified.code :=
  negOf.certified.refines

/-- The negated start of a span: its compiled body projects the field before the call of
`Int.neg`, so it is decided at the inline-closure header. -/
def negStart (s : Span) : Int := -s.start

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean negStart

/-- The claim of `negStart`, as for `width`. -/
theorem negStart_headerIntArithCallRefines :
    CertiLean.EndToEnd.HeaderIntArithCallRefines negStart.certified.program
      negStart.certified.function negStart.certified.declaration negStart.certified.code :=
  negStart.certified.refines

/-- The sum or the difference of two integers: its compiled body is a `cases` on `b` with the call
of `Int.add` in one arm and the call of `Int.sub` in the other. -/
def addOrSub (b : Bool) (x y : Int) : Int := if b then x + y else x - y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addOrSub

/-- The claim of `addOrSub`, as for `addOf`, over the functions of `lean_int_add` and
`lean_int_sub`. -/
theorem addOrSub_intArithCallRefines :
    CertiLean.EndToEnd.IntArithCallRefines addOrSub.certified.program addOrSub.certified.function
      addOrSub.certified.declaration addOrSub.certified.code :=
  addOrSub.certified.refines

/-- The Euclidean quotient of two integers: its compiled body is the call of `Int.ediv`. -/
def divOf (x y : Int) : Int := x / y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean divOf

/-- The claim of `divOf`, as for `addOf`: the call of `lean_int_ediv` returns the boxed zero on the
tagged zero divisor, computes the quotient inline on two other tagged integers, calls
`lean_big_int64_to_int` when it is not small and `lean_int_big_ediv` on every other pair. -/
theorem divOf_intArithCallRefines :
    CertiLean.EndToEnd.IntArithCallRefines divOf.certified.program divOf.certified.function
      divOf.certified.declaration divOf.certified.code :=
  divOf.certified.refines

/-- The quotient of two integers rounded toward zero: its compiled body is the call of
`Int.tdiv`. -/
def tdivOf (x y : Int) : Int := x.tdiv y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean tdivOf

/-- The claim of `tdivOf`, as for `divOf`, with `lean_int_div` and `lean_int_big_div`. -/
theorem tdivOf_intArithCallRefines :
    CertiLean.EndToEnd.IntArithCallRefines tdivOf.certified.program tdivOf.certified.function
      tdivOf.certified.declaration tdivOf.certified.code :=
  tdivOf.certified.refines

/-- The Euclidean remainder of two integers: its compiled body is the call of `Int.emod`. -/
def modOf (x y : Int) : Int := x % y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean modOf

/-- The claim of `modOf`: the body refines under the counts of the heap and the tie, with
`lean_int_emod` and `lean_int_big_emod`. -/
theorem modOf_countedIntArithCallRefines :
    CertiLean.EndToEnd.CountedIntArithCallRefines modOf.certified.program modOf.certified.function
      modOf.certified.declaration modOf.certified.code :=
  modOf.certified.refines

/-- A power of an integer: its compiled body is the call of `Int.pow`. -/
def powOf (x : Int) (n : Nat) : Int := x ^ n

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of
CertiLeanTest.Certify.IntArith.powOf (witness hole, without node checks): let _x.3 := Int.pow x.1
n.2; the search has no case for this node, and the search with node checks leaves a hole at it or
above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean powOf

/-- A product after a sum: its compiled body calls `Int.add`, then `Int.mul` on the sum, and then
releases the sum (`dec`). -/
def addMul (x y : Int) : Int := (x + y) * x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addMul

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms addMul.certified.refines addMul.certified.total

/-- The claim of `addMul` at the module of its definition alone: the body refines with its release
of the sum under the counts of the heap and the `Int` arithmetic of `lean.h`. -/
example :
    CertiLean.EndToEnd.Closing.Input.CountedDropsIntArithModuleCallRefines
      addMul.certified.program
      (List.map CertiLean.EndToEnd.Closing.Input.declaration [addMul.certified.input])
      addMul.certified.function addMul.certified.declaration addMul.certified.code :=
  addMul.certified.refines

/-- A rejection adds nothing. -/
example : True := by
  run_tac do
    for f in [`powOf] do
      if (← Lean.getEnv).contains (`CertiLeanTest.Certify.IntArith ++ f ++ `certified.refines)
      then throwError "{f}.certified.refines was added"
  trivial

/-- The negation of an integer or the integer itself: its compiled body is a `cases` on `b` with
the call of `Int.neg` in one arm and the increment of the borrowed `n` before its return in the
other. -/
def negOr (b : Bool) (n : Int) : Int := if b then -n else n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean negOr

/-- The claim of `negOr`: the body refines under the counts of the heap and the tie, with
`lean_int_neg` and `lean_int_big_neg`. -/
theorem negOr_countedIntArithCallRefines :
    CertiLean.EndToEnd.CountedIntArithCallRefines negOr.certified.program negOr.certified.function
      negOr.certified.declaration negOr.certified.code :=
  negOr.certified.refines

/-- This operand lives in an initialized cell. An arbitrary argument or its
product can exceed the tagged range. Keep the dispatcher theorem as well. -/
def scale (x : Int) : Int := x * 60

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean scale

example (x : Int) := scale.certified.total x

-- Check both headers and every arithmetic selection exercised above at the entry
-- digit table. The statements at the entry-heap model are checked separately.
#assert_axioms
  scale.certified.total scale.certified.total_warm
  addOf.certified.refines_digits subOf.certified.refines_digits mulOf.certified.refines_digits
  width.certified.refines_digits negOf.certified.refines_digits negStart.certified.refines_digits
  addOrSub.certified.refines_digits divOf.certified.refines_digits tdivOf.certified.refines_digits

end CertiLeanTest.Certify.IntArith
