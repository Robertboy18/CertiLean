/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for the contract route at calls of the Nat arithmetic and bitwise kinds

The C of a function that calls `Nat.add` or `Nat.sub` calls `lean_nat_add` or `lean_nat_sub`
(lean.h): on two tagged naturals whose result is tagged it computes it inline, otherwise it calls
the runtime function `lean_nat_big_add` or `lean_nat_big_sub`, or boxes the result through
`lean_usize_to_nat`. The lowering defines their Clight1 bodies and declares the big functions
(`ToClight.natArithDefinitions`), and `certilean` certifies `addOf` (`x + y`) and `subOf`
(`x - y`) on the contract route (the fragment `contract`): the generated theorem
`f.certified.refines` is `EndToEnd.NatArithCallRefines` over the generated program, function,
declaration and body, compiler IR → C refinement under the contract scope extended by the contracts of
`Contract.NatArith.family`, at every entry world and entry heap whose ghost
`MpzGhost.withWord entry entryHeap` ties the source heap.

The slice of the arithmetic in the assembled program is `NatArithRun.Slice.ofInput` at the
generated input, so these claims are instances of every premise of that theorem.

`width` (`s.stop - s.start`) and `total` (`s.start + s.stop`) project the fields of a structure
before the call: they are decided at the inline-closure header, and their claims are
`EndToEnd.HeaderNatArithCallRefines`, whose slice takes the Clight1 `lean_unbox` of that header.

`divOf` (`x / y`) calls `Nat.div`, whose `lean_nat_div` is a kind of the same table: on two tagged
naturals it divides inline (Lean's `x / 0 = 0`), otherwise it calls `lean_nat_big_div`; its claim
is `EndToEnd.NatArithCallRefines` too.

`natModOf` (`x % y`) calls `Nat.mod`, whose `lean_nat_mod` is a kind of the table as well: on a
big first argument and the tagged zero its `lean_nat_big_mod` returns that argument itself after
one more reference (`x % 0 = x`), so the call needs the counts of the heap, and its claim is
`EndToEnd.CountedNatArithCallRefines`, under `WithCounts 0` of the tie.

`mulOf` (`x * y`) calls `Nat.mul`, whose `lean_nat_mul` is a kind of the table too: on two tagged
naturals whose product is at most `LEAN_MAX_SMALL_NAT` it multiplies inline, a nonzero product
above it goes to `lean_nat_overflow_mul`, otherwise it calls `lean_nat_big_mul`; its claim is
`EndToEnd.NatArithCallRefines`.

`landOf` (`x &&& y`) and `lorOf` (`x ||| y`) call `Nat.land` and `Nat.lor`, whose `lean_nat_land`
and `lean_nat_lor` are kinds of the table as well: on two tagged naturals they combine the bits
inline (the result is tagged), otherwise they call `lean_nat_big_land` or `lean_nat_big_lor`; their
claims are `EndToEnd.NatArithCallRefines`. `xorOf` (`x ^^^ y`) calls `Nat.xor`, whose
`lean_nat_lxor` is a kind of the table too: on two tagged naturals it boxes the exclusive or of the
unboxed words (`lean_box`), otherwise it calls `lean_nat_big_xor`; its claim is the same.
`shrOf` (`x >>> y`) calls `Nat.shiftRight`, whose `lean_nat_shiftr` is a kind of the table too:
on two tagged naturals it shifts the unboxed word inline (`0` from a shift of 64 or more),
otherwise it calls `lean_nat_big_shiftr`, whose contract covers the shifts below `2 ^ 32` and
those to `0` (`Contract.NatArith.Guard`); its claim is the same. They are examples of the route:
every body whose holes call the kinds of the table takes it.

`NatArith.External` has the calls of `Nat` operations that are no kinds of the table, and
`NatArith.Mixed` the bodies with calls on `Int` or of both tables.
-/

namespace CertiLeanTest.Certify.NatArith

/-- The sum of two naturals: its compiled body is the call of `Nat.add`. -/
def addOf (x y : Nat) : Nat := x + y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addOf

/-- The claim of `addOf`: its Clight function refines its body under the contracts of the
big-number functions and of the Nat arithmetic, and the memory-reading invariant. -/
theorem addOf_natArithCallRefines :
    CertiLean.EndToEnd.NatArithCallRefines addOf.certified.program addOf.certified.function
      addOf.certified.declaration addOf.certified.code :=
  addOf.certified.refines

/-- The program of `addOf` is assembled with the LP64 header. -/
example : addOf.certified.input.inlineClosure = false := rfl

/-- The truncated difference of two naturals: its compiled body is the call of `Nat.sub`. -/
def subOf (x y : Nat) : Nat := x - y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean subOf

/-- The claim of `subOf`, as for `addOf`. -/
theorem subOf_natArithCallRefines :
    CertiLean.EndToEnd.NatArithCallRefines subOf.certified.program subOf.certified.function
      subOf.certified.declaration subOf.certified.code :=
  subOf.certified.refines

/-- Two naturals as the fields of a structure. -/
structure Span where
  start : Nat
  stop : Nat

/-- The width of a span: its compiled body projects both fields of the borrowed object before the
call of `Nat.sub`, so it is decided at the inline-closure header, whose profile has the
projection facts. -/
def width (s : Span) : Nat := s.stop - s.start

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean width
#assert_axioms width.certified.refines width.certified.total

/-- The claim of `width`: its Clight function refines its body at the inline-closure header under
the contracts of the big-number functions and of the Nat arithmetic. -/
theorem width_headerNatArithCallRefines :
    CertiLean.EndToEnd.HeaderNatArithCallRefines width.certified.program width.certified.function
      width.certified.declaration width.certified.code :=
  width.certified.refines

/-- The program of `width` is assembled with the inline-closure header. -/
example : width.certified.input.inlineClosure = true := rfl

/-- The sum of the fields of a span, as `width` with `Nat.add`. -/
def total (s : Span) : Nat := s.start + s.stop

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean total
#assert_axioms total.certified.refines total.certified.total

/-- The claim of `total`, as for `width`. -/
theorem total_headerNatArithCallRefines :
    CertiLean.EndToEnd.HeaderNatArithCallRefines total.certified.program total.certified.function
      total.certified.declaration total.certified.code :=
  total.certified.refines

/-- The quotient of two naturals: its compiled body is the call of `Nat.div`. -/
def divOf (x y : Nat) : Nat := x / y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean divOf

/-- The claim of `divOf`, as for `addOf`, with `lean_nat_div` and `lean_nat_big_div`. -/
theorem divOf_natArithCallRefines :
    CertiLean.EndToEnd.NatArithCallRefines divOf.certified.program divOf.certified.function
      divOf.certified.declaration divOf.certified.code :=
  divOf.certified.refines

/-- The remainder of two naturals: its compiled body is the call of `Nat.mod`. -/
def natModOf (x y : Nat) : Nat := x % y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean natModOf

/-- The claim of `natModOf`: the body refines under the counts of the heap and the tie, with
`lean_nat_mod` and `lean_nat_big_mod`. -/
theorem natModOf_countedNatArithCallRefines :
    CertiLean.EndToEnd.CountedNatArithCallRefines natModOf.certified.program
      natModOf.certified.function natModOf.certified.declaration natModOf.certified.code :=
  natModOf.certified.refines

/-- The product of two naturals: its compiled body is the call of `Nat.mul`. -/
def mulOf (x y : Nat) : Nat := x * y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean mulOf

/-- The claim of `mulOf`, as for `addOf`, with `lean_nat_mul`, `lean_nat_overflow_mul` and
`lean_nat_big_mul`. -/
theorem mulOf_natArithCallRefines :
    CertiLean.EndToEnd.NatArithCallRefines mulOf.certified.program mulOf.certified.function
      mulOf.certified.declaration mulOf.certified.code :=
  mulOf.certified.refines

/-- The bitwise and of two naturals: its compiled body is the call of `Nat.land`. -/
def landOf (x y : Nat) : Nat := x &&& y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean landOf

/-- The claim of `landOf`, as for `addOf`, with `lean_nat_land` and `lean_nat_big_land`. -/
theorem landOf_natArithCallRefines :
    CertiLean.EndToEnd.NatArithCallRefines landOf.certified.program landOf.certified.function
      landOf.certified.declaration landOf.certified.code :=
  landOf.certified.refines

/-- The bitwise or of two naturals: its compiled body is the call of `Nat.lor`. -/
def lorOf (x y : Nat) : Nat := x ||| y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean lorOf

/-- The claim of `lorOf`, as for `addOf`, with `lean_nat_lor` and `lean_nat_big_lor`. -/
theorem lorOf_natArithCallRefines :
    CertiLean.EndToEnd.NatArithCallRefines lorOf.certified.program lorOf.certified.function
      lorOf.certified.declaration lorOf.certified.code :=
  lorOf.certified.refines

/-- The bitwise exclusive or of two naturals: its compiled body is the call of `Nat.xor`. -/
def xorOf (x y : Nat) : Nat := x ^^^ y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean xorOf

/-- The claim of `xorOf`, as for `addOf`, with `lean_nat_lxor` and `lean_nat_big_xor`. -/
theorem xorOf_natArithCallRefines :
    CertiLean.EndToEnd.NatArithCallRefines xorOf.certified.program xorOf.certified.function
      xorOf.certified.declaration xorOf.certified.code :=
  xorOf.certified.refines

/-- The right shift of two naturals: its compiled body is the call of `Nat.shiftRight`. -/
def shrOf (x y : Nat) : Nat := x >>> y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean shrOf

/-- The claim of `shrOf`, as for `addOf`, with `lean_nat_shiftr` and `lean_nat_big_shiftr`. -/
theorem shrOf_natArithCallRefines :
    CertiLean.EndToEnd.NatArithCallRefines shrOf.certified.program shrOf.certified.function
      shrOf.certified.declaration shrOf.certified.code :=
  shrOf.certified.refines

-- Check both headers and every arithmetic selection exercised above at the entry
-- digit table. The statements at the entry-heap model are checked separately.
#assert_axioms
  addOf.certified.refines_digits subOf.certified.refines_digits width.certified.refines_digits
  total.certified.refines_digits divOf.certified.refines_digits mulOf.certified.refines_digits
  landOf.certified.refines_digits lorOf.certified.refines_digits xorOf.certified.refines_digits
  shrOf.certified.refines_digits

end CertiLeanTest.Certify.NatArith
