/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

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
every body whose holes call the kinds of the table takes it. `shlOf` (`x <<< y`), `powOf`
(`x ^ y`), `gcdOf` (`x.gcd y`), `log2Of` (`x.log2`), `powModOf` (`x.powMod y m`) and `predOf`
(`x.pred`) call `Nat.shiftLeft`, `Nat.pow`, `Nat.gcd`, `Nat.log2`, `Nat.powMod` and `Nat.pred`, which
are no kinds of the table: their C functions `lean_nat_shiftl`, `lean_nat_pow`, `lean_nat_gcd`,
`lean_nat_log2`, `lean_nat_powmod` and `lean_nat_pred` have no header row, and the bodies are
certified on the route of the calls of these functions (`NatCallRefines`, `shlOf_natCallRefines`,
`powOf_natCallRefines`, `gcdOf_natCallRefines`, `log2Of_natCallRefines`,
`powModOf_natCallRefines`, `predOf_natCallRefines`). They are examples of that route: one contract family
(`Contract.NatCall.family`) for every operation of the table.

`natAbsOf` (`i.natAbs`) calls `Int.natAbs`, whose `lean_nat_abs` has a Clight1 body
(`NatAbsClight`): it converts a negative integer negated by `lean_int_neg`, and a nonnegative one
after one more reference (`lean_inc`), by `lean_int_to_nat`, whose slow path is the contract of
`lean_big_int_to_nat`; the increment needs the counts of the heap, so its claim is
`EndToEnd.CountedNatAbsCallRefines`, under `WithCounts 0` of the tie. It is one example of the
route: every body whose holes call `Int.natAbs` takes it at the LP64 header
(`Closing.Input.CalleeEntryReady.countedNatAbsCallRefines_linked`). `natAbsToInt`
(`Int.ofNat i.natAbs`) calls `Int.ofNat` as well: its claim is the same, by
`Closing.Input.CalleeEntryReady.countedNatAbsCallRefines_withInt`, the fresh MPZ object of
`lean_big_size_t_to_int` with the count one.

`modToInt` (`Int.ofNat (n % 10 ^ 9)` with the literal, the shape of
`Std.Time.Nanosecond.instOfNatOrdinal`) calls `Nat.mod` and then `Int.ofNat` on the remainder: its
claim is `EndToEnd.CountedNatArithCallRefines`, by
`Closing.Input.CalleeEntryReady.countedNatArithCallRefines_withInt`, for every body whose holes call
the Nat arithmetic and `Int.ofNat`. `powToInt` (`Int.ofNat (x ^ y)`) calls `Nat.pow` and then
`Int.ofNat`. The counted route handles the exported operation and the conversion in one body.

`allOnesOf` (`2 ^ n - 1`), `lcmOf` (`m * n / Nat.gcd m n`), `coprimeOf` (`Nat.gcd m n == 1`),
`shlMod` (`(a <<< s) % n`) and `uaddOverflowOf` (`decide (x + y ≥ 2 ^ w)`), the shapes of
`BitVec.allOnes`, `Nat.lcm`, `Nat.instDecidableCoprime`, `Fin.shiftLeft` and
`BitVec.uaddOverflow`, mix the operations of that table with the Nat arithmetic or the comparisons
of the registry and decrement their temporaries: the contract module route takes them with drops,
the contracts of the table as external calls (`NatExternal.extend`) and the claim
`Closing.Input.CountedDropsNatCallModuleCallRefines`. They are examples of
`Closing.Input.CalleeEntryReady.countedDropsNatCallModuleCallRefines_linked`, which holds for every
program and every module.
-/

namespace CertiLeanTest.Certify.NatArith

/-- The sum of two naturals: its compiled body is the call of `Nat.add`. -/
def addOf (x y : Nat) : Nat := x + y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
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

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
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

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean width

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

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean total

/-- The claim of `total`, as for `width`. -/
theorem total_headerNatArithCallRefines :
    CertiLean.EndToEnd.HeaderNatArithCallRefines total.certified.program total.certified.function
      total.certified.declaration total.certified.code :=
  total.certified.refines

/-- The quotient of two naturals: its compiled body is the call of `Nat.div`. -/
def divOf (x y : Nat) : Nat := x / y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean divOf

/-- The claim of `divOf`, as for `addOf`, with `lean_nat_div` and `lean_nat_big_div`. -/
theorem divOf_natArithCallRefines :
    CertiLean.EndToEnd.NatArithCallRefines divOf.certified.program divOf.certified.function
      divOf.certified.declaration divOf.certified.code :=
  divOf.certified.refines

/-- The remainder of two naturals: its compiled body is the call of `Nat.mod`. -/
def natModOf (x y : Nat) : Nat := x % y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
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

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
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

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean landOf

/-- The claim of `landOf`, as for `addOf`, with `lean_nat_land` and `lean_nat_big_land`. -/
theorem landOf_natArithCallRefines :
    CertiLean.EndToEnd.NatArithCallRefines landOf.certified.program landOf.certified.function
      landOf.certified.declaration landOf.certified.code :=
  landOf.certified.refines

/-- The bitwise or of two naturals: its compiled body is the call of `Nat.lor`. -/
def lorOf (x y : Nat) : Nat := x ||| y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean lorOf

/-- The claim of `lorOf`, as for `addOf`, with `lean_nat_lor` and `lean_nat_big_lor`. -/
theorem lorOf_natArithCallRefines :
    CertiLean.EndToEnd.NatArithCallRefines lorOf.certified.program lorOf.certified.function
      lorOf.certified.declaration lorOf.certified.code :=
  lorOf.certified.refines

/-- The bitwise exclusive or of two naturals: its compiled body is the call of `Nat.xor`. -/
def xorOf (x y : Nat) : Nat := x ^^^ y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean xorOf

/-- The claim of `xorOf`, as for `addOf`, with `lean_nat_lxor` and `lean_nat_big_xor`. -/
theorem xorOf_natArithCallRefines :
    CertiLean.EndToEnd.NatArithCallRefines xorOf.certified.program xorOf.certified.function
      xorOf.certified.declaration xorOf.certified.code :=
  xorOf.certified.refines

/-- The right shift of two naturals: its compiled body is the call of `Nat.shiftRight`. -/
def shrOf (x y : Nat) : Nat := x >>> y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean shrOf

/-- The claim of `shrOf`, as for `addOf`, with `lean_nat_shiftr` and `lean_nat_big_shiftr`. -/
theorem shrOf_natArithCallRefines :
    CertiLean.EndToEnd.NatArithCallRefines shrOf.certified.program shrOf.certified.function
      shrOf.certified.declaration shrOf.certified.code :=
  shrOf.certified.refines

/-- The left shift of two naturals: its compiled body is the call of `Nat.shiftLeft`. -/
def shlOf (x y : Nat) : Nat := x <<< y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean shlOf

/-- The claim of `shlOf`: at the source model with the calls of the table of the exported `Nat`
runtime functions, under the MPZ tie at every ghost of the route, in the generated program, whose
definitions at the C names of the table are none or the externals of their contracts
(`NatExternal.Externals`). -/
theorem shlOf_natCallRefines :
    CertiLean.EndToEnd.NatCallRefines shlOf.certified.program shlOf.certified.function
      shlOf.certified.declaration shlOf.certified.code :=
  shlOf.certified.refines

/-- The power of two naturals: its compiled body is the call of `Nat.pow`. -/
def powOf (x y : Nat) : Nat := x ^ y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean powOf

/-- The claim of `powOf`, on the route of `shlOf`. -/
theorem powOf_natCallRefines :
    CertiLean.EndToEnd.NatCallRefines powOf.certified.program powOf.certified.function
      powOf.certified.declaration powOf.certified.code :=
  powOf.certified.refines

/-- The greatest common divisor of two naturals: its compiled body is the call of `Nat.gcd`. -/
def gcdOf (x y : Nat) : Nat := x.gcd y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean gcdOf

/-- The claim of `gcdOf`, on the route of `shlOf`. -/
theorem gcdOf_natCallRefines :
    CertiLean.EndToEnd.NatCallRefines gcdOf.certified.program gcdOf.certified.function
      gcdOf.certified.declaration gcdOf.certified.code :=
  gcdOf.certified.refines

/-- The binary logarithm of a natural: its compiled body is the call of `Nat.log2`, an operation of
the table with one argument. -/
def log2Of (x : Nat) : Nat := x.log2

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean log2Of

/-- The claim of `log2Of`, on the route of `shlOf`. -/
theorem log2Of_natCallRefines :
    CertiLean.EndToEnd.NatCallRefines log2Of.certified.program log2Of.certified.function
      log2Of.certified.declaration log2Of.certified.code :=
  log2Of.certified.refines

/-- The modular power of three naturals: its compiled body is the call of `Nat.powMod`, the one
operation of the table with three arguments. -/
def powModOf (x y m : Nat) : Nat := x.powMod y m

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean powModOf

/-- The claim of `powModOf`, on the route of `shlOf`. -/
theorem powModOf_natCallRefines :
    CertiLean.EndToEnd.NatCallRefines powModOf.certified.program powModOf.certified.function
      powModOf.certified.declaration powModOf.certified.code :=
  powModOf.certified.refines

/-- The predecessor of a natural: its compiled body is the call of `Nat.pred`. -/
def predOf (x : Nat) : Nat := x.pred

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean predOf

/-- The claim of `predOf`, on the route of `shlOf`. -/
theorem predOf_natCallRefines :
    CertiLean.EndToEnd.NatCallRefines predOf.certified.program predOf.certified.function
      predOf.certified.declaration predOf.certified.code :=
  predOf.certified.refines

/-- The absolute value of an integer as a natural: its compiled body is the call of
`Int.natAbs`. -/
def natAbsOf (i : Int) : Nat := i.natAbs

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean natAbsOf

/-- The claim of `natAbsOf`: the body refines under the counts of the heap and the tie, with
`lean_nat_abs`, `lean_int_neg`, `lean_int_to_nat` and `lean_big_int_to_nat`. -/
theorem natAbsOf_countedNatAbsCallRefines :
    CertiLean.EndToEnd.CountedNatAbsCallRefines natAbsOf.certified.program
      natAbsOf.certified.function natAbsOf.certified.declaration natAbsOf.certified.code :=
  natAbsOf.certified.refines

/-- The absolute value of an integer as an integer: its compiled body calls `Int.natAbs` and then
`Int.ofNat` on the natural, as `Int.Internal.Linear.abs` and `Std.Time.Internal.UnitVal.abs`
do. -/
def natAbsToInt (i : Int) : Int := Int.ofNat i.natAbs

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean natAbsToInt

/-- The claim of `natAbsToInt`: as for `natAbsOf`, with `lean_nat_to_int` and the contract of
`lean_big_size_t_to_int`, whose fresh MPZ object has the count one. -/
theorem natAbsToInt_countedNatAbsCallRefines :
    CertiLean.EndToEnd.CountedNatAbsCallRefines natAbsToInt.certified.program
      natAbsToInt.certified.function natAbsToInt.certified.declaration natAbsToInt.certified.code :=
  natAbsToInt.certified.refines

/-- The remainder of a natural modulo `10 ^ 9` as an integer: its compiled body calls `Nat.mod` and
then `Int.ofNat` on the remainder, as `Std.Time.Nanosecond.instOfNatOrdinal` does. -/
def modToInt (n : Nat) : Int := Int.ofNat (n % 1000000000)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean modToInt

/-- The claim of `modToInt`: the body refines under the counts of the heap and the tie, with
`lean_nat_mod`, `lean_nat_to_int` and the contract of `lean_big_size_t_to_int`. -/
theorem modToInt_countedNatArithCallRefines :
    CertiLean.EndToEnd.CountedNatArithCallRefines modToInt.certified.program
      modToInt.certified.function modToInt.certified.declaration modToInt.certified.code :=
  modToInt.certified.refines

/-- The conversion to `Int` of a natural power returned by `Nat.pow`. -/
def powToInt (x y : Nat) : Int := Int.ofNat (x ^ y)

/--
error: certilean: G (residual): callee: the array route with the calls of the exported `Nat`
runtime functions: the search with node checks under BodyProfile.natCall leaves 1 hole (witness
arrayCall (hole)): let _x.4 := Int.ofNat _uniq.3
-/
#guard_msgs (drop warning, all) in
certilean_before_passes powToInt

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean powToInt
example := (powToInt.certified.refines :
  ∀ gives, CertiLean.EndToEnd.HeaderRouteModuleCallRefines
    { drops := false, closures := false, tags := false, scalars := false, arrays := false }
    _ _ _ _ _ (.tables gives))

/-- `2 ^ n - 1`, the shape of `BitVec.allOnes`: its compiled body calls `Nat.pow`, an operation of
the table of the exported `Nat` runtime functions, then `Nat.sub` of the Nat arithmetic of
`lean.h` on the power, which it decrements. -/
def allOnesOf (n : Nat) : Nat := 2 ^ n - 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean allOnesOf

/-- The claim of `allOnesOf` at its module `[allOnesOf]`: from arguments that are big numbers at the
parameters that the body drops, its Clight function refines its body under the counts of the heap
and the tie, at the source model with the calls of the table, over the contracts of the Nat
arithmetic and of the table. -/
theorem allOnesOf_countedDropsNatCallModuleCallRefines :
    CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines
      allOnesOf.certified.program
      (List.map CertiLean.EndToEnd.Closing.Input.declaration [allOnesOf.certified.input])
      allOnesOf.certified.function allOnesOf.certified.declaration allOnesOf.certified.code :=
  allOnesOf.certified.refines

/-- The shape of `Nat.lcm`: `Nat.mul` and `Nat.div` of the Nat arithmetic and `Nat.gcd` of the
table, with the product and the divisor decremented. -/
def lcmOf (m n : Nat) : Nat := m * n / Nat.gcd m n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean lcmOf

/-- The claim of `lcmOf`, as for `allOnesOf`. -/
example :
    CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines
      lcmOf.certified.program
      (List.map CertiLean.EndToEnd.Closing.Input.declaration [lcmOf.certified.input])
      lcmOf.certified.function lcmOf.certified.declaration lcmOf.certified.code :=
  lcmOf.certified.refines

/-- The shape of `Nat.instDecidableCoprime`: `Nat.gcd` of the table, then the comparison `Nat.beq`
of the registry on the divisor, which it decrements. -/
def coprimeOf (m n : Nat) : Bool := Nat.gcd m n == 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean coprimeOf

/-- The claim of `coprimeOf`, as for `allOnesOf`. -/
example :
    CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines
      coprimeOf.certified.program
      (List.map CertiLean.EndToEnd.Closing.Input.declaration [coprimeOf.certified.input])
      coprimeOf.certified.function coprimeOf.certified.declaration coprimeOf.certified.code :=
  coprimeOf.certified.refines

/-- The shape of `Fin.shiftLeft`: `Nat.shiftLeft` of the table, then `Nat.mod` of the Nat
arithmetic on the shifted number, which it decrements. -/
def shlMod (n a s : Nat) : Nat := (a <<< s) % n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean shlMod

/-- The claim of `shlMod`, as for `allOnesOf`. -/
example :
    CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines
      shlMod.certified.program
      (List.map CertiLean.EndToEnd.Closing.Input.declaration [shlMod.certified.input])
      shlMod.certified.function shlMod.certified.declaration shlMod.certified.code :=
  shlMod.certified.refines

/-- The shape of `BitVec.uaddOverflow`: `Nat.add` of the Nat arithmetic and `Nat.pow` of the table,
then the comparison `Nat.decLe` of the registry on both, which it decrements. -/
def uaddOverflowOf (w x y : Nat) : Bool := decide (x + y ≥ 2 ^ w)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean uaddOverflowOf

/-- The claim of `uaddOverflowOf`, as for `allOnesOf`. -/
example :
    CertiLean.EndToEnd.Closing.Input.CountedDropsNatCallModuleCallRefines
      uaddOverflowOf.certified.program
      (List.map CertiLean.EndToEnd.Closing.Input.declaration [uaddOverflowOf.certified.input])
      uaddOverflowOf.certified.function uaddOverflowOf.certified.declaration
      uaddOverflowOf.certified.code :=
  uaddOverflowOf.certified.refines

end CertiLeanTest.Certify.NatArith
