/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# `f.certified.total` from the counted route alone

The counted route states total correctness in three ways (`CountedRoute.addTotal`): through the call route, from
its own claim, and for a function that returns an argument from its claim at every reached memory.
`certilean_counted f` checks `f` by this route only, so the older routes play no part here.

At every runtime, since the C functions that the call reaches call no external function:

* `larger` branches on a comparison, `turned` maps an enumeration, and `clamp` calls two functions of its
  module: a scalar result;
* `radix` and `number` return a `Nat` by `lean_unsigned_to_nat` and `lean_uint8_to_nat`, which call a
  function of the runtime only for larger words (`wordToNatFunctions`);
* `bits` returns a `BitVec 16` and `index` a `Fin 256`, which are numbers in compiled code
  (`numberOf?`);
* `ignored : Char → PUnit` returns `lean_box(0)`;
* `capital` adds `4294967264` after two comparisons. The kernel never compares this sum with a side that
  still waits for one of them, which would take it as many steps (`decisionLeaf`);
* `blank` matches a character against two literals. Lean moves the answer of such a branch along the proof
  that the character is the literal (`moved?`);
* `both` takes two propositions and `after` a type of any universe. The compiler erases them, and the
  statement quantifies them.

At `EndToEnd.dispatcher`, since their C functions call `lean_dec` or a slow path of `lean.h`:

* `below` compares two small `Nat`, and `sameInt` two small `Int`;
* `sameColour` and `instDecidableEqColour` compare two values of an enumeration. They have 25 pairs, so the route
  first tries one derivation for all of them (`Calls.wholeDerivation?`); `warm` calls such a comparison twice.

On every argument tree that a caller can build, `kept` returns its argument and `held` the value of an `Option`.

Without a `total`, and the route says why: `orZero` takes an object, `double` allocates, and `wide`, a number of 64
bits, and `next`, a sum of numbers, have a result that the call route does not take and C functions that call
functions of the runtime.
-/

namespace CertiLeanTest.Certify.CountedTotal

open Lean Elab Command

universe u

open CertiLean CertiLean.Source.Claim CertiLean.EndToEnd CertiLean.Tactic CertiLean.Tactic.Certify

/-- Checks the declaration `f` of the current module by the counted route alone and keeps its
theorems. It prints the scope of `f.certified.total`, or why there is none. -/
elab "certilean_counted " id:ident : command => do
  let f ← liftCoreM <| resolveConst id
  let decided ← liftTermElabM <| ExceptT.run do
    let record := certileanNamespace (← getEnv) f ++ `record
    let (_, recording) ← addRecorded (← recordDeclaration f) record
    CountedRoute.build f recording
  match decided with
  | .error rejection => throwError "{rejection.phase}: {rejection.reason}"
  | .ok certified => match certified.totalScope?, certified.totalReason? with
    | some scope, none => logInfo m!"{scope.text}"
    | none, some reason => logInfo m!"{reason}"
    | _, _ => throwError "a total and a reason for none"

/-- The larger of two bytes. -/
@[noinline] def larger (x y : UInt8) : UInt8 := if x < y then y else x

/-- The smaller of two bytes. -/
@[noinline] def smaller (x y : UInt8) : UInt8 := if x < y then x else y

/-- A byte between two bounds. -/
def clamp (x low high : UInt8) : UInt8 := larger low (smaller x high)

/-- Four directions. -/
inductive Side where
  | north | east | south | west

/-- A quarter turn. -/
def turned : Side → Side
  | .north => .east
  | .east => .south
  | .south => .west
  | .west => .north

/-- The base of the numbers that a flag selects. -/
def radix (hexadecimal : Bool) : Nat := if hexadecimal then 16 else 10

/-- The number of a byte. -/
def number (x : UInt8) : Nat := x.toNat

/-- The number of a word of 64 bits. -/
def wide (x : UInt64) : Nat := x.toNat

/-- The bits of a signed number. -/
def bits (x : Int16) : BitVec 16 := x.toBitVec

/-- The place of a byte in a table. -/
def index (x : UInt8) : Fin 256 := x.toFin

/-- The unit. -/
def ignored (_ : Char) : PUnit.{1} := ⟨⟩

/-- The capital letter of a small one, by its code. -/
def capital (x : UInt32) : UInt32 := if 97 ≤ x ∧ x ≤ 122 then x + 4294967264 else x

/-- Whether a character is a space or a tab. -/
def blank (c : Char) : Bool := c matches ' ' | '\t'

/-- Whether both propositions hold. -/
def both {p q : Prop} [Decidable p] [Decidable q] : Bool := decide (p ∧ q)

/-- The byte after `x`, at any type. -/
def after (_ : Type u) (x : UInt8) : UInt8 := x + 1

/-- Whether a number is below another. -/
def below (m n : Nat) : Bool := decide (m < n)

/-- Whether two integers are the same. -/
def sameInt (i j : Int) : Bool := i == j

/-- Five colours. -/
inductive Colour where
  | red | green | blue | white | black
  deriving DecidableEq

/-- Whether two colours are the same. -/
def sameColour (c d : Colour) : Bool := c == d

/-- Whether the colour is one of two. -/
def warm (c : Colour) : Bool := c == .red || c == .white

/-- The argument. -/
def kept {α : Type} (x : α) : α := x

/-- The value of an option that has one. -/
def held {α : Type} (x : Option α) (h : x.isSome = true) : α := x.get h

/-- A byte or zero. -/
def orZero (x : Option UInt8) : UInt8 := x.getD 0

/-- The number after a byte. -/
def next (x : UInt8) : Nat := x.toNat + 1

/-- A byte twice. -/
def double (x : UInt8) : UInt8 × UInt8 := (x, x)

/-- info: Lean source → C: every runtime interface; scalar, scalar -> scalar -/
#guard_msgs in
certilean_counted larger

/-- info: Lean source → C: every runtime interface; scalar, scalar, scalar -> scalar -/
#guard_msgs in
certilean_counted clamp

/-- info: Lean source → C: every runtime interface; scalar -> scalar -/
#guard_msgs in
certilean_counted turned

/-- info: Lean source → C: every runtime interface; scalar -> tagged Nat < 2^63 -/
#guard_msgs in
certilean_counted radix

/-- info: Lean source → C: every runtime interface; scalar -> tagged Nat < 2^63 -/
#guard_msgs in
certilean_counted number

/-- info: the counted route states no total; the C function lean_uint64_to_nat calls lean_big_uint64_to_nat, which has no body in the program; the call route: the result type Nat is not Bool, an unsigned integer type or an enumeration -/
#guard_msgs in
certilean_counted wide

/-- info: Lean source → C: every runtime interface; scalar -> tagged Nat < 2^63 -/
#guard_msgs in
certilean_counted bits

/-- info: Lean source → C: every runtime interface; scalar -> tagged Nat < 2^63 -/
#guard_msgs in
certilean_counted index

/-- info: Lean source → C: every runtime interface; scalar -> lean_box(0) of a type with one value -/
#guard_msgs in
certilean_counted ignored

/-- info: Lean source → C: every runtime interface; scalar -> scalar -/
#guard_msgs in
certilean_counted capital

/-- info: Lean source → C: every runtime interface; scalar -> scalar -/
#guard_msgs in
certilean_counted blank

/-- info: Lean source → C: every runtime interface; scalar, scalar -> scalar -/
#guard_msgs in
certilean_counted both

/-- info: Lean source → C: every runtime interface; scalar -> scalar -/
#guard_msgs in
certilean_counted after

/-- info: Lean source → C: EndToEnd.dispatcher; tagged Nat < 2^63, tagged Nat < 2^63 -> scalar -/
#guard_msgs in
certilean_counted below

/-- info: Lean source → C: EndToEnd.dispatcher; small Int scalar object, small Int scalar object -> scalar -/
#guard_msgs in
certilean_counted sameInt

/-- info: Lean source → C: EndToEnd.dispatcher; scalar, scalar -> scalar -/
#guard_msgs in
certilean_counted instDecidableEqColour

/-- info: Lean source → C: EndToEnd.dispatcher; scalar, scalar -> scalar -/
#guard_msgs in
certilean_counted sameColour

/-- info: Lean source → C: EndToEnd.dispatcher; scalar -> scalar -/
#guard_msgs in
certilean_counted warm

/-- info: Lean source → C: GeneratedRuntime over the empty base with inline header identifiers; buildable encoded object tree -> buildable encoded object tree -/
#guard_msgs in
certilean_counted kept

/-- info: Lean source → C: GeneratedRuntime over the empty base with inline header identifiers; buildable encoded object tree -> buildable encoded object tree -/
#guard_msgs in
certilean_counted held

/-- info: the counted route states no total; the parameter x has the type Option UInt8, which is not Bool, an unsigned integer type or an enumeration -/
#guard_msgs in
certilean_counted orZero

/-- info: the counted route states no total; the C function lean_nat_add calls lean_is_scalar, which has no body in the program; the call route: the result type Nat is not Bool, an unsigned integer type or an enumeration -/
#guard_msgs in
certilean_counted next

/-- info: the counted route states no total; the result type UInt8 × UInt8 is not Bool, an unsigned integer type or an enumeration -/
#guard_msgs in
certilean_counted double

/-- At every runtime every execution of the C call of `larger` on two bytes ends, and it returns the
byte of `larger x y`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem larger.certified.program runtime larger.certified.function)
      (clightCallInputs larger.certified.program runtime fun a : UInt8 × UInt8 =>
        List.map scalarValue [.uint8 a.1, .uint8 a.2])
      (clightOutputs larger.certified.program runtime (fun b => scalarValue (.uint8 b))
        uint8Value_injective)
      (fun a => larger a.1 a.2) :=
  larger.certified.total runtime

/-- The call returns that byte, too. -/
example (x y : UInt8) :
    Returns larger.certified.program larger.certified.function [.uint8 x, .uint8 y]
      (.uint8 (larger x y)) :=
  larger.certified.returnsValue (x, y)

/-- The C call of `bits` returns the number of the bits, and only one `BitVec 16` has it. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem bits.certified.program runtime bits.certified.function)
      (clightCallInputs bits.certified.program runtime fun a : Int16 =>
        List.map scalarValue [.uint16 a.toUInt16])
      (clightValueOutputs bits.certified.program runtime
        (fun b : BitVec 16 => MemRep.nat.holds CompCert.V318.Concrete.Memory.empty b.toNat)
        fun _ _ v h h' => BitVec.eq_of_toNat_eq
          (MemRep.nat.functional CompCert.V318.Concrete.Memory.empty _ _ v h h'))
      (fun a => bits a) :=
  bits.certified.total runtime

/-- The C call of `index` returns the number of the place. -/
example (x : UInt8) :
    Returns index.certified.program index.certified.function [.uint8 x]
      (.uint64 (CompCert.V318.Concrete.Runtime.taggedWord (index x).val)) :=
  index.certified.returnsValue x

/-- The C call of `both` takes `lean_box(0)` for each of the two propositions. -/
example {p q : Prop} [Decidable p] [Decidable q] :
    Returns both.certified.program both.certified.function
      [.uint64 (CompCert.V318.Concrete.Runtime.taggedWord 0),
        .uint64 (CompCert.V318.Concrete.Runtime.taggedWord 0),
        .uint8 (decide p).toUInt8, .uint8 (decide q).toUInt8]
      (.uint8 (both (p := p) (q := q)).toUInt8) :=
  both.certified.returnsValue (p := p) (q := q) (inferInstance, inferInstance)

/-- The type is one of any universe. -/
example (x : UInt8) :
    Returns after.certified.program after.certified.function
      [.uint64 (CompCert.V318.Concrete.Runtime.taggedWord 0), .uint8 x] (.uint8 (x + 1)) :=
  after.certified.returnsValue (Type 3) x

/-- The C call of `below` on the scalar objects of two numbers below `2 ^ 63` returns whether one is below the
other. -/
example (m n : Nat) (hm : m < 2 ^ 63) (hn : n < 2 ^ 63) :
    ReturnsAtCalls below.certified.program (dispatcher below.certified.program) below.certified.function
      [.uint64 (CompCert.V318.Concrete.Runtime.taggedWord m),
        .uint64 (CompCert.V318.Concrete.Runtime.taggedWord n)]
      (.uint8 (decide (m < n)).toUInt8) :=
  below.certified.returnsAtCalls (⟨m, hm⟩, ⟨n, hn⟩)

/-- The C call of the derived equality of `Colour` returns whether the two colours are the same. -/
example (c d : Colour) :
    ReturnsAtCalls instDecidableEqColour.certified.program
      (dispatcher instDecidableEqColour.certified.program) instDecidableEqColour.certified.function
      [.uint8 c.ctorIdx.toUInt8, .uint8 d.ctorIdx.toUInt8] (.uint8 (decide (c = d)).toUInt8) :=
  instDecidableEqColour.certified.returnsAtCalls (c, d)

/-- `kept` returns its argument, for every way to lay a type out as argument trees. -/
example {α : Type} (encoding : Encoding α) :=
  (kept.certified.total encoding :
    TotalCorrect _ _ _ fun a : Closing.Input.RetainedValue none encoding => a.val)

/-- info: #assert_axioms: checked 19, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms larger.certified.total clamp.certified.total turned.certified.total
  radix.certified.total number.certified.total ignored.certified.total capital.certified.total
  bits.certified.total index.certified.total blank.certified.total
  both.certified.returnsValue after.certified.returnsValue
  below.certified.total sameInt.certified.total instDecidableEqColour.certified.total
  sameColour.certified.total warm.certified.total kept.certified.total held.certified.total

end CertiLeanTest.Certify.CountedTotal
