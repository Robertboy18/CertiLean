/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# `certilean` on a body with join points

The compiled body of `atLeastTwo` (the shape of `Bool.atLeastTwo`) starts with a join point
`_jp.4`. The fragments `return`, `straightLine`, `casesLine` and `line` do not accept a leading
join point; the join route of the selection takes the body: `Closing.joinsBodyCheck` accepts it
(`JoinBodyReady.check` with no leaf and `Closing.joinLexicalCheck`), and the closing theorem is
`Closing.Input.JoinsReady.refines`. The body of `anyThree` declares join points the same way.
The source proof evaluates the shared continuation in its lexical environment for
every Boolean input. Both examples get `total`, as does the tagged result below.

The body of `atLeastTwoNat` has the join point of `atLeastTwo`, whose arms bind natural literals
of type `Nat`: `JoinBodyReady.check` takes a natural literal `let` below `2 ^ 32` of an object
type (`JoinBodyReady.naturalLet`), so the join route takes it. The arm literal `2 ^ 32` of
`atLeastTwoLarge` is outside that range: the join route does not take it and the selection
rejects it. The counted route certifies the function: it takes a literal `n`, `2 ^ 32 ≤ n < 2 ^ 63`,
in the program of the C file and `lean_uint64_to_nat`.

The join point of `atLeastTwoAdd` calls `UInt32.add`: the join route with call `let`s
(`Closing.Input.CalleeEntryReady.joinCallsRefine_profile`) takes it. The body of `atLeastTwoXor`
calls `atLeastTwo`, a function of the same C file and not of `lean.h`: the joined module route
(`Tactic.Certify.JoinedModule`) certifies the two as one module, and `atLeastTwoXorTwo` with the
third member `xorTwo`; the closing theorem `refines` of the route is a `ModuleCallRefines`, from
which `moduleTotalTheorem?` states the total `total` too. The member `ordByte` of `ordXor` has a
`cases` block of three alternatives, which the emitter writes as a `switch` and the body check of
the join route does not take: it is a member of the line route, whose body the body validator
certifies over the call table of the module (`ReadyCallee.entriesCallee`). The body of
`atLeastTwoOrd` declares no join point and calls `atLeastTwo` and `ordByte`: the module route does
not take the module, and the joined module route takes it with `atLeastTwoOrd` of the line route, as
`belowMask` with its member `belowMask._redArg`. The body of `flipXor` calls `flipN`, whose body
calls itself, which the call `let`s of the join route do not take and the line route does not
certify, so the selection rejects it.

The compiled body of `armPair` declares its join point inside an alternative of its `cases`, after
the `box`es and the constructor that the join body reads. The join route takes join points after
`let`s and in join bodies (its jump environment is `JumpStructuralEnvironment.ofCertified`), but
the `cases` of `JoinBodyReady.scalarIf` has alternatives that emit no join point, and the
alternative increments the pair it reads twice, a step `JoinBodyReady` does not take: the
selection rejects the body. The counted route (`Tactic.Certify.CountedRoute`), one of the last
passes, takes joins inside `cases` arms and count steps, and certifies it.
-/

namespace CertiLean.Tactic.JoinPointTests

open CertiLean.CompCert.V318.Concrete.Runtime (Contract.registry Contract.NatArith.family)

/-- At least two of three Booleans hold, as `Bool.atLeastTwo`. -/
def atLeastTwo (a b c : Bool) : Bool := a && b || a && c || b && c

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean atLeastTwo

/-- `a` or `b`, and `c` or `d`; or `a` and `d`. -/
def anyThree (a b c d : Bool) : Bool := (a || b) && (c || d) || a && d

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean anyThree

/-- `1` when at least two of three Booleans hold, else `0`. -/
def atLeastTwoNat (a b c : Bool) : Nat := if a && b || a && c || b && c then 1 else 0

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean atLeastTwoNat

/-- `2 ^ 32` when at least two of three Booleans hold, else `0`. -/
def atLeastTwoLarge (a b c : Bool) : Nat := if a && b || a && c || b && c then 4294967296 else 0

/--
error: certilean: S (selection): no fragment accepts the body of CertiLean.Tactic.JoinPointTests.atLeastTwoLarge:
  return: the body starts with join point _jp.4, not a return
  straightLine: join point _jp.4 is not a let or a return
  casesLine: join point _jp.4 is not a let, a cases block on a byte or a return
  line: join point _jp.4 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all) in
certilean_before_passes atLeastTwoLarge

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean atLeastTwoLarge
example := (atLeastTwoLarge.certified.refines : EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _
  (asked := []))

/-- `(x, y)` when at least two of three Booleans hold, else `(y, x)`: its join points box the
bytes and build the pair. -/
def atLeastTwoPair (a b c : Bool) (x y : UInt8) : UInt8 × UInt8 :=
  if a && b || a && c || b && c then (x, y) else (y, x)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean atLeastTwoPair

/-- The join route with steps takes the body. -/
example : CertiLean.EndToEnd.Closing.Input.JoinStepsReady atLeastTwoPair.certified.input :=
  atLeastTwoPair.certified.ready

/-- `some x` when at least two of three Booleans hold, else `none`: its join point builds the
scalar constructor `none`, a `lean_box(0)` step of the join route. -/
def atLeastTwoSome (a b c : Bool) (x : UInt8) : Option UInt8 :=
  if a && b || a && c || b && c then some x else none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean atLeastTwoSome

/-- The join route with steps takes the body. -/
example : CertiLean.EndToEnd.Closing.Input.JoinStepsReady atLeastTwoSome.certified.input :=
  atLeastTwoSome.certified.ready

/-- `x + 1` when at least two of three Booleans hold, else `x`: its join point calls `UInt32.add`,
a function of `lean.h` with a header row, a call `let` of the join route with call `let`s. -/
def atLeastTwoAdd (a b c : Bool) (x : UInt32) : UInt32 :=
  if a && b || a && c || b && c then x + 1 else x

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean atLeastTwoAdd

/-- The value of a hexadecimal digit, as `hexDigitToUInt8?` of `Std.Http`: its join points read
the closed constants of the digit bounds and call `UInt8.decLe`, `UInt8.sub` and `UInt8.add`. -/
def hexDigitToUInt8V (c : UInt8) : Option UInt8 :=
  if c ≥ '0'.toUInt8 && c ≤ '9'.toUInt8 then
    some (c - '0'.toUInt8)
  else if c ≥ 'a'.toUInt8 && c ≤ 'f'.toUInt8 then
    some (c - 'a'.toUInt8 + 10)
  else if c ≥ 'A'.toUInt8 && c ≤ 'F'.toUInt8 then
    some (c - 'A'.toUInt8 + 10)
  else
    none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean hexDigitToUInt8V

/-- `atLeastTwo` of three Booleans and their exclusive or: the body calls `atLeastTwo`, a
function of the same C file whose body declares join points, so the two are one module of the
joined module route (`ModuleCallRefines`). -/
def atLeastTwoXor (x y c : Bool) : Bool × Bool := (atLeastTwo x y c, x ^^ (y ^^ c))

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean atLeastTwoXor

/-- The claim of the joined module route: the Clight function of `atLeastTwoXor` refines its body
with the calls of its module closed. -/
example :
    EndToEnd.ModuleCallRefines atLeastTwoXor.certified.program
      ([atLeastTwoXor.certified.input,
          atLeastTwoXor.certified.callee.CertiLean.Tactic.JoinPointTests.atLeastTwo.input].map
        EndToEnd.Closing.Input.declaration)
      atLeastTwoXor.certified.function atLeastTwoXor.certified.declaration
      atLeastTwoXor.certified.code :=
  atLeastTwoXor.certified.refines

/-- The exclusive or of two Booleans, a function of its own whose body declares no join point. -/
@[noinline] def xorTwo (x y : Bool) : Bool := x ^^ y

/-- `atLeastTwo` of three Booleans and `xorTwo`: the body calls both, so the three are one module
of the joined module route. -/
def atLeastTwoXorTwo (x y c : Bool) : Bool × Bool := (atLeastTwo x y c, xorTwo x (y ^^ c))

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean atLeastTwoXorTwo

/-- The entry check of the join route with call `let`s also takes the body of `xorTwo`, which
declares no join point: it is a member of the module like `atLeastTwo`. -/
example :
    EndToEnd.Closing.Input.CalleeEntryReady
      atLeastTwoXorTwo.certified.callee.CertiLean.Tactic.JoinPointTests.xorTwo.input :=
  atLeastTwoXorTwo.certified.callee.CertiLean.Tactic.JoinPointTests.xorTwo.ready

/-- The constructor of an `Ordering` as a byte: a `cases` block of three alternatives, which the
emitter writes as a `switch`. -/
@[noinline] def ordByte (o : Ordering) : UInt8 :=
  match o with
  | .lt => 0
  | .eq => 1
  | .gt => 2

/-- The exclusive or of three Booleans and `ordByte`: the body declares join points and calls
`ordByte`, so the two are one module of the joined module route. -/
def ordXor (x y c : Bool) (o : Ordering) : Bool × UInt8 := (x ^^ (y ^^ c), ordByte o)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ordXor

/-- The body check of the join route with call `let`s takes no `switch`, so `ordByte` is a member
of the line route: its readiness is `LineCalleeReady`, and the body validator certifies its body
(`ordXor.certified.callee.<ordByte>.body_ready`). -/
example :
    EndToEnd.Closing.Input.LineCalleeReady
      ordXor.certified.callee.CertiLean.Tactic.JoinPointTests.ordByte.input :=
  ordXor.certified.callee.CertiLean.Tactic.JoinPointTests.ordByte.ready

/-- The total of the joined module route (Lean source → C correctness, in `EndToEnd.dispatcher` only):
every execution of the Clight function of `ordXor` on the bytes of its arguments ends, with the
image of `ordXor` on them in its final memory. -/
example :
    Source.Claim.TotalCorrect
      (Source.Claim.clightMemorySystem ordXor.certified.program
        (EndToEnd.dispatcher ordXor.certified.program) ordXor.certified.function)
      (Source.Claim.clightCallInputs ordXor.certified.program
        (EndToEnd.dispatcher ordXor.certified.program) fun (a : Bool × Bool × Bool × Ordering) =>
        List.map EndToEnd.scalarValue
          [Runtime.Scalar.uint8 a.1.toUInt8, Runtime.Scalar.uint8 a.2.1.toUInt8,
            Runtime.Scalar.uint8 a.2.2.1.toUInt8, Runtime.Scalar.uint8 a.2.2.2.ctorIdx.toUInt8])
      ((Source.Claim.MemRep.image EndToEnd.dispatcherIds
          (Source.Claim.Encoding.bool.prod Source.Claim.Encoding.uint8)).outputs
        ordXor.certified.program (EndToEnd.dispatcher ordXor.certified.program))
      fun (a : Bool × Bool × Bool × Ordering) => ordXor a.1 a.2.1 a.2.2.1 a.2.2.2 :=
  ordXor.certified.total

/-- `atLeastTwo` of three Booleans and `ordByte`: the body declares no join point and is of the
line route, and the module route does not take its module, whose member `atLeastTwo` declares join
points; the joined module route takes the module with `atLeastTwoOrd` of the line route. -/
def atLeastTwoOrd (x y c : Bool) (o : Ordering) : Bool × UInt8 := (atLeastTwo x y c, ordByte o)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean atLeastTwoOrd

/-- The claim of the joined module route with `atLeastTwoOrd` of the line route: the Clight
function of `atLeastTwoOrd` refines its body with the calls of its module closed. -/
example :
    EndToEnd.ModuleCallRefines atLeastTwoOrd.certified.program
      ([atLeastTwoOrd.certified.input,
          atLeastTwoOrd.certified.callee.CertiLean.Tactic.JoinPointTests.atLeastTwo.input,
          atLeastTwoOrd.certified.callee.CertiLean.Tactic.JoinPointTests.ordByte.input].map
        EndToEnd.Closing.Input.declaration)
      atLeastTwoOrd.certified.function atLeastTwoOrd.certified.declaration
      atLeastTwoOrd.certified.code :=
  atLeastTwoOrd.certified.refines

/-- Whether `x` is below `x &&& (if x == 0 then 1 else x)`, with an unused option `_o`: the
compiler moves the body into `belowMask._redArg` without `_o`, a body with a join point, which
`belowMask` calls, so the two are one module of the joined module route with `belowMask` of the
line route. -/
def belowMask (_o : Option UInt32) (x : USize) : Bool := x < (x &&& (if x == 0 then 1 else x))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean belowMask

/-- The claim of the joined module route for `belowMask`, whose member `belowMask._redArg` passes
the body check of the join route with call `let`s. -/
example :
    EndToEnd.ModuleCallRefines belowMask.certified.program
      ([belowMask.certified.input,
          belowMask.certified.callee.CertiLean.Tactic.JoinPointTests.belowMask._redArg.input].map
        EndToEnd.Closing.Input.declaration)
      belowMask.certified.function belowMask.certified.declaration belowMask.certified.code :=
  belowMask.certified.refines

/-- A Boolean negated `n` times: its body calls itself, which the call `let`s of the join route
do not take (`JoinCallStep.check` takes calls of other functions). -/
def flipN : Nat → Bool → Bool
  | 0, b => b
  | n + 1, b => flipN n (!b)

/-- `flipN` of a Boolean and the exclusive or of three: the body calls `flipN`, whose body is
neither of the join route with call `let`s nor certified on the line route (the body validator
leaves a hole in it), so the joined module route does not take the module, and the rejection of the
earlier routes ends with its reason. The counted route certifies both functions. -/
def flipXor (x y c : Bool) : Bool × Bool := (flipN 3 x, x ^^ (y ^^ c))

/--
error: certilean: S (selection): joinCalls: the body of CertiLean.Tactic.JoinPointTests.flipXor calls [CertiLean.Tactic.JoinPointTests.flipN], for which the call table of the join route with call `let`s has no target: its targets are the functions of `lean.h` with a header row (`Closing.Input.joinCallCheck`); the joined module route does not take the module: the witness value (hole) of the member CertiLean.Tactic.JoinPointTests.flipN has holes
-/
#guard_msgs (drop warning, all) in
certilean_before_passes flipXor

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean flipXor
example := (flipXor.certified.refines :
  EndToEnd.HeaderRouteModuleCallRefines
    { drops := true, closures := false, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ (asked := Contract.registry ++ Contract.NatArith.family.entries))

/-- `(q, p)` with `p = (x, y)` when `a` holds, where `q` is `p` or `(y, x)` by `b`, `c` and `d`,
else `((x, x), (y, y))`: the join point of `q` reads `p`, so the compiler declares it inside the
alternative of `a` after `p`. -/
def armPair (a b c d : Bool) (x y : UInt8) : (UInt8 × UInt8) × (UInt8 × UInt8) :=
  if a then
    let p := (x, y)
    let q := if b && c || d then p else (y, x)
    (q, p)
  else ((x, x), (y, y))

/--
error: certilean: S (selection): no fragment accepts the body of CertiLean.Tactic.JoinPointTests.armPair:
  return: the body starts with cases on a.1 : UInt8, not a return
  straightLine: cases on a.1 : UInt8 is not a let or a return
  casesLine: let _x.7 := box x.5 is not an erased value, a small natural literal or a scalar literal
  line: join point _jp.17 is not a let, a cases block, an inc, a dec, a scalar set, a return or unreachable
-/
#guard_msgs (drop warning, all) in
certilean_before_passes armPair

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean armPair

example := (armPair.certified.refines : EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _
  (asked := []))

-- The indexed name tests preserve every branch of the original readiness check.
#assert_axioms EndToEnd.Closing.Input.namesIndexed_eq EndToEnd.Closing.Input.localNamesIndexed_eq
  EndToEnd.Closing.Input.of_indexedNames

end CertiLean.Tactic.JoinPointTests
