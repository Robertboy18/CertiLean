/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Object `cases` whose arms read scalar fields, through the shaped route

The module imports only `Init`. The Lean 4.35 compiler emits `shouldFlatten` (the shape of
`Std.Format.shouldFlatten` and of `instBEqFlattenAllowability`) as a `cases` on an object whose
arm for `allow` reads the `Bool` field with a scalar field read (`sproj`), and `sizeOr` as a
`cases` whose arm for `sized` reads the `USize` field with a `size_t` field read (`uproj`). The
shaped route (`Tactic.Certify.Shaped`) takes a candidate whose arms start with such reads
(`Candidate.scalarReads`), evaluates it under `Config.lp64InlineClosure`, and certifies it at
compiler IR → C refinement (`ScalarShapedCallRefines`, with the premises `ParametersShaped`, `ParametersClaimed`
and `ScalarHeapReady` at the entry) by
`Closing.Input.scalarShapedCallRefines_of_validateScalarShaped`, one kernel evaluation of
`BodyModule.validateScalarShaped` on the witness of the body. The functions are examples: the
closing theorem and the validator hold for every body of this shape.

`ofAccuracy` (the shape of `Float.Model.UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy`)
reads the `Ordering` field in one arm and cases on it below the read: the witness nests
`objectTag`, `projection` and `shaped` in any order (`Shaped.fieldReadTree`). `toCode` (the
shape of `Std.Http.Status.toCode`) reads the scalar field of an object field, after the object
projection of that field (`objectProjection`). `portValue` (the shape of
`Std.Net.SocketAddress.port` after the compiler merges its arms) reads a scalar field of a
parameter with no object `cases`, and `endpointPort` reads the scalar field of an object field
of a parameter: the shape context of both claims nothing.

`someFlag` and `someByteOr` pass the read field to `someByte`, a function of the same module. Such a
body is certified on the module route by
`Closing.Input.scalarShapedModuleCallRefines_of_validateScalarShaped`, whose premise is a ready
callee for every member of the module (the members are certified first), and whose claim is
`ScalarShapedCallRefines` at the program of the members.

The derived `instDecidableEqPortField.decEq` (the shape of the derived equality of
`Std.Http.URI.Port`) cases on its second parameter in the arms of the `cases` on the first, for
which the shape context claims all the constructors of the type (`Shaped.Candidate.others`), and
compares the two `UInt16` fields with the extern call `UInt16.decEq`, a function of `lean.h` with
a header row: it is certified with a call table over the links of the C file
(`Closing.Input.scalarShapedCallRefines_of_validateScalarShaped_linked`). The derived
`instBEqFlatten.beq` cases on the `Bool` it reads, a byte that the C code tests with an `if`
(`ScalarShapedWitness.scalarCases`, `ScalarShapedReadyWith.scalarIf`), and reads the field of the
first parameter in the arms. `choose` cases on a `Bool` field of a parameter with no object
`cases`, and `modeCode` on an enumeration field with four constructors, a byte that the C code
tests with a `switch` (`ScalarShapedReadyWith.scalarSwitch`).

`noMoreUserData` cases on an object field of its parameter and reads a scalar field of the
parameter in the default arm; `targetFits` switches on a byte field and cases on the object field
in every arm. The validator accepts the object projection of a parameter field when the claim
context claims that field at the shape of the projected local (`projectionClaimed`), and the
entry premise `ParametersClaimed` states that the arguments carry these claims.

`pairEmpty` passes projected fields of its parameter to `listEmpty`, a function of the module whose
object `cases` is on its parameter, which `BodyModule.validate` rejects. The module route certifies
the body of `listEmpty` with the shaped validator at the list shape of its parameter in the
signature of the module (`Closing.Input.LineCalleeReady.shapedCallee`), the claim context of
`pairEmpty` claims the list shape at both list fields of its parameter, and the shape checker
accepts the calls (`codeClaimShapeOk`, `checkModule`;
`Closing.Input.scalarShapedModuleCallRefines_of_members`). `pairOther` passes its own list
parameter to `listEmpty`: the shape context claims all the constructors of `List` for that
parameter (`Shaped.memberClaims`, `ParametersShaped` at the entry), and it is certified the same
way. A call of `listEmpty` on the result of another call stays rejected
(`CertiLeanTest.Certify.MemberArguments`).

`flagsHold` passes an object field of its parameter, after a scalar field read, to `allFlags`, a
function of the module that calls itself in tail position, which the emitter lowers to a jump to the
start of its function. The body of `allFlags` is certified by the shaped validator with self tail
calls (`BodyModule.validateShapedWith true`), its located body holds on shaped entries
(`SelfTailCallee.shapedModuleBody_of_ready`), the shape context claims the tree shape of `allFlags`
for the field and the claim context claims it at the field's path from the parameter, and
`flagsHold` is certified by `Closing.Input.scalarShapedModuleCallRefines_of_bodies_linked` over the
bodies of `Closing.Input.bodiesRefineShaped_of_tails_linked` (`ScalarShapedCallRefines`, claim level
1). It is an example: the theorem holds for every body with field reads over shaped members with
self tail calls. `zeroWhenOn` passes an object field, after a scalar field read, to `wordsZero`,
whose call of itself is not in tail position and whose body compares the head with `==` of `UInt32`,
a function of `lean.h` with a header row: the module is linked with the header targets of the C
file, and `zeroWhenOn` is certified by
`Closing.Input.scalarShapedModuleCallRefines_of_members_linked`. `lastWhenOn` passes an object
field, after a scalar field read, with the natural literal `0` to `lastOr`, which increments the
head that it passes on, a nonpersistent increment, which a shaped member may not have. `lastOr` is
a counted member with self tail calls (`Shaped.countedCandidate?`), certified at `counted = true`
(`CountedShapedCallRefines`, a member claim by `CountedShapedCallRefines.memberCallRefines`), and
`lastWhenOn` is certified by `Closing.Input.scalarShapedCallRefinesWith_of_memberCalls` at
`counted = true` (`ScalarShapedCallRefinesWith … true`, with the counts at the caller). It is an
example: the theorem holds for every body with field reads whose calls are tail calls of one
counted member. `lastWhenOnLarge` passes the literal `2 ^ 32`, which the natural literal let
(`BodyProfile.checkNaturalLiteralLet`, below `UInt32.size`) does not take: this route rejects it.
The counted route certifies it, in the program of the C file and `lean_uint64_to_nat`, which the
literal calls.
-/

namespace CertiLeanTest.Certify.ScalarReads

open CertiLean.CompCert.V318.Concrete.Runtime

/-- Whether a group may be flattened, with a scalar field in one constructor and an object field
in the other. -/
inductive Allow where
  | allow (fits : Bool)
  | disallow (reason : Nat)

/-- The flag of `allow`, else `false`: a `cases` whose first arm reads a scalar field. -/
def shouldFlatten : Allow → Bool
  | .allow fits => fits
  | .disallow _ => false

/-- A size or a name. -/
inductive Sized where
  | sized (n : USize)
  | other (name : String)

/-- The size of `sized`, else `0`: a `cases` whose first arm reads a `size_t` field. -/
def sizeOr : Sized → USize
  | .sized n => n
  | .other _ => 0

/-- A port number with a name. -/
structure Port where
  value : UInt16
  name : String

/-- The number of a port: a scalar field read without a `cases`. -/
def portValue (p : Port) : UInt16 := p.value

/-- A port with a host name. -/
structure Endpoint where
  host : String
  port : Port

/-- The number of the port of an endpoint: an object projection, then a scalar field read. -/
def endpointPort (e : Endpoint) : UInt16 := e.port.value

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean shouldFlatten
#assert_axioms shouldFlatten.certified.refines shouldFlatten.certified.total
example := (shouldFlatten.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)
example := (shouldFlatten.certified.typed : ScalarTypedCallRefinesWith _ _ _ _ _ _ _ _ _ _ _)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean sizeOr
example := (sizeOr.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)
example := (sizeOr.certified.typed : ScalarTypedCallRefinesWith _ _ _ _ _ _ _ _ _ _ _)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean portValue
#assert_axioms portValue.certified.refines portValue.certified.total
example := (portValue.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)
example := (portValue.certified.typed : ScalarTypedCallRefinesWith _ _ _ _ _ _ _ _ _ _ _)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean endpointPort
#assert_axioms endpointPort.certified.refines endpointPort.certified.total
example := (endpointPort.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)
example := (endpointPort.certified.typed : ScalarTypedCallRefinesWith _ _ _ _ _ _ _ _ _ _ _)

/-- How a rounded value relates to the exact one, with the comparison as a scalar field. -/
inductive Accuracy where
  | exact
  | inexact (order : Ordering)

/-- A mantissa with its round and sticky bits. -/
structure Rounded where
  mantissa : Nat
  roundBit : Bool
  stickyBit : Bool

/-- The rounded mantissa of an accuracy (the shape of
`Float.Model.UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy`): a `cases` whose `inexact`
arm reads the `Ordering` field and cases on it. -/
def ofAccuracy (mantissa : Nat) (accuracy : Accuracy) : Rounded :=
  match accuracy with
  | .exact => ⟨mantissa, false, false⟩
  | .inexact .lt => ⟨mantissa, false, true⟩
  | .inexact .eq => ⟨mantissa, true, false⟩
  | .inexact .gt => ⟨mantissa, true, true⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ofAccuracy
example := (ofAccuracy.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)
example := (ofAccuracy.certified.typed : ScalarTypedCallRefinesWith _ _ _ _ _ _ _ _ _ _ _)

/-- A port that is omitted, empty or a number (the shape of `Std.Http.URI.Port`). -/
inductive PortField where
  | omitted
  | empty
  | value (port : UInt16)
deriving DecidableEq

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instDecidableEqPortField.decEq

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms instDecidableEqPortField.decEq.certified.refines instDecidableEqPortField.decEq.certified.total
example := (instDecidableEqPortField.decEq.certified.refines :
  ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)
noncomputable example := @instDecidableEqPortField.decEq.certified.links

/-- A named status or a custom one (the shape of `Std.Http.Status`). -/
structure Custom where
  code : UInt16
  reason : String

/-- A named status or a custom one. -/
inductive Status where
  | ok
  | notFound
  | other (custom : Custom)

/-- The code of a status (the shape of `Std.Http.Status.toCode`): the `other` arm reads the scalar
field of an object field, below the projection of that field. -/
def toCode : Status → UInt16
  | .ok => 200
  | .notFound => 404
  | .other custom => custom.code

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean toCode
example := (toCode.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)
example := (toCode.certified.typed : ScalarTypedCallRefinesWith _ _ _ _ _ _ _ _ _ _ _)

/-- `some` on a byte, a constructor application on a scalar parameter. -/
@[noinline]
def someByte (b : UInt8) : Option UInt8 := some b

/-- A flag byte with a name. -/
structure Flagged where
  name : String
  flag : UInt8

/-- `someByte` of the flag (the shape of `Nat.Internal.Linear.PolyCnstr.isValid`): a scalar field
read of a parameter, then a call of another definition of the C file. -/
def someFlag (f : Flagged) : Option UInt8 := someByte f.flag

/-- A byte or a name. -/
inductive ByteOr where
  | byte (b : UInt8)
  | name (s : String)

/-- `someByte` of the byte, else `none`: an arm of an object `cases` reads the scalar field and
calls another definition of the C file. -/
def someByteOr : ByteOr → Option UInt8
  | .byte b => someByte b
  | .name _ => none

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean someFlag
example := (someFlag.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)
example := (someFlag.certified.typed : ScalarTypedCallRefinesWith _ _ _ _ _ _ _ _ _ _ _)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean someByteOr
example := (someByteOr.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)
example := (someByteOr.certified.typed : ScalarTypedCallRefinesWith _ _ _ _ _ _ _ _ _ _ _)

/-- Whether a group may be flattened (the shape of `Std.Format.FlattenAllowability`), with the
derived equality `instBEqFlatten.beq`: below the read of the `Bool` field of its second parameter,
a `cases` on the byte read has arms that read the field of the first (`scalarIf`). -/
inductive Flatten where
  | notAllowed
  | allowed (hard : Bool)
deriving BEq

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instBEqFlatten.beq

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms instBEqFlatten.beq.certified.refines instBEqFlatten.beq.certified.total
example := (instBEqFlatten.beq.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)
example := (instBEqFlatten.beq.certified.typed : ScalarTypedCallRefinesWith _ _ _ _ _ _ _ _ _ _ _)

/-- A choice between two bytes. -/
structure Choice where
  name : String
  pick : Bool
  yes : UInt8
  no : UInt8

/-- The byte that a choice picks: a `cases` on a `Bool` field read of a parameter, with field reads
in the arms (`scalarIf`). -/
def choose (c : Choice) : UInt8 := bif c.pick then c.yes else c.no

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean choose
example := (choose.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)
example := (choose.certified.typed : ScalarTypedCallRefinesWith _ _ _ _ _ _ _ _ _ _ _)

/-- A mode with four constructors, a byte. -/
inductive Mode where
  | read
  | write
  | append
  | create

/-- A file with its mode. -/
structure Opened where
  path : String
  mode : Mode

/-- The code of the mode of a file: a `cases` on an enumeration field read of a parameter, which
the C code tests with a `switch` (`scalarSwitch`). -/
def modeCode (o : Opened) : UInt8 :=
  match o.mode with
  | .read => 1
  | .write => 2
  | .append => 4
  | .create => 8

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean modeCode
#assert_axioms modeCode.certified.refines modeCode.certified.total
example := (modeCode.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)
example := (modeCode.certified.typed : ScalarTypedCallRefinesWith _ _ _ _ _ _ _ _ _ _ _)

/-- The state of a writer, with one constructor that has a field. -/
inductive WriterState where
  | idle
  | closed
  | complete
  | busy (n : Nat)

/-- A writer with its state and a flag. -/
structure Writer where
  input : Nat
  output : Nat
  state : WriterState
  closedBody : Bool

/-- Whether a writer takes no more data (the shape of `Std.Http.Protocol.H1.Writer.noMoreUserData`):
a `cases` on an object field of a parameter, whose default arm reads a scalar field of the same
parameter. The shape context claims the constructors of `WriterState` at the projected field,
and the claim context claims that field of the parameter. -/
def noMoreUserData (w : Writer) : Bool :=
  match w.state with
  | .closed => true
  | .complete => true
  | _ => w.closedBody

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean noMoreUserData

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms noMoreUserData.certified.refines noMoreUserData.certified.total
example := (noMoreUserData.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)
example := (noMoreUserData.certified.typed : ScalarTypedCallRefinesWith _ _ _ _ _ _ _ _ _ _ _)

/-- A request method, a byte. -/
inductive Method where
  | get
  | connect
  | options
  | post

/-- A request target. -/
inductive Target where
  | origin (s : Nat)
  | authority (s : Nat)
  | asterisk

/-- A request. -/
structure Request where
  target : Target
  version : Nat
  method : Method

/-- Whether the target fits the method (the shape of
`Std.Http.Protocol.H1.isValidRequestTargetForMethod`): a byte `switch` on a scalar field of a
parameter, each of whose arms projects the same object field and cases on it. -/
def targetFits (r : Request) : Bool :=
  match r.method, r.target with
  | .connect, .authority _ => true
  | .connect, _ => false
  | .options, .asterisk => true
  | .options, .authority _ => false
  | .options, _ => true
  | _, .authority _ => false
  | _, .asterisk => false
  | _, _ => true

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean targetFits

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms targetFits.certified.refines targetFits.certified.total
example := (targetFits.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)
example := (targetFits.certified.typed : ScalarTypedCallRefinesWith _ _ _ _ _ _ _ _ _ _ _)

/-- Whether a list is empty, a function of the module. -/
def listEmpty (p : List Nat) : Bool :=
  match p with
  | [] => true
  | _ => false

/-- A pair of lists with a flag. -/
structure Pair where
  both : Bool
  left : List Nat
  right : List Nat

/-- Calls a function of the module, whose object `cases` is on its parameter, on object fields of
a parameter after a scalar field read: certified over the shaped member `listEmpty`. -/
def pairEmpty (c : Pair) : Bool :=
  if c.both then listEmpty c.left && listEmpty c.right else listEmpty c.left

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pairEmpty
example := (pairEmpty.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)
example := (pairEmpty.certified.typed : ScalarTypedCallRefinesWith _ _ _ _ _ _ _ _ _ _ _)

/-- Calls the same function on a list parameter after a scalar field read of the other parameter:
the shape context claims all the constructors of `List` for the list parameter. -/
def pairOther (c : Pair) (xs : List Nat) : Bool :=
  if c.both then listEmpty xs else false

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pairOther
example := (pairOther.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)
example := (pairOther.certified.typed : ScalarTypedCallRefinesWith _ _ _ _ _ _ _ _ _ _ _)

/-- Whether every flag of a list holds: an object `cases` on the parameter, the test of the head,
and a tail call of itself on the tail. -/
def allFlags : List Bool → Bool
  | [] => true
  | b :: bs => b && allFlags bs

/-- A list of flags with a switch. -/
structure Switched where
  on : Bool
  flags : List Bool

/-- Whether the flags of a switched-on list all hold: a scalar field read, then a call of the self
tail recursive `allFlags` on an object field of the parameter. -/
def flagsHold (s : Switched) : Bool := if s.on then allFlags s.flags else true

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean flagsHold
example := (flagsHold.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)
example := (flagsHold.certified.typed : ScalarTypedCallRefinesWith _ _ _ _ _ _ _ _ _ _ _)

/-- Whether every element of a list is zero: an object `cases` on the parameter, and a call of
itself on the tail, whose result the body tests before the head with `==` of `UInt32`. -/
def wordsZero : List UInt32 → Bool
  | [] => true
  | x :: xs => wordsZero xs && x == 0

/-- A list of words with a switch. -/
structure SwitchedWords where
  on : Bool
  words : List UInt32

/-- Whether the words of a switched-on list are all zero: a scalar field read, then a call of
`wordsZero` on an object field of the parameter. -/
def zeroWhenOn (s : SwitchedWords) : Bool := if s.on then wordsZero s.words else true

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean zeroWhenOn
example := (zeroWhenOn.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)
example := (zeroWhenOn.certified.typed : ScalarTypedCallRefinesWith _ _ _ _ _ _ _ _ _ _ _)

/-- The last element of a list, or `d` for the empty list: a call of itself on the tail with the
head. -/
def lastOr : List Nat → Nat → Nat
  | [], d => d
  | x :: xs, _ => lastOr xs x

/-- A list of numbers with a switch. -/
structure SwitchedValues where
  on : Bool
  values : List Nat

/-- The last value of a switched-on list, else `0`: a scalar field read, then a call of `lastOr`
on an object field of the parameter. -/
def lastWhenOn (s : SwitchedValues) : Nat := if s.on then lastOr s.values 0 else 0

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean lastWhenOn
example := (lastWhenOn.certified.refines : ScalarShapedCallRefinesWith _ _ _ _ _ _ _ _ _ _ _)
example := (lastWhenOn.certified.typed : ScalarTypedCallRefinesWith _ _ _ _ _ _ _ _ _ _ _)

/-- The last value of a switched-on list, else `2 ^ 32`: the literal passed to `lastOr` is not
below `UInt32.size`, so its let node is outside the counted scalar route. The counted route takes
it. -/
def lastWhenOnLarge (s : SwitchedValues) : Nat :=
  if s.on then lastOr s.values 4294967296 else 0

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.ScalarReads.lastWhenOnLarge (witness hole, without node checks): let on.7 := sproj[1, 0] s.6; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certilean_before_passes lastWhenOnLarge

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean lastWhenOnLarge
example := (lastWhenOnLarge.certified.refines : CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _
  (asked := []))

end CertiLeanTest.Certify.ScalarReads
