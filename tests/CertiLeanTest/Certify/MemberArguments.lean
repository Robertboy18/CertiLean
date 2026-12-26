/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Parameters passed to members of the module whose object `cases` is on their parameter

The module imports only `Init`. `Status.isOk` cases on its parameter, of an inductive type with a
constructor that has an object field, so the `cases` is on an object, which `BodyModule.validate`
rejects; on the module route the shaped validator certifies it at the shape context of its
parameter in the signature of the module (a shaped member,
`Closing.Input.LineCalleeReady.shapedCallee`). `Status.bothOk` and `Status.okOr` have no object
`cases` and pass their parameters to `Status.isOk`: the shape context claims all the constructors
of `Status` for those parameters (`Shaped.memberClaims`), the shape checker accepts the calls
(`codeShapeOk`, `checkModule`), and they are certified by
`Closing.Input.shapedModuleCallRefines_of_members` (`ShapedModuleCallRefines`, compiler IR → C refinement) on
the witness `body w` of the search (`Shaped.bodyWitness`). The functions are examples: the closing
theorem and the checkers hold for every body of this shape.

`Status.isMissing` compares the result of `Status.toByte` with `==`, a function of `lean.h` with a
header row: the module is linked with the header targets of the C file, and it is certified by
`Closing.Input.shapedModuleCallRefines_of_members_linked`. `Status.bothByte` has no call of
`lean.h` of its own: it passes its parameters to `Status.hasByte`, whose arms compare a byte with
`==` of `UInt8`. The members may call the header targets of the C file too (`Shaped.moduleTargets`
adds them to the call targets of the members when the bodies leave holes without them), and
`Status.bothByte` is certified by the same linked closing theorem.

Each of the four also has the typed claim `f.certified.typed` (`TypedModuleCallRefines`): its
premise is that the arguments of the `Status` parameters are values of constructors of `Status`
(`ParametersRepresent` at the layouts of all three constructors), in place of the parameter
shapes; `ShapedModuleCallRefines.typed` proves it from the shaped claim, since the shapes claim
all the constructors (`TypeContext.Covers`, which the kernel evaluates).

`Status.nextMissing` passes the result of a call of `Status.next` to `Status.toByte`.
The shaped route has no shape for this result. The counted route certifies the two calls.
`tailEmpty` passes the result of `dropHead`, whose body calls a function of another module, to
`listEmpty`: the module route then has no call targets (`Shaped.moduleTargets`).
`Tagged.byteIsEither` passes its parameter to `Tagged.byteIs`, which reads the scalar field of a
constructor. A member of the module route reads no fields (`Shaped.memberShape?`), so it is
certified on the wrapper route in the place of its callee (`Wrapper.topCallsCandidate?`): the
leaf `Tagged.byteIs` with field reads, and the body with all the constructors of `Tagged` claimed
for the parameter it passes (`ScalarShapedCallRefines`).
-/

namespace CertiLeanTest.Certify.MemberArguments

open CertiLean.CompCert.V318.Concrete.Runtime

/-- A status with a payload. -/
inductive Status where
  | ok
  | missing
  | other (code : Nat)

/-- Whether a status is `ok`: an object `cases` on the parameter. -/
def Status.isOk : Status → Bool
  | .ok => true
  | _ => false

/-- Whether two statuses are `ok`: passes both parameters to `Status.isOk`, the second in an arm of
the `cases` on the result of the first call. -/
def Status.bothOk (s t : Status) : Bool := s.isOk && t.isOk

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Status.bothOk
example := (Status.bothOk.certified.refines : ShapedModuleCallRefines _ _ _ _ _ _ _ _ _)
example := (Status.bothOk.certified.typed : TypedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- Whether a flag holds or a status is `ok`: passes the parameter to `Status.isOk` in an arm of
the `cases` on the flag. -/
def Status.okOr (s : Status) (b : Bool) : Bool := b || s.isOk

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Status.okOr
example := (Status.okOr.certified.refines : ShapedModuleCallRefines _ _ _ _ _ _ _ _ _)
example := (Status.okOr.certified.typed : TypedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- The byte of a status: an object `cases` on the parameter. -/
def Status.toByte : Status → UInt8
  | .ok => 0
  | .missing => 4
  | .other _ => 9

/-- Whether a status is `missing`, through its byte: compares with `==` of `UInt8`. -/
def Status.isMissing (s : Status) : Bool := s.toByte == 4

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Status.isMissing

example := (Status.isMissing.certified.refines : ShapedModuleCallRefines _ _ _ _ _ _ _ _ _)
example := (Status.isMissing.certified.typed : TypedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- Whether a byte is the byte of a status: an object `cases` on the parameter whose arms compare
with `==` of `UInt8`. -/
def Status.hasByte (s : Status) (b : UInt8) : Bool :=
  match s with
  | .ok => b == 0
  | .missing => b == 4
  | .other _ => false

/-- Whether a byte is the byte of both statuses: passes the parameters to `Status.hasByte`. -/
def Status.bothByte (s t : Status) (b : UInt8) : Bool := s.hasByte b && t.hasByte b

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Status.bothByte

example := (Status.bothByte.certified.refines : ShapedModuleCallRefines _ _ _ _ _ _ _ _ _)
example := (Status.bothByte.certified.typed : TypedModuleCallRefines _ _ _ _ _ _ _ _ _)

/-- The next status: an object `cases` on the parameter whose arms return constructors without
fields. -/
@[noinline]
def Status.next : Status → Status
  | .ok => .missing
  | .missing => .ok
  | .other _ => .ok

/-- Whether the next status is `missing`: passes the result of a call of `Status.next` to
`Status.toByte`. -/
def Status.nextMissing (s : Status) : Bool := s.next.toByte == 4

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.MemberArguments.Status.nextMissing (witness hole): let _x.9 := CertiLeanTest.Certify.MemberArguments.Status.next s.8; the residual CertiLeanTest.Certify.MemberArguments.Status.nextMissing.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ Status.nextMissing.certified.holes → CalleeBodyReady Status.nextMissing.certified.input.programCertificate Status.nextMissing.certified.program (CertiLean.EndToEnd.dispatcher Status.nextMissing.certified.program) CertiLean.EndToEnd.dispatcherIds [Status.nextMissing.certified.declaration] (CertiLean.Source.Model.prims.withPartialApply (CertiLean.GlobalInfo.ofDecls [Status.nextMissing.certified.declaration])) (Status.nextMissing.certified.input.linkedFunctions Status.nextMissing.certified.links) (Status.nextMissing.certified.ready.callee Status.nextMissing.certified.program (CertiLean.EndToEnd.dispatcher Status.nextMissing.certified.program)) hole
-/
#guard_msgs (drop warning, error) in
certilean_before_passes Status.nextMissing

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Status.nextMissing
example := (Status.nextMissing.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines
    { drops := true, closures := false, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ .none true (asked := []))

/-- Whether a list is empty: an object `cases` on the parameter. -/
def listEmpty (xs : List Nat) : Bool :=
  match xs with
  | [] => true
  | _ => false

/-- The list without its first element. -/
@[noinline]
def dropHead (xs : List Nat) : List Nat := xs.drop 1

/-- Whether a list has at most one element: passes the result of a call to `listEmpty`. -/
def tailEmpty (xs : List Nat) : Bool := listEmpty (dropHead xs)

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.MemberArguments.tailEmpty (witness hole, without node checks): let _x.8 := CertiLeanTest.Certify.MemberArguments.dropHead xs.7; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, error) in
certilean tailEmpty

/-- A tag with a byte field. -/
inductive Tagged where
  | empty
  | byte (b : UInt8) (rest : Nat)

/-- Whether the byte of a tag is `b`: an object `cases` on the parameter whose arm reads the scalar
field. -/
def Tagged.byteIs (t : Tagged) (b : UInt8) : Bool :=
  match t with
  | .byte c _ => c == b
  | .empty => false

/-- Whether the byte of a tag is `b` or `c`: passes the parameter to `Tagged.byteIs`. -/
def Tagged.byteIsEither (t : Tagged) (b c : UInt8) : Bool := t.byteIs b || t.byteIs c

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Tagged.byteIsEither

example := (Tagged.byteIsEither.certified.refines : ScalarShapedCallRefines _ _ _ _ _ _ _ _ _ _)

end CertiLeanTest.Certify.MemberArguments
