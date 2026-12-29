/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision
import Std.Http.Protocol.H1

/-!
# Object `cases` on a field of a parameter, through the shaped route

The Lean 4.35 compiler emits `firstEmpty` as `let x := proj[0] p` followed by an object `cases`
on `x`, and `nestedEmpty` as two projections followed by a `cases` on the second. The discriminant
is no parameter, so the shaped route takes them with a claim context (`Shaped.fieldPath?`): the
parameter claims the constructor shape of the discriminant at the path of fields, and
`certilean` states `FieldShapedCallRefines` (compiler IR → C refinement, with the premises
`ParametersShaped` and `ParametersClaimed` at the entry). `readerClosed` and
`machineReaderClosed` are copies of `Std.Http.Protocol.H1.Reader.isClosed` and
`Std.Http.Protocol.H1.Machine.isReaderClosed`, with the same IR: a byte parameter, the direction,
that the body does not read, then a `cases` with a default alternative on the state of a reader, a
field of the parameter and a field of a field of it. That state type had eight constructors in
Lean 4.35 and has seven in Lean 4.37.
`writerClosed` is a copy of `Std.Http.Protocol.H1.Writer.isClosed` (the state is field `2`),
`machineWriterClosed` one of the private `Machine.isWriterClosed` (field `2` of field `1`), and
`machineFailed` copies the current `Std.Http.Protocol.H1.Machine.failed`, inspecting its
`error` field. Lean 4.37 removed `Reader.State.failed` and `Reader.hasFailed`, so the earlier
`readerFailed` copy is removed from this test. Current `setFailure` closes the reader and records
the machine error. The new copied query must pass the same explicit field-claim checks below;
its current emitted shape must be checked in the replay. `closedOr` reads its scalar parameter.
`awaitingContinue` has the body of
`Std.Http.Protocol.H1.Machine.isReaderAwaitingContinue`: the `cases` on the state of the reader
of the machine is in an arm of a `cases` on the direction, a byte that the emitter tests with an
`if`; `emptyWhen` has such a `cases` on a parameter. `firstHeadUInt32` reads a field in an arm of
its `cases` on a field and unboxes it, certified. `firstHead` returns the field it reads with a
nonpersistent `inc`: the shaped route rejects it, and the counted route of the last passes
(`Tactic.Certify.CountedRoute`) certifies it. `pickEmpty` has an object `cases` in both arms of a
`cases` on a byte. The counted route certifies both arms.

The compiler-shape observations are from Lean 4.35. The Lean 4.37 tests below check
the current recordings; `machineFailed` is a new case for 4.37.

The examples at the end are instances of the claims: a heap object whose field `0` is
`lean_box(0)` meets the claim of a constructor shape at the path `[0]`.
-/

namespace CertiLeanTest.Certify.FieldCases

open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap

/-- Whether the first component of a pair is the empty list: a `cases` on a projection. -/
def firstEmpty (p : List UInt32 × UInt32) : Bool :=
  match p.1 with
  | [] => true
  | _ => false

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean firstEmpty

/-- The claim of `firstEmpty` is `FieldShapedCallRefines`. -/
example := (firstEmpty.certified.refines : FieldShapedCallRefines _ _ _ _ _ _ _ _ _)
example := (firstEmpty.certified.typed : FieldTypedCallRefines _ _ _ _ _ _ _ _ _)

/-- Whether the first component of the first component of a pair is the empty list: a `cases` on
a field of a field. -/
def nestedEmpty (p : (List UInt32 × UInt32) × Nat) : Bool :=
  match p.1.1 with
  | [] => true
  | _ => false

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean nestedEmpty

open Std.Http.Protocol.H1 in
/-- Whether a reader is closed, a copy of `Std.Http.Protocol.H1.Reader.isClosed`. -/
@[inline] def readerClosed {dir : Direction} (reader : Reader dir) : Bool :=
  match reader.state with
  | .closed => true
  | _ => false

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean readerClosed

open Std.Http.Protocol.H1 in
/-- Whether the reader of a machine is closed, a copy of
`Std.Http.Protocol.H1.Machine.isReaderClosed`. -/
@[inline] def machineReaderClosed {dir : Direction} (machine : Machine dir) : Bool :=
  match machine.reader.state with
  | .closed => true
  | _ => false

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean machineReaderClosed

open Std.Http.Protocol.H1 in
/-- Whether a writer is closed, a copy of `Std.Http.Protocol.H1.Writer.isClosed`: the state is
field `2` of the writer. -/
@[inline] def writerClosed {dir : Direction} (writer : Writer dir) : Bool :=
  match writer.state with
  | .closed => true
  | _ => false

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean writerClosed

open Std.Http.Protocol.H1 in
/-- Whether the writer of a machine is closed, a copy of the private `Machine.isWriterClosed` of
`Std.Http.Protocol.H1`: field `2` of field `1` of the machine. -/
@[inline] def machineWriterClosed {dir : Direction} (machine : Machine dir) : Bool :=
  match machine.writer.state with
  | .closed => true
  | _ => false

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean machineWriterClosed

open Std.Http.Protocol.H1 in
/-- A copy of Lean 4.37 `Machine.failed`, replacing the removed `Reader.hasFailed` copy.
The old `Reader.State.failed` constructor no longer exists. -/
@[inline] def machineFailed {dir : Direction} (machine : Machine dir) : Bool :=
  machine.error.isSome

open Std.Http.Protocol.H1 in
/-- The copied current function has exactly the upstream source meaning. -/
example {dir : Direction} (machine : Machine dir) :
    machineFailed machine = Machine.failed machine := rfl

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean machineFailed

/-- Require both field-shaped and field-typed claims for the current failure query. -/
example := (machineFailed.certified.refines : FieldShapedCallRefines _ _ _ _ _ _ _ _ _)
example := (machineFailed.certified.typed : FieldTypedCallRefines _ _ _ _ _ _ _ _ _)

open Std.Http.Protocol.H1 in
/-- Whether a receiving reader is closed, else `flag`: a scalar parameter before the object one,
as the direction before the reader of `Std.Http.Protocol.H1.Reader.isClosed`. -/
def closedOr (flag : Bool) (reader : Reader .receiving) : Bool :=
  match reader.state with
  | .closed => true
  | _ => flag

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean closedOr

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms closedOr.certified.refines closedOr.certified.total

open Std.Http.Protocol.H1 in
/-- Whether the reader of a machine awaits a `100 Continue`, the body of
`Std.Http.Protocol.H1.Machine.isReaderAwaitingContinue`: a `cases` on the direction, a byte,
with a `cases` on the state of the reader of the machine in its first arm. -/
def awaitingContinue {dir : Direction} (machine : Machine dir) : Bool :=
  match dir, machine.reader.state with
  | .receiving, .«continue» _ => true
  | _, _ => false

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean awaitingContinue

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms awaitingContinue.certified.refines awaitingContinue.certified.total

/-- The claim of `awaitingContinue` is `FieldShapedCallRefines`. -/
example := (awaitingContinue.certified.refines : FieldShapedCallRefines _ _ _ _ _ _ _ _ _)
example := (awaitingContinue.certified.typed : FieldTypedCallRefines _ _ _ _ _ _ _ _ _)

/-- Whether `flag` holds and `p` is empty: an object `cases` on a parameter in an arm of a `cases`
on a byte, with the empty claim context. -/
def emptyWhen (flag : Bool) (p : List Nat) : Bool :=
  match flag with
  | true => match p with | [] => true | _ => false
  | false => false

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean emptyWhen

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms emptyWhen.certified.refines emptyWhen.certified.total

/-- The claim of `emptyWhen` is `FieldShapedCallRefines`. -/
example := (emptyWhen.certified.refines : FieldShapedCallRefines _ _ _ _ _ _ _ _ _)
example := (emptyWhen.certified.typed : FieldTypedCallRefines _ _ _ _ _ _ _ _ _)

/-- Whether `p` is empty when `flag` holds, else whether `q` is: an object `cases` in both arms of
a `cases` on a byte. -/
def pickEmpty (flag : Bool) (p q : List Nat) : Bool :=
  match flag with
  | true => match p with | [] => true | _ => false
  | false => match q with | [] => true | _ => false

/--
error: certilean: G (residual): callee: the body validator leaves 2 holes in the body of CertiLeanTest.Certify.FieldCases.pickEmpty (witness cases [hole, hole]): cases on q.3 : tobj; cases on p.2 : tobj; the residual CertiLeanTest.Certify.FieldCases.pickEmpty.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ pickEmpty.certified.holes → CalleeBodyReady pickEmpty.certified.input.programCertificate pickEmpty.certified.program (CertiLean.EndToEnd.dispatcher pickEmpty.certified.program) CertiLean.EndToEnd.dispatcherIds [pickEmpty.certified.declaration] (CertiLean.Source.Model.prims.withPartialApply (CertiLean.GlobalInfo.ofDecls [pickEmpty.certified.declaration])) pickEmpty.certified.input.functions (pickEmpty.certified.ready.callee pickEmpty.certified.program (CertiLean.EndToEnd.dispatcher pickEmpty.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
certilean_before_passes pickEmpty

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickEmpty

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms pickEmpty.certified.refines pickEmpty.certified.total
example := (pickEmpty.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines
    { drops := false, closures := false, tags := true, scalars := false, arrays := false }
    _ _ _ _ _ .none true (asked := []))

/-- The head of the first component of a pair of a list of `UInt32`s, or `0`: an arm reads a
field and unboxes it. -/
def firstHeadUInt32 (p : List UInt32 × Nat) : UInt32 :=
  match p.1 with
  | [] => 0
  | x :: _ => x

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean firstHeadUInt32

/-- The head of the first component of a pair, or `0`: an arm reads a field and returns it with a
nonpersistent `inc`. -/
def firstHead (p : List Nat × Nat) : Nat :=
  match p.1 with
  | [] => 0
  | x :: _ => x

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.FieldCases.firstHead (witness hole): let fst.2 := proj[0] p.1; the residual CertiLeanTest.Certify.FieldCases.firstHead.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ firstHead.certified.holes → CalleeBodyReady firstHead.certified.input.programCertificate firstHead.certified.program (CertiLean.EndToEnd.dispatcher firstHead.certified.program) CertiLean.EndToEnd.dispatcherIds [firstHead.certified.declaration] (CertiLean.Source.Model.prims.withPartialApply (CertiLean.GlobalInfo.ofDecls [firstHead.certified.declaration])) firstHead.certified.input.functions (firstHead.certified.ready.callee firstHead.certified.program (CertiLean.EndToEnd.dispatcher firstHead.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
certilean_before_passes firstHead

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean firstHead

example :=
  (firstHead.certified.refines : CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _
    (asked := []))

/-- The switches with literal arms also have source correctness, even
through two projections and an ignored direction parameter. -/
example := @firstEmpty.certified.total
example := @nestedEmpty.certified.total
example := @readerClosed.certified.total
example := @machineReaderClosed.certified.total
example := @writerClosed.certified.total
example := @machineWriterClosed.certified.total
example := @machineFailed.certified.total

/-- A heap whose object at address `0` is a constructor object with the fields `lean_box(0)` and
`lean_box(1)`. -/
def pairHeap (header : CertiLean.Runtime.Header) : CertiLean.Runtime.Heap := fun address =>
  if address = 0 then some ⟨header, .constructor [.tagged 0, .tagged 1] [] []⟩ else none

/-- Field `0` of the object at address `0` of `pairHeap` has every constructor shape: the address
meets the claim of that shape at the path `[0]`. -/
example (header : CertiLean.Runtime.Header) (layouts : List ConstructorLayout) :
    Claimed (pairHeap header) [([0], .constructor layouts)] (.heap 0) := by
  intro path shape member
  simp only [List.mem_singleton, Prod.mk.injEq] at member
  obtain ⟨rfl, rfl⟩ := member
  exact PathShaped.field (object := ⟨header, .constructor [.tagged 0, .tagged 1] [] []⟩) rfl rfl
    rfl (.constructorTagged layouts 0 (by decide))

end CertiLeanTest.Certify.FieldCases
