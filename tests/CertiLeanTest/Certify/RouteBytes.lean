/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.EndToEnd.Closing.Static.ByteArea
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Route.Externs

/-!
# Counted scalar array operations
-/

namespace CertiLeanTest.Certify.RouteBytes

open CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Tactic.Certify
open CertiLean.Source.Model

/-- The byte getter defaults to zero at the first index outside the array. -/
theorem pastEnd (s : CertiLean.Runtime.State) :
    ByteWriteOp.getBang.Step [.heap s.next, .tagged 1]
      (s.allocate (byteArrayObject [255])).1 (s.allocate (byteArrayObject [255])).1
      (.scalar (.uint8 0)) :=
  ⟨_, _, 1, 1, [255], 1, rfl, CertiLean.Runtime.State.allocate_lookup _ _, rfl,
    by decide, rfl, rfl⟩

/-- Allocation followed by an out-of-bounds read has a source run at every capacity. -/
theorem emptyRead (s : CertiLean.Runtime.State) (c : Nat) (small : c < bound) :
    ∃ t, ByteWriteOp.empty.Step [.tagged c] s t (.heap s.next) ∧
      ByteWriteOp.getBang.Step [.heap s.next, .tagged 0] t t (.scalar (.uint8 0)) :=
  ⟨_, ⟨c, small, rfl, rfl, rfl⟩,
    ⟨_, _, 0, c, [], 0, rfl, CertiLean.Runtime.State.allocate_lookup _ _, rfl,
      by decide, rfl, rfl⟩⟩

/-- info: #assert_axioms: checked 9, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms pastEnd emptyRead Contract.ByteWrite.empty Contract.ByteWrite.Buffer.special
  ByteArrayCall.scalar_routeKeeps FloatCall.callsRefineAt ByteWrite.keepsBuffer
  ByteWrite.emptyRun ByteWrite.callsRefineAt

open CertiLean.Tactic.Certify.ByteWrite in
/-- info: #assert_axioms: checked 6, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms AfterCopy.counts AfterCopy.move AfterCopy.reuse CopyRule.counted runAt callsWith

def headByte (b : ByteArray) (i : Nat) (x : List UInt8) : List UInt8 :=
  match x with
  | [] => []
  | _ :: ys => b.get! i :: ys

def headFloat (b : FloatArray) (i : Nat) (x : List Float) : List Float :=
  match x with
  | [] => []
  | y :: ys => if h : i < b.size then b[i] :: ys else y :: ys

def reserve (n : Nat) (x : List ByteArray) : List ByteArray :=
  match x with
  | [] => []
  | _ :: ys => ByteArray.emptyWithCapacity n :: ys

open CertiLean.EndToEnd

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean headByte

example := (headByte.certified.refines : HeaderRouteModuleCallRefines
  { drops := true, closures := false, tags := true, scalars := false, arrays := false, bytes := true }
  _ _ _ _ _ true)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean headFloat

example := (headFloat.certified.refines : HeaderRouteModuleCallRefines
  { drops := true, closures := false, tags := true, scalars := false, arrays := false, floats := true }
  _ _ _ _ _ true)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean reserve

example := (reserve.certified.refines : HeaderRouteModuleCallRefines
  { drops := true, closures := false, tags := true, scalars := false, arrays := false }
  _ _ _ _ _ true)

/-- The destination can also be the borrowed source. The source step checks
that the decrement preserves the borrow when the copy is active. -/
def sliceInto (src dst : ByteArray) (i j n : Nat) (precise : Bool)
    (guard : List Nat) : ByteArray :=
  match guard with
  | [] => dst
  | _ :: _ => src.copySlice i dst j n precise

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option certified.callerHeaps true in
certilean sliceInto

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sliceInto.certified.refines_graph

example := (sliceInto.certified.refines : HeaderRouteModuleCallRefines
  { drops := true, closures := false, tags := true, scalars := false, arrays := false,
    bytes := true, byteWrites := true }
  _ _ _ _ _ true)

/-- info: #assert_axioms: checked 15, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms RouteTie.of_objects byteSpace_reads byteOwner_reads ByteWrite.encoded_ne_zero
  ByteWrite.EditFrame.afterCopy ByteWrite.EditFrame.route ByteWrite.layout ByteWrite.routeRule
  ByteWrite.runEdit ByteWrite.callsEdit ByteWrite.routeSubset ByteWrite.freshBuffer
  ByteWrite.EditFrame.reuse ByteWrite.EditFrame.move CertiLean.EndToEnd.StaticWorld.writerTie

end CertiLeanTest.Certify.RouteBytes
