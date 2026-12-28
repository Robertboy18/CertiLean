/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Persistent.Buffers
public import CertiLean.Tactic.Certify.CheckedTable.Persistent.Foreign
public import CertiLean.Tactic.Certify.Route.Externs

/-!
# Data operations with persistent blocks
-/
@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.AtBlocks.Preserved

open Lean CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (CallFamily ForeignAnswers ForeignOp RuntimeTable)
open CertiLean.Tactic.Certify

variable {gives : ForeignAnswers} {need : RouteConfig} {program : CheckedProgram}
  {runtime : Runtime.Interface} {ghost : MpzGhost} {initial : BlockAllocation}
  {code : Name → Value}
  {held : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}

/-- Read the payload of each supplied byte array without touching
any other object. -/
theorem bytes :
    RouteTable.CallsAt (.fixed .bytes) need program runtime ghost gives
      (Tie held need code (RouteStrings program) ghost initial) := by
  intro unit active ids P primitives ctx caller R closed
  cases on : need.bytes with
  | false =>
    exact .of_undefined fun op id fd named h => Bool.false_ne_true
      (on.symm.trans (active.enabled op id fd named h))
  | true =>
    exact ByteArrayCall.byteArrayCallsRefineAt (fun h => h.2.1.byteArrays on)
      (fun op _ _ _ _ => active.contracts.mono fun _ found => by
        cases List.mem_singleton.mp found
        exact ByteArrayCall.entry_mem op)
      (ByteArrayCall.defines_of_externals active.nodup active.defined) (fun _ _ _ _ _ => id) closed

/-- Carry all byte edits using the actual destination frame. Readers
and fresh allocation can also be used without a writable buffer. -/
theorem writes (facts : Preserved held) (framed : ghost.Framed) :
    RouteTable.CallsAt (.fixed .writes) need program runtime ghost gives
      (Tie held need code (RouteStrings program) ghost initial) := by
  intro unit active ids P primitives ctx caller R closed
  cases on : need.bytes && need.byteWrites with
  | true =>
    obtain ⟨reads, writes⟩ := Bool.and_eq_true_iff.mp on
    exact ByteWrite.callsEdit active.nodup active.defined (facts.byteEdit framed reads writes)
      active.contracts _ closed _ _
  | false =>
    refine ByteWrite.callsRefineAt (facts.emptyBuffer framed) active.nodup active.defined
      (active.contracts.mono ByteWrite.routeSubset) ?_ closed
    intro op id fd named member
    have enabled := active.enabled op id fd named member
    cases op with
    | read _ | getBang => exact fun _ _ _ h => h.2.1.byteArrays enabled
    | empty => trivial
    | push | copySlice => exact absurd (on.symm.trans enabled) Bool.false_ne_true

/-- Operations on numbers retain the ordinary arithmetic and release laws. -/
theorem numbers (facts : Preserved held) (framed : ghost.Framed) [ghost.headed.Route initial] :
    RouteTable.CallsAt (.fixed .numbers) need program runtime ghost.headed gives
      (Tie held need code (RouteStrings program) ghost.headed initial) := by
  intro unit active ids P primitives ctx caller R closed
  have keep := facts.step (need := need) (code := code) (strings := RouteStrings program)
    (initial := initial) (held := held) (ids := ids) framed.headed
  exact (facts.tableKeeps framed).numberCallsRefineAt keep.decrement keep.erase active.contains
    active.nodup active.defined active.scalar active.layer active.contracts closed

/-- String edits release and replace their inputs at the stronger tie. -/
theorem stringWrites (facts : Preserved held) (framed : ghost.Framed) :
    RouteTable.CallsAt (.fixed .stringWrites) need program runtime ghost gives
      (Tie held need code (RouteStrings program) ghost initial) := by
  intro unit active ids P primitives ctx caller R closed
  cases on : need.drops && need.arrays && need.stringWrites with
  | false =>
    exact .of_undefined fun op id fd named member =>
      Bool.false_ne_true (on.symm.trans (active.enabled op id fd named member))
  | true =>
    simp only [Bool.and_eq_true] at on
    obtain ⟨⟨drops, arrays⟩, writing⟩ := on
    exact Source.Model.StringWriteOp.callsRefineAt
      (fun op id fd named member =>
        facts.stringWrite framed drops arrays writing (active.used op rfl id fd named member))
      (EndToEnd.tableDefines .stringWrites Source.Model.StringWriteOp.callee
        active.nodup active.defined) active.contracts closed

/-- UTF-8 conversion, strings of characters and decimal formatting build
fresh objects while preserving all persistent blocks. -/
theorem conversions (facts : Preserved held) (framed : ghost.Framed) [ghost.headed.Route initial]
    (drops : need.drops = true) :
    RouteTable.CallsAt (.fixed .freshBytes) need program runtime ghost.headed gives
      (Tie held need code (RouteStrings program) ghost.headed initial) := by
  intro unit active ids P primitives ctx caller R closed
  have law := facts.toOnPersistent.laws
    (ForeignCalls.laws (need := need) (code := code) (strings := RouteStrings program)
      (base := initial) framed)
  refine FreshBytes.callsRefineAt (law.insert.keepsAllocation law.table.jump)
    (fun _ _ => law.accepts _) active.contracts ?_ closed
  intro op i f named member
  exact ⟨EndToEnd.tableDefines .freshBytes FreshBytes.callee active.nodup active.defined op i f named member,
    facts.freshBytes framed drops (active.enabled op i f named member)
      (fun eq => active.used op (by rw [eq]; rfl) i f named member)⟩

end CertiLean.CompCert.V318.Concrete.Runtime.AtBlocks.Preserved
