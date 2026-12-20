/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.ArrayPersistent.PushImage

/-! # Publishing the result of the copying branch of lean_array_push -/

namespace CertiLean.Tactic.Certify.ArrayCall.PersistentPush

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Claim
open Contract

/-- One persistent push with a publication slot. The contract is the separate copying
branch, included explicitly in the runtime. It extends the memory and the world, then the
actual count walk and release stores leave an image that can feed another such call. -/
theorem Image.publish {program : Clight.ProgramInput} {runtime : Runtime.Interface}
    {ghost : MpzGhost} (includes : ContractLayer.IncludesOf [arrayPushCopyEntry] runtime ghost)
    {w : BlockAllocation} {s : CertiLean.Runtime.State} {m : Memory.State}
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {a : SourceAddress} {cap : Nat} {vs : List SourceValue} {v : SourceValue} {x : Value}
    {slot cell : Block} {slotIdent cellIdent : Clight.Ident} (name : Lean.Name)
    (image : Image w s m a cap vs)
    (relation : AllocationStateRelation ids reserved w s m)
    (counts : CountsReady 0 w s m)
    (valid : ∀ b, reserved b → m.validBlock b)
    (globals : ∀ id b, (Global.ofProgram program).findSymbol id = some b → m.validBlock b)
    (all : ∀ a o, s.heap a = some o → o.header.references = .uncounted)
    (object : CertiLean.Runtime.Value.IsObject v) (live : s.Persistent v)
    (related : w.ValueRelation v x)
    (fits : arrayDataOffset + 8 * expandedCapacity cap < UInt64.size)
    (rs : reserved slot) (rc : reserved cell)
    (slotSymbol : (Global.ofProgram program).findSymbol slotIdent = some slot)
    (cellSymbol : (Global.ofProgram program).findSymbol cellIdent = some cell)
    (distinct : slot ≠ cell)
    (writeSlot : m.validAccess .int64 slot 0 .writable = true)
    (writeCell : m.validAccess .int32 cell 0 .writable = true)
    (writeLock : m.validAccess .int32 cell 4 .writable = true) :
    let target := Value.pointer m.nextBlock Offset.zero
    let final := marked s cap vs v
    ∃ n next stored walked published released,
      runtime.externalCall arrayPushCopyEntry.external [.pointer (w.embedding a) Offset.zero, x]
        m runtime.emptyTrace target n ∧
      w.Extends next ∧ m.PreservesExistingBlocks n ∧
      n.store .int64 slot 0 target = some stored ∧
      MarkPersistentMemoryRun program [target] stored [] walked ∧
      walked.store .int32 cell 0 (.int 1) = some published ∧
      published.store .int32 cell 4 (.int 0) = some released ∧
      released.load .int64 slot 0 = some target ∧
      AllocationStateRelation ids reserved next final released ∧ CountsReady 0 next final released ∧
      (∀ b o, final.heap b = some o → o.header.references = .uncounted) ∧
      (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => .heap s.next).Warm program
        reserved next released ∧
      Image next final released s.next (expandedCapacity cap) (vs ++ [v]) := by
  obtain ⟨n, next, call, ext, frame, mapped, start, result⟩ :=
    image.push relation counts valid all object related fits
  obtain ⟨stored, walked, published, released, store, walk, pub, release, read, finish, warm⟩ :=
    start.publishOffGlobals name result trivial (offGlobals all globals mapped) rs rc
      slotSymbol cellSymbol distinct
      (by rw [← (frame.agrees _ (valid _ rs)).validAccess]; exact writeSlot)
      (by rw [← (frame.agrees _ (valid _ rc)).validAccess]; exact writeCell)
      (by rw [← (frame.agrees _ (valid _ rc)).validAccess]; exact writeLock)
      (image.mark relation.sourceWellFormed object live)
  exact ⟨n, next, stored, walked, published, released,
    includes.call (.entry (List.mem_singleton_self _) rfl rfl call), ext, frame, store, walk, pub,
    release, read, finish.relation, finish.counts, markedAll all, warm,
    afterPublication start rs rc store walk pub release finish
      (markedChildren relation.sourceWellFormed.heapBelowNext image.children live)⟩

end CertiLean.Tactic.Certify.ArrayCall.PersistentPush
