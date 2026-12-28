/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Scalar.PushFrame
public import CertiLean.Tactic.Certify.Route.Tie
public import CertiLean.Contract.Byte.Area

/-!
# Array storage across reference count changes

Separate immutable capacity information from the permissions needed by an
owner. Only a counted object needs a writable payload or a malloc prefix.
The length stored in that prefix counts bytes, including for a float array.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ScalarPush

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Runtime (HeapObject State Payload)
open CertiLean.Source.Model (ScalarKind)
open CertiLean.Source.Claim (arrayDataOffset)
open Contract.ScalarArray

variable {k : ScalarKind} {a later : BlockAllocation} {s t : State} {m out : Memory.State}

/-- Test the array width before interpreting the capacity. -/
def Part (k : ScalarKind) (part : Memory.State → Block → Nat → Prop)
    (p : Payload) (m : Memory.State) (b : Block) : Prop :=
  ∀ n c data, p = .scalarArray k.width n c data → part m b c

/-- The header fields needed even for an immutable buffer. -/
structure Layout (k : ScalarKind) (m : Memory.State) (b : Block) (c : Nat) : Prop where
  tag : ∃ bytes, m.load .int32 b 4 = some (.int (setHeaderTagOther (sizeFieldCarrier bytes)
    (CertiLean.Runtime.SpecialTag.encode .scalarArray) k.width))
  capacity : m.load .int64 b 16 = some (.long (UInt64.ofNat c))
  fits : arrayDataOffset + k.offset c < UInt64.size

/-- A count store misses the width, tag and capacity. -/
theorem layoutReads (k : ScalarKind) : PayloadReads (Part k (Layout k)) where
  agrees := by
    intro _ _ _ _ held same n c xs eq
    obtain ⟨⟨size, tag⟩, cap, fits⟩ := held n c xs eq
    exact ⟨⟨size, (same.load _ _).symm.trans tag⟩, (same.load _ _).symm.trans cap, fits⟩
  count := by
    intro _ _ _ _ _ held store n c xs eq
    obtain ⟨⟨size, tag⟩, cap, fits⟩ := held n c xs eq
    exact ⟨⟨size, (Memory.State.load_store_other_same_block store (by decide)).trans tag⟩,
      (Memory.State.load_store_other_same_block store (by decide)).trans cap, fits⟩
  constructors := fun _ _ _ _ _ => nofun
  closures := fun _ _ _ _ _ => nofun

/-- The byte allocation law applies to any scalar width. -/
theorem ownerReads (k : ScalarKind) :
    PayloadReads (Part k (fun m b c => ByteOwner m b (k.offset c))) where
  agrees := by
    intro _ _ _ _ held same n c xs eq
    exact byteOwner_reads.agrees (payload := .scalarArray 1 n (k.offset c) [])
      (fun _ _ _ h => by cases h; exact held n c xs eq) same _ _ _ rfl
  count := by
    intro _ _ _ _ _ held store n c xs eq
    exact byteOwner_reads.count (payload := .scalarArray 1 n (k.offset c) [])
      (fun _ _ _ h => by cases h; exact held n c xs eq) store _ _ _ rfl
  constructors := fun _ _ _ _ _ => nofun
  closures := fun _ _ _ _ _ => nofun

/-- Only arrays with owners need write and free permissions. -/
def Storage (k : ScalarKind) (a : BlockAllocation) (s : State) (m : Memory.State) : Prop :=
  PayloadPart (Part k (Layout k)) false a s m ∧
    PayloadPart (Part k (fun m b c => ByteOwner m b (k.offset c))) true a s m

/-- Ordinary counted steps preserve the layout and owner parts together. -/
theorem storageKeeps (k : ScalarKind) (ids : ProjectionHeaderClight.Identifiers)
    (code : Name → Value) : RouteKeeps ids code (Storage k) :=
  (PayloadPart.routeKeeps (counted := false) (layoutReads k) ids code).and
    (PayloadPart.routeKeeps (counted := true) (ownerReads k) ids code)

/-- Recover the full storage description at the call, using its current count. -/
theorem Storage.writable (held : Storage k a s m) (counts : CountsReady 0 a s m)
    (data : ByteArrayCall.PayloadTie (ScalarArrayCall.Held k) a s m) :
    ObjectTie (Writable k) a s m := by
  intro addr obj found _ c xs eq
  obtain ⟨r, count, enc⟩ := (counts addr obj found).1
  obtain ⟨tag, cap, fits⟩ := held.1 _ _ found nofun _ _ _ eq
  have owner (nz : r ≠ 0) : ByteOwner m (a.embedding addr) (k.offset c) :=
    held.2 _ _ found (fun _ persistent => nz (by rwa [persistent] at enc)) _ _ _ eq
  refine ⟨r, enc, ⟨count, tag, cap, fits, fun h => (owner h).allocation,
    fun h => (owner h).free, fun h => (owner h).write⟩, ?_⟩
  simpa only [ScalarKind.elements_bytes] using data _ _ found _ _ _ eq

/-- Both new and surviving buffers supply the same representation for
the next call. A persistent survivor supplies only the first part. -/
theorem Frame.storage (frame : Frame k a s m later t out)
    (held : Storage k a s m) : Storage k later t out := by
  constructor
  · intro q o live _
    rcases frame q o live with ⟨old, same, agree⟩ | ⟨_, _, _, _, payload, _, buf, _⟩
    · rw [← same]
      exact (layoutReads k).agrees (held.1 q o old nofun) agree
    · intro n c xs h
      cases payload.symm.trans h
      exact ⟨buf.tag, buf.capacity, buf.fits⟩
  · intro q o live counted
    rcases frame q o live with ⟨old, same, agree⟩ | ⟨_, _, _, _, payload, enc, buf, _⟩
    · rw [← same]
      exact (ownerReads k).agrees (held.2 q o old counted) agree
    · intro n c xs h
      cases payload.symm.trans h
      have nz := ByteWrite.encoded_ne_zero enc (counted rfl)
      exact ⟨buf.allocation nz, buf.free nz, buf.write nz⟩

end CertiLean.Tactic.Certify.ScalarPush
