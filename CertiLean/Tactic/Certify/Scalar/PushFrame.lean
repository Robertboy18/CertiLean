/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Scalar.PushRun
public import CertiLean.Tactic.Certify.Scalar.ArrayCall
public import CertiLean.Tactic.Certify.Counted.Bytes
public import CertiLean.Contract.Scalar.Unique

/-!
# Scalar reads and reference counts after appending

A call that grows a buffer can invalidate the old block. Transport properties
only on the untouched part of memory and use the stored representation for
each survivor. The same argument works for bytes and binary64 elements.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ScalarPush

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC
open CertiLean.Runtime (Address HeapObject State)
open CertiLean.Source.Model (ScalarKind)
open CertiLean.Source.Model.ScalarPush (Step)
open ByteArrayCall (PayloadTie)

variable {k : ScalarKind} {alloc later : BlockAllocation} {s t : State} {m out : Memory.State}

/-- It suffices to know a property is local to one block and holds
for the buffers affected by the call. -/
theorem Frame.all (frame : Frame k alloc s m later t out)
    {P : HeapObject → Memory.State → Block → Prop}
    (keep : ∀ {obj mem after b}, P obj mem b → mem.AgreesAt after b → P obj after b)
    (write : ∀ {obj mem b}, Stored k obj mem b → P obj mem b)
    (held : ∀ a o, s.heap a = some o → P o m (alloc.embedding a)) :
    ∀ a o, t.heap a = some o → P o out (later.embedding a) := by
  intro a o live
  rcases frame _ _ live with ⟨before, same, agree⟩ | changed
  · rw [← same]
    exact keep (held _ _ before) agree
  · exact write changed

/-- Reads of arrays of the same width remain accurate, even if the
caller reads the original array through another reference. -/
theorem Frame.reads (frame : Frame k alloc s m later t out)
    (held : PayloadTie (ScalarArrayCall.Held k) alloc s m) :
    PayloadTie (ScalarArrayCall.Held k) later t out := by
  refine frame.all (P := fun o mem b =>
    ScalarArrayCall.Held k o.payload mem (.pointer b Offset.zero)) ?_ ?_ held
  · exact fun h same => ScalarArrayCall.held_agrees k h same
  · rintro obj mem b ⟨_, _, _, _, eq, _, _, data⟩ n cap bytes h
    cases eq.symm.trans h
    rwa [ScalarKind.elements_bytes]

/-- The changed objects supply their count and the permission to write
it whenever counted. All other counters and permissions are unchanged. -/
theorem Frame.counts (frame : Frame k alloc s m later t out)
    (counts : CountsReady 0 alloc s m) : CountsReady 0 later t out := by
  intro a o live
  rcases frame _ _ live with ⟨old, same, agree⟩ | ⟨_, _, _, _, _, enc, buf, _⟩
  · obtain ⟨⟨rc, count, enc⟩, fits, write⟩ := counts _ _ old
    rw [← same]
    refine ⟨⟨rc, ?_, enc⟩, fits, ?_⟩
    · unfold DecRef.CountAt at count ⊢
      rwa [← agree.load]
    · rwa [← agree.validAccess]
  · exact ⟨⟨_, buf.count, enc⟩, enc.incrementFits_zero,
      fun counted => (buf.valid (ByteWrite.encoded_ne_zero enc counted)).1⟩

end CertiLean.Tactic.Certify.ScalarPush
