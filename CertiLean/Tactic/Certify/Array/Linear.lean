/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Array.Linear
public import CertiLean.Source.Claim.LinearExtension
public import CertiLean.Tactic.Certify.Array.MarkCalls
public import CertiLean.Tactic.Certify.InPlaceCall
public import CertiLean.Tactic.Certify.Route.Tie

/-! # Marking an array from a counted body

Marking changes the carrier that ordinary array calls assume is clear. These
calls therefore use a separate tie. It tracks the byte of every counted
array and its write permission even between count changes. Execution of
the mark itself requires one owner in both the source and target.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ArrayLinearCall

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (ArrayHeaderOp)
open CertiLean.Tactic.Header.Inline
open CertiLean.Runtime.Header.Inline
open Contract.ArrayLinear

/-- The source rule is a step of the Lean function. -/
theorem within : Step.Within ArrayHeaderOp.Mark (Linear.markLinearCalls .array) := by
  rintro _ _ _ _ wf ⟨α, a, o, _, _, _, rfl, found, payload, -, rfl, rfl⟩
  obtain ⟨x, hx, returns⟩ := Linear.exists_value .array wf found (by rw [payload]; trivial)
  exact ⟨α, _, rfl, x, _, _, rfl, hx, rfl, returns⟩

def callee : ArrayHeaderOp → Clight.Fundef
  | .propagate => ArrayMarkCall.callee .propagate
  | .linear => entry.fundef

def parameters : ArrayHeaderOp → List Clight.CType
  | .propagate => Contract.ArrayMark.entry.spec.arguments
  | .linear => entry.spec.arguments

/-- The external lookup required of each emitted unit. -/
def Externals (program : CheckedProgram) : Prop :=
  ∀ op : ArrayHeaderOp,
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
        some (callee op)

/-- The carrier is readable and writable on counted arrays. Its byte agrees
with the source up to a possible mark left by an earlier call on this object.
The special route admits no other table call that could observe this bit. -/
def Header (_ : BlockAllocation) (o : CertiLean.Runtime.HeapObject) (m : Memory.State)
    (b : Block) : Prop :=
  (∃ n, o.header.references.count? = some n) →
    ∀ size cap xs, o.payload = .array size cap xs →
      ∃ word, m.load .int32 b 4 = some (.int word) ∧
        (ObjectBody.otherByte word = UInt32.ofNat o.header.other ∨
          ObjectBody.otherByte word = UInt32.ofNat (o.header.other ||| CertiLean.Runtime.linearMarkMask)) ∧
        m.validAccess .int32 b 4 .writable = true

/-- Changing the count at offset zero never changes the carrier at offset four. -/
theorem headerFact : BlockFact Header where
  transport := by
    intro _ _ _ _ _ _ _ agree held counted n c xs payload
    obtain ⟨word, load, byte, writable⟩ := held counted n c xs payload
    exact ⟨word, (agree.load _ _).symm.trans load, byte, (agree.validAccess _ _ _).symm.trans writable⟩
  storeCount := by
    intro _ _ _ _ _ _ store held counted n c xs payload
    obtain ⟨word, load, byte, writable⟩ := held counted n c xs payload
    exact ⟨word, (Memory.State.load_store_other_same_block store (.inl (by decide))).trans load,
      byte, (Memory.State.validAccess_store store _ _ _ _).trans writable⟩
  references := by
    rintro _ _ _ _ _ change held ⟨_, counted⟩
    apply held
    rcases change with dec | ⟨_, rfl⟩
    · exact ⟨_, CertiLean.Runtime.RefCount.count?_of_decrementNonfinal _ _ _ dec counted⟩
    · exact (CertiLean.Runtime.RefCount.count?_of_increment counted).imp fun _ found => found.1

/-- The release tie and the packed header required by the update. -/
def Tie (need : RouteConfig) (code : Lean.Name → Value) (strings : Prop) (ghost : MpzGhost)
    (first w : BlockAllocation) (s : CertiLean.Runtime.State) (m : Memory.State) : Prop :=
  RouteTie need code strings ghost first w s m ∧ AtBlocks Header w s m

variable {need : RouteConfig} {code : Lean.Name → Value} {strings : Prop}
    {ghost : MpzGhost} {first : BlockAllocation} {ids : ProjectionHeaderClight.Identifiers}

/-- Usual instructions of the counted route preserve this stronger tie. -/
theorem step (framed : ghost.Framed) :
    KeepsRouteStep need.scalars ids code (Tie need code strings ghost first) := by
  intro _ _ _ _ _ _ scalarHeap keep tied
  exact ⟨RouteTie.step framed scalarHeap keep tied.1,
    keep _ (AtBlocks.routeKeeps ids code headerFact
      (fun eq _ _ _ _ payload => by rw [eq] at payload; cases payload)
      (fun eq _ _ _ _ payload => by rw [eq] at payload; cases payload)) tied.2⟩

/-- The counts and both parts of the tie survive an in-place change. -/
theorem keeps (framed : ghost.Framed) :
    KeepsWrite (fun w o m b =>
        RouteTie.Fresh need code strings ghost w o m b (containers := true) ∧ Header w o m b)
      (WithCounts 0 (Tie need code strings ghost first)) := by
  intro _ _ _ _ _ _ _ _ _ relation lookup references write fresh tied
  have next := (RouteTie.keepsReplacement framed true).keepsWrite (headroom := 0)
    relation lookup references write fresh.1 ⟨tied.1, tied.2.1⟩
  exact ⟨next.1, next.2, AtBlocks.replace headerFact.transport tied.2.2 relation lookup
    write.agrees fresh.2⟩

/-- The update sets the bit whether or not it was already set. -/
theorem byte_marked {word : UInt32} {other : Nat} (small : other < 256)
    (byte : ObjectBody.otherByte word = UInt32.ofNat other ∨
      ObjectBody.otherByte word = UInt32.ofNat (other ||| CertiLean.Runtime.linearMarkMask)) :
    ObjectBody.otherByte (marked word) = UInt32.ofNat (other ||| CertiLean.Runtime.linearMarkMask) := by
  unfold marked ObjectBody.otherByte ObjectBody.withOther
  rw [Memory.extractBitfield_insertBitfield (by decide)]
  unfold ObjectBody.otherByte at byte
  rcases byte with eq | eq <;> rw [eq]
  · exact (by decide +kernel : ∀ other < 256, UInt32.ofBitVec
      (FixedWidth.zeroExtend (8 : Int).toNat (UInt32.ofNat other ||| 128).toBitVec) =
        UInt32.ofNat (other ||| CertiLean.Runtime.linearMarkMask)) _ small
  · exact (by decide +kernel : ∀ other < 256, UInt32.ofBitVec
      (FixedWidth.zeroExtend (8 : Int).toNat
        (UInt32.ofNat (other ||| CertiLean.Runtime.linearMarkMask) ||| 128).toBitVec) =
        UInt32.ofNat (other ||| CertiLean.Runtime.linearMarkMask)) _ small

/-- The update preserves every word after the header and the block's release information. -/
theorem container {w : BlockAllocation} {m after : Memory.State} {b : Block} {word n c xs}
    (before : ContainerBlock w (.array n c xs) m b)
    (load : m.load .int32 b 4 = some (.int word))
    (store : m.store .int32 b 4 (.int (marked word)) = some after) :
    ContainerBlock w (.array n c xs) after b := by
  obtain ⟨header, size, slots⟩ := before
  refine ⟨(header_kept load store).mpr header,
    (Memory.State.load_store_other_same_block store (.inl (by decide))).trans size, ?_⟩
  exact fun i v found => WordHeld.of_load (.refl _) (fun _ =>
    Memory.State.load_store_other_same_block store
      (.inl (by simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega))) (slots i v found)

/-- Every execution of an exclusive mark has the corresponding target write.
The ordinary array layout is unavailable because it requires a clear byte. -/
theorem refines (framed : ghost.Framed) (drops : need.drops = true) (arrays : need.arrays = false)
    {vs s t r} (mark : ArrayHeaderOp.Mark vs s t r) :
    RuleRefines (WithCounts 0 (Tie need code strings ghost first)) ids Call
      (presentBy ArrayHeaderOp.linear.dropped vs) s t r := by
  obtain ⟨α, a, o, n, c, xs, rfl, found, payload, one, rfl, rfl⟩ := mark
  intro _ w m words relation tied _ related
  change w.ArgumentsRelation [.heap a] words at related
  rcases related with _ | ⟨pointer, _ | _⟩
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
  have counted : ∃ n, o.header.references.count? = some n := ⟨1, by rw [one]; rfl⟩
  obtain ⟨word, load, byte, access⟩ := tied.2.2 a o found counted n c xs payload
  have released := tied.2.1.released drops
  have held := released.2 a o found counted
  rw [payload] at held
  obtain ⟨⟨rc, count, encodes⟩, -⟩ := tied.1 a o found
  rw [one] at encodes
  obtain rfl : rc = 1 := Int32.toInt_inj.mp encodes.2
  obtain ⟨after, store⟩ := m.store_exists_of_validAccess _ _ _ (.int (marked word)) access
  have write : InPlaceWrite (w.embedding a) m after :=
    ⟨Memory.State.nextBlock_store store,
      fun _ ne => Memory.State.store_agreesAt_of_ne ne store,
      Memory.State.load_store_other_same_block store (.inr (by decide)),
      Memory.State.validAccess_store store ..⟩
  have valid := relation.sourceWellFormed.validObjects _ _ found
  obtain ⟨small, -⟩ := Linear.valid_withMark (kind := .array) valid (by rw [payload]; trivial)
  have kept := container held load store
  refine ⟨_, w, after, ⟨_, word, rfl, relation.heapBlockValid found, held.1, count, load, store, rfl⟩,
    ?_, pointer⟩
  have same : t.replaceObject a o = t :=
    CertiLean.Runtime.State.replaceObject_withReferences_self found
  have next := StepsTo.replaceInPlace (keeps framed) relation tied found (replacement := o)
    rfl (fun _ _ _ h => by rw [payload] at h; cases h) valid write
  refine same ▸ next ⟨?_, fun _ _ _ _ _ =>
    ⟨_, load_marked store, .inr (byte_marked small byte),
      (Memory.State.validAccess_store store _ _ _ _).trans access⟩⟩
  obtain ⟨⟨references, tag, other⟩, _⟩ := o
  cases payload
  obtain ⟨-, rfl, -⟩ := valid
  exact {
    released := fun _ => ⟨by have old := released.1 a _ found; exact old, fun _ => kept⟩
    others := fun _ _ ok =>
      ⟨ok, (by decide : CertiLean.Runtime.SpecialTag.array.encode < UInt32.size), kept.1.tagRead⟩
    reads := fun on => by rw [arrays] at on; cases on
    arrayWrites := fun on live size capacity elements eq => by
      have before := tied.2.1.arrayWrites on a _ found (fun _ => live) size capacity elements eq
      exact ⟨(Memory.State.validAccess_store store _ _ _ _).trans before.1,
        fun i lt => (Memory.State.validAccess_store store _ _ _ _).trans (before.2 i lt)⟩
    tasks := fun _ _ => mallocFree_isSome_iff.mpr kept.1.sizeWord }

end CertiLean.Tactic.Certify.ArrayLinearCall
