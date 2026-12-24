/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Contract.PrintBuffer
import CertiLean.Contract.IntOfNat
import CertiLean.Tactic.Certify.Route.Arrays

/-! # A fresh string copied from a temporary C buffer -/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Claim (stringRep)
open CertiLean.Tactic.Certify.StringCall (stringRep_holds_ofAgreesAt)

variable {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

/-- A copied string meets the allocation condition after the temporary buffer is freed. -/
def AcceptsCopy
    (fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop) : Prop :=
  ∀ {w m tmp out source} {s : String},
    stringAllocationMemory tmp source 0 s.utf8ByteSize s.length = some m →
    stringRep.holds m s (.pointer tmp.nextBlock Offset.zero) → m.AgreesAt out tmp.nextBlock →
    fresh w (.initialString s) out tmp.nextBlock

/-- The counted tie accepts a copied string for every choice of switches. -/
theorem RouteTie.acceptsCopy {ghost : MpzGhost} {need : RouteConfig} {code : Name → Value}
    {strings : Prop} :
    AcceptsCopy (fun w o m b => Fresh need code strings ghost w o m b true) := by
  intro w m tmp out source s made held same
  have h := RouteTie.Fresh.string (allocation := w) (need := need) (code := code)
    (strings := strings) (ghost := ghost) made held
  exact {
    released := fun on => (h.released on).withContainers
    -- Freeing the temporary buffer leaves both capacity and storage permissions at the copy.
    stringCaps := fun d wr => stringCaps_reads.agrees (h.stringCaps d wr) same
    stringAreas := fun d wr active =>
      stringAreas_reads.agrees (h.stringAreas d wr active) same
    scalarHeaders := fun on kind selected counted =>
      (SpecialHeader.iff_of_agreesAt same).mpr (h.scalarHeaders on kind selected counted)
    others := fun _ _ live => (HeaderTagRelation.stringAllocation made).agrees live same
    reads := fun _ => ⟨nofun, fun _ => ⟨fun _ _ _ _ payload =>
      ⟨s, by cases payload; rfl, CertiLean.Source.Claim.stringRep_object
        (stringRep_holds_ofAgreesAt held same)⟩, nofun⟩⟩ }

/-- Copying a temporary buffer returns a counted string at every tie accepting the copy. -/
theorem AcceptsCopy.allocate {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {w : BlockAllocation} {s : CertiLean.Runtime.State} {m : Memory.State}
    (allocation : KeepsAllocation fresh good)
    (newText : AcceptsCopy fresh)
    (rel : AllocationStateRelation ids reserved w s m) (tie : WithCounts 0 good w s m)
    (live : ∀ b, reserved b → m.validBlock b)
    (text : String) (fit : 32 + (text.utf8ByteSize + 1) < UInt64.size) :
    ∃ v out later, Contract.PrintBuffer.run m text = some (v, out) ∧
      StepsTo (WithCounts 0 good) ids reserved w m later (s.allocate (.initialString text)).1 out ∧
      later.ValueRelation (.heap s.next) v := by
  have free : ∀ b : Block, m.nextBlock.toNat ≤ b.toNat → ¬ reserved b :=
    fun b above h => Nat.not_lt_of_ge above (live b h)
  have keeps := (CountsReady.keepsAllocation 0).and allocation
  obtain ⟨tmp, out, allocated, eq, kept, above, below, held, same, made⟩ :=
    Contract.PrintBuffer.exists_copy m text fit
  obtain ⟨later, ext, _, mapped, next, result⟩ :=
    rel.allocateFresh kept above below (free _ above)
      (.initialString text) (CertiLean.Runtime.HeapObject.initialString_valid _)
      (fun _ _ _ => by simp [CertiLean.Runtime.HeapObject.initialString])
  refine ⟨_, _, later, eq, ⟨ext, kept.preservesReservedBlocks live, next,
    keeps rel rfl ext kept.frontierMonotone
      (fun _ _ h => kept.agrees _ (rel.heapBlockValid h)) ?_ tie⟩, result⟩
  rw [rel.sourceNext_eq, mapped]
  refine ⟨.one rfl ?_ ?_, newText made held same⟩
  · unfold DecRef.CountAt
    rw [← same.load, show (1 : Int32).toUInt32 = Word32.one by decide]
    exact (stringAllocationMemory_headerReads made).1
  · rw [← same.validAccess]
    exact CertiLean.Source.Claim.stringAllocationMemory_countWritable made

end CertiLean.CompCert.V318.Concrete.Runtime
