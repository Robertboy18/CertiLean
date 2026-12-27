/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.ArrayPersistent.PushFunction
public import CertiLean.Tactic.Certify.ArrayPersistent.PushSource

/-! # A copying push initializer followed by publication -/

@[expose] public section

namespace CertiLean.Tactic.Certify.ArrayCall.PersistentPush
open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open Contract
open CertiLean.EndToEnd.Closing
open CertiLean.Source.Claim

variable {input : Input} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {w : BlockAllocation} {s : CertiLean.Runtime.State} {m : Memory.State}
    {reserved : Block → Prop} {value : Name → SourceValue}
    {a : SourceAddress} {cap : Nat} {vs : List SourceValue} {v : SourceValue}

/-- The fresh array may follow temporary blocks used by the call frame. Its
address is still past every global symbol at entry. -/
private theorem freshOffGlobals {next : BlockAllocation} {n : Memory.State}
    (relation : AllocationStateRelation ids reserved w s m)
    (all : ∀ b o, s.heap b = some o → o.header.references = .uncounted)
    (globals : ∀ id b, (Global.ofProgram input.program.input).findSymbol id = some b →
      m.validBlock b)
    (ext : w.Extends next) (start : MarkState ids reserved next 0 (pushed s cap vs v) n) :
    OffGlobals input.program.input next (pushed s cap vs v) := by
  intro b o found nz id symbol
  by_cases eq : b = s.next
  · subst b
    have later := ext.fresh (address := s.next)
      (by rw [relation.sourceNext_eq]; exact Nat.le_refl _)
      (start.relation.heapAddressBelow found)
    have prior := globals _ _ symbol
    unfold Memory.State.validBlock at prior
    rw [relation.targetNext_eq] at prior
    exact Nat.not_lt_of_le later prior
  · rw [pushed, CertiLean.Runtime.State.allocate_preserves_lookup _ _ _ eq] at found
    exact nz (all _ _ found)

/-- An array of the entry heap keeps its image through the call and the publication: its
block agrees with the entry memory at return, the slot and cell stores miss it, and the walk
writes only count words. -/
theorem Image.ofKept {b : SourceAddress} {c : Nat} {us : List SourceValue}
    {next : BlockAllocation} {n stored walked published released : Memory.State}
    {slot cell : Block} {target : Value} (image : Image w s m b c us)
    (relation : AllocationStateRelation ids reserved w s m) (ext : w.Extends next)
    (kept : Entry.Kept ⟨s, w, m⟩ next (pushed s cap vs v) n)
    (start : MarkState ids reserved next 0 (pushed s cap vs v) n)
    (rs : reserved slot) (rc : reserved cell)
    (store : n.store .int64 slot 0 target = some stored)
    (walk : MarkPersistentMemoryRun input.program.input [target] stored [] walked)
    (publish : walked.store .int32 cell 0 (.int 1) = some published)
    (release : published.store .int32 cell 4 (.int 0) = some released)
    (finish : MarkState ids reserved next 0 (marked s cap vs v) released) :
    Image next (marked s cap vs v) released b c us := by
  have below := relation.sourceWellFormed.heapBelowNext
  obtain ⟨found, embedded, agrees⟩ := kept b _ image.source
  have embedded : next.embedding b = w.embedding b := embedded
  have agrees : m.AgreesAt n (w.embedding b) := agrees
  have final := markedLookup (cap := cap) (vs := vs) (v := v) below image.source
  have outside := start.relation.heapBlock_not_reserved found
  have first : n.AgreesAt stored (next.embedding b) :=
    Memory.State.store_agreesAt_of_ne (fun eq => outside (eq ▸ rs)) store
  have apart : next.embedding b ≠ cell := fun eq => outside (eq ▸ rc)
  have last := (Memory.State.store_agreesAt_of_ne apart publish).trans
    (Memory.State.store_agreesAt_of_ne apart release)
  have high : ∀ chunk (offset : Int), 4 ≤ offset →
      released.load chunk (next.embedding b) offset = m.load chunk (w.embedding b) offset := by
    intro chunk offset above
    rw [← last.load, walkKeepsAbove walk.markPersistentMemory _ _ above, ← first.load, embedded,
      ← agrees.load]
  obtain ⟨xs, ⟨-, -, ⟨⟨carrier, header⟩, size, capacity, le, fits⟩, cells, -⟩, len, slots⟩ :=
    image.target
  obtain ⟨rc', load, encoded⟩ := (finish.counts _ _ final).1
  change rc' = 0 at encoded
  subst rc'
  have children := fun y mem => markedPersistent (cap := cap) (vs := vs) (v := v) below
    (image.children y mem)
  obtain ⟨_, _, _, _, _, objects⟩ := relation.sourceWellFormed.validObjects _ _ image.source
  refine ⟨final, children, xs, ⟨finish.relation.heapBlockValid final, load,
    ⟨⟨carrier, by rw [high _ _ (by decide)]; exact header⟩, by rw [high _ _ (by decide)]; exact size,
      by rw [high _ _ (by decide)]; exact capacity, le, fits⟩,
    fun i h => by rw [high _ _ (by simp only [arrayDataOffset]; omega)]; exact cells i h, ?_⟩,
    len, fun i hv hx => (slots i hv hx).transport ext⟩
  intro x mem
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  have hv : i < us.length := by omega
  exact wordOfPersistent finish.relation finish.counts (children _ (List.getElem_mem hv))
    (objects _ (List.getElem_mem hv)) ((slots i hv hi).transport ext)

/-- A checked two-read initializer executes in Clight. After publication all counts
are zero, and the image includes the newly appended element. Every array image of the entry
heap still holds. The reserved-block frame and the four publication steps support subsequent cell
initialization. -/
theorem Checked.publish {table : Table input.program} (checked : Checked input runtime table)
    (includes : ContractLayer.IncludesOf [arrayPushCopyEntry] runtime ghost)
    {item array : Name} (builder : Builder item array input.code)
    (itemOther : item ≠ ``Array.push) (arrayOther : array ≠ ``Array.push)
    (itemRead : tablesStored table.statics table.cells value item = some v)
    (arrayRead : tablesStored table.statics table.cells value array = some (.heap a))
    (warm : TablesWarm [input] input.program.input table.statics table.cells value reserved w m)
    (typed : ∀ e ∈ table.cells, GeneratedValueType (value e.1) e.2.1)
    {slot cell : Block} {slotIdent cellIdent : Clight.Ident} (name : Lean.Name)
    (image : Image w s m a cap vs)
    (relation : AllocationStateRelation ids reserved w s m)
    (counts : CountsReady 0 w s m)
    (valid : ∀ b, reserved b → m.validBlock b)
    (globals : ∀ id b, (Global.ofProgram input.program.input).findSymbol id = some b →
      m.validBlock b)
    (all : ∀ a o, s.heap a = some o → o.header.references = .uncounted)
    (object : CertiLean.Runtime.Value.IsObject v) (live : s.Persistent v)
    (fits : arrayDataOffset + 8 * pushCapacity vs.length cap < UInt64.size)
    (rs : reserved slot) (rc : reserved cell)
    (slotSymbol : (Global.ofProgram input.program.input).findSymbol slotIdent = some slot)
    (cellSymbol : (Global.ofProgram input.program.input).findSymbol cellIdent = some cell)
    (distinct : slot ≠ cell)
    (writeSlot : m.validAccess .int64 slot 0 .writable = true)
    (writeCell : m.validAccess .int32 cell 0 .writable = true)
    (writeLock : m.validAccess .int32 cell 4 .writable = true)
    (caller : Clight.Function)
    (locals : ClightSemantics.LocalEnvironment (clightModel input.program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel input.program runtime))
    (k : ClightSemantics.Continuation (clightModel input.program runtime)) (dst : Clight.Ident) :
    let final := marked s cap vs v
    ∃ target n next traces stored walked published released,
      ClightSemantics.Steps (clightModel input.program runtime)
        (Clight1FunctionEntry input.program runtime)
        (.calling (.internal input.function) [] (.call (some dst) caller locals temps k) m)
        traces (.executing caller .skip k locals (temps.set dst target) n) ∧
      w.Extends next ∧ m.PreservesReservedBlocks reserved n ∧
      n.store .int64 slot 0 target = some stored ∧
      MarkPersistentMemoryRun input.program.input [target] stored [] walked ∧
      walked.store .int32 cell 0 (.int 1) = some published ∧
      published.store .int32 cell 4 (.int 0) = some released ∧
      released.load .int64 slot 0 = some target ∧
      AllocationStateRelation ids reserved next final released ∧ CountsReady 0 next final released ∧
      (∀ b o, final.heap b = some o → o.header.references = .uncounted) ∧
      (OnceStatics.mk [(name, slotIdent, cellIdent)] fun _ => .heap s.next).Warm input.program.input
        reserved next released ∧
      Image next final released s.next (pushCapacity vs.length cap) (vs ++ [v]) ∧
      ∀ b c us, Image w s m b c us → Image next final released b c us := by
  obtain ⟨last, execution, restored⟩ :=
    builder.run itemOther arrayOther itemRead arrayRead image all object live fits
  obtain ⟨target, n, next, traces, steps, ext, frame, start, result, kept⟩ :=
    checked.run includes relation counts valid image warm typed execution restored
      caller locals temps k dst
  obtain ⟨stored, walked, published, released, store, walk, pub, release, read, finish, warm⟩ :=
    start.publishOffGlobals name result trivial
      (freshOffGlobals (input := input) relation all globals ext start) rs rc
      slotSymbol cellSymbol distinct
      (by rw [← (frame.agrees _ rs).validAccess]; exact writeSlot)
      (by rw [← (frame.agrees _ rc).validAccess]; exact writeCell)
      (by rw [← (frame.agrees _ rc).validAccess]; exact writeLock)
      (image.mark relation.sourceWellFormed object live)
  exact ⟨target, n, next, traces, stored, walked, published, released, steps, ext, frame, store,
    walk, pub, release, read, finish.relation, finish.counts, markedAll all, warm,
    afterPublication start rs rc store walk pub release finish
      (markedChildren relation.sourceWellFormed.heapBelowNext image.children live),
    fun _ _ _ old => old.ofKept relation ext kept start rs rc store walk pub release finish⟩

end CertiLean.Tactic.Certify.ArrayCall.PersistentPush
