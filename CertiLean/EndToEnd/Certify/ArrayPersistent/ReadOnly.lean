/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Certify.ArrayPersistent.PushImage
public import CertiLean.Program.Ground.Represents
public import CertiLean.Simulation.Concrete.Body.GroundFrame

/-! # Preserving an image whose backing object is a static constant -/

@[expose] public section

namespace CertiLean.Tactic.Certify.ArrayCall.PersistentPush

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Claim

/-- A block with no current writable byte. -/
def readOnly (m : Memory.State) (b : Block) : Prop :=
  ∀ i, m.hasPermission .current b i .writable = false

private def immutable (items : List Surface.ExternalItem) (name : String) : Bool :=
  match ToClight.findGlobalDefinition? items name with
  | none => false
  | some obj => obj.const

/-- Follow a static pointer to its target. Constness of the pointer slot alone
would give no protection against writes to the array's fields. -/
@[no_expose] def immutableTarget (items : List Surface.ExternalItem) (name : String) : Bool :=
  match ToClight.findGlobalDefinition? items name with
  | some pointer =>
    match pointer.type, pointer.initializer with
    | .pointer _, some (.expression value) =>
      match ToClight.constantWord ToClight.objectSizeOf value with
      | some (.address target) => immutable items target
      | _ => false
    | _, _ => false
  | _ => false

variable {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary} {main : Clight.Ident}
    (cert : Program.Certificate moduleName declarationNames output
      resolved runtime LP64ClightContext.context header main) {m : Memory.State}

/-- A checked constant global has no writable byte in initial memory. -/
private theorem immutable_readOnly (initialized : Global.initialMemory cert.program = some m)
    {target : String} (ok : immutable cert.surfaceUnit.items target = true) :
    ∃ b, (Global.ofProgram cert.program).findSymbol (LP64ClightContext.sourceIdentifier target) =
      some b ∧ readOnly m b := by
  unfold immutable at ok
  split at ok
  · contradiction
  rename_i obj found
  obtain ⟨member, rfl⟩ := ToClight.findGlobalDefinition?_eq_some found
  obtain ⟨_, b, id, symbol, _, fixed⟩ :=
    cert.hasPermission_writable_of_const initialized member ok
  cases id
  exact ⟨b, symbol, fixed⟩

/-- Resolve the backing symbol and use the certificate’s const qualifier. -/
theorem immutableTarget_readOnly (initialized : Global.initialMemory cert.program = some m)
    {name : String} (ok : immutableTarget cert.surfaceUnit.items name = true)
    {p b : Block} (symbol : (Global.ofProgram cert.program).findSymbol
      (LP64ClightContext.sourceIdentifier name) = some p)
    (load : m.load .int64 p 0 = some (.pointer b Offset.zero)) :
    readOnly m b := by
  unfold immutableTarget at ok
  simp only [← ToClight.surfaceSizeOf_sourceIdentifier] at ok
  split at ok
  · rename_i pointer found
    obtain ⟨member, rfl⟩ := ToClight.findGlobalDefinition?_eq_some found
    split at ok
    · rename_i pointee value typed initializer
      split at ok
      · rename_i target word
        obtain ⟨_, _, _, id, hs, _, ht, value⟩ :=
          cert.addressGlobal_load initialized member typed initializer word
        cases id
        obtain ⟨_, same, h⟩ := immutable_readOnly cert initialized ok
        rw [symbol] at hs
        cases hs
        rw [ht] at same
        cases same
        rw [load] at value
        cases value
        exact h
      · contradiction
    · contradiction
  · contradiction

/-- To transfer an array through a publication step it suffices to preserve its own
block and the source objects. The new count relation supplies the element words. -/
theorem Image.of_agreesAt {w next : BlockAllocation} {s t : CertiLean.Runtime.State}
    {n : Memory.State} {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {a cap vs} (image : Image w s m a cap vs)
    (before : AllocationStateRelation ids reserved w s m)
    (after : AllocationStateRelation ids reserved next t n)
    (counts : CountsReady 0 next t n)
    (ext : w.Extends next)
    (objects : ∀ b o, s.heap b = some o → t.heap b = some o)
    (agree : m.AgreesAt n (w.embedding a)) :
    Image next t n a cap vs := by
  obtain ⟨xs, arr, len, slots⟩ := image.target
  obtain ⟨⟨carrier, header⟩, size, capacity, le, fits⟩ := arr.fields
  have live : ∀ v ∈ vs, t.Persistent v := by
    intro v mem b eq
    obtain ⟨o, found, zero⟩ := image.children v mem b eq
    exact ⟨o, objects b o found, zero⟩
  have source := objects _ _ image.source
  have fixed := ext.toBlock_eq (before.heapAddressBelow image.source)
  refine ⟨source, live, xs, ⟨after.heapBlockValid source, ?_, ?_, ?_, ?_⟩, len,
    fun i hv hx => (slots i hv hx).transport ext⟩
  · unfold DecRef.CountAt
    rw [fixed, ← agree.load]
    exact arr.zero
  · rw [fixed]
    exact ⟨⟨carrier, by rw [← agree.load]; exact header⟩, by rw [← agree.load]; exact size,
      by rw [← agree.load]; exact capacity, le, fits⟩
  · intro i hi
    rw [fixed, ← agree.load]
    exact arr.slots i hi
  · intro x mem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    have hv : i < vs.length := by omega
    obtain ⟨_, _, _, _, _, objs⟩ := after.sourceWellFormed.validObjects _ _ source
    exact wordOfPersistent after counts (live _ (List.getElem_mem hv))
      (objs _ (List.getElem_mem hv)) ((slots i hv hi).transport ext)

end CertiLean.Tactic.Certify.ArrayCall.PersistentPush
