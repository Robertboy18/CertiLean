/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Ground.Run
public import CertiLean.Tactic.Closing.PublishedImages

/-! # Publishing a constructor image in an ordinary global

`Closing.Input.writablePointer` checks that a global is a writable, non-volatile 8-byte variable.
`GroundImageReturns` states that, for any well-formed heap image placed above the initial memory
and any object of it, storing the object's pointer in that global, marking it persistent and
loading it back gives a memory in which the reader returns the object (`GroundReadReturnFrom`).
`GroundImageReturns.of_checked` proves it from `writablePointer`, a body recognized by
`readReturn?`, and a `GroundCallRefines` claim of the reader for every source address. The
initializer that would build the image is not covered.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall

/-- The module writes an object pointer to an ordinary global, without a once cell. -/
def Closing.Input.writablePointer (input : Closing.Input) (id : Clight.Ident) : Bool :=
  match input.evaluation.lowered.definitions.lookup id with
  | some (.variable slot) =>
    decide (Global.initDataListSize slot.initializers = Int.ofNat (Memory.chunkSize .int64)) &&
      !slot.readonly && !slot.volatile
  | _ => false

/-- Given any constructor graph, store its root in the actual global, mark
it persistent and execute a reader. The initializer producing the graph is
outside this claim. No placement assumption remains on the caller. -/
def GroundImageReturns (program : CheckedProgram) (id : Clight.Ident)
    (fn : Clight.Function) (decl : Decl .impure) : Prop :=
  ∃ initial, Global.initialMemory program.input = some initial ∧
    ∀ (image : HeapImage) (index : Nat), image.WellFormed → index < image.length →
      let reserved := fun b => ∃ id, (Global.ofProgram program.input).findSymbol id = some b
      let placed := (image.target initial).1
      let target := (ImageValue.ref index).target (image.target initial).2
      ∃ slot allocation state stored marked,
        (Global.ofProgram program.input).findSymbol id = some slot ∧
        placed.store .int64 slot 0 target = some stored ∧
        CertiLean.Runtime.MarkPersistent (.heap index) image.source state ∧
        MarkPersistentMemoryRun program.input [target] stored [] marked ∧
        marked.load .int64 slot 0 = some target ∧
        GroundReadReturnFrom program reserved allocation marked state fn decl (.heap index)

/-- The checked slot definition gives write access. Placement and marking
supply the symbol, live object and zero reference count needed by the getter. -/
theorem GroundImageReturns.of_checked (input : Closing.Input) (name : Name) (id : Clight.Ident)
    (checked : input.writablePointer id = true)
    (read : readReturn? input.code = some name)
    (claim : ∀ address : Name → SourceAddress,
      GroundCallRefines input.program ⟨[(name, id)], address⟩
        input.function input.declaration input.code) :
    GroundImageReturns input.program id input.function input.declaration := by
  obtain ⟨initial, initialized⟩ := input.initialMemory_exists
  unfold Closing.Input.writablePointer at checked
  split at checked
  case _ slotDef found =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at checked
    obtain ⟨⟨size, ro⟩, vol⟩ := checked
    obtain ⟨slot, symbol, _, writable⟩ :=
      Global.initialMemory_validAccess_writable input.program.input initial id slotDef .int64
        size rfl ro vol input.programCertificate.definitionNamesNodup
        (input.lowered_mem found
          (.inl (Global.isFinal_of_initDataListSize (by rw [size]; decide)))) initialized
    refine ⟨initial, initialized, ?_⟩
    intro image index wf live reserved placed target
    have valid : ∀ b, reserved b → initial.validBlock b :=
      fun _ ⟨_, found⟩ => Global.initialMemory_findSymbol_validBlock
        input.programCertificate.definitionNamesNodup initialized found
    have rs : reserved slot := ⟨id, symbol⟩
    have keeps := HeapImage.preservesExistingBlocks_target image initial
    obtain ⟨allocation, state, start, related, mark⟩ :=
      HeapImage.markStart (root := .ref index) valid wf live
    obtain ⟨stored, store⟩ := placed.store_exists_of_validAccess .int64 slot 0 target
      (by rw [← (keeps.agrees slot (valid slot rs)).validAccess]; exact writable)
    obtain ⟨marked, walk, after, next, _⟩ := start.coldWalk (input := input.program.input)
      related (fun id _ found => ⟨id, found⟩) rs store mark
    have load : marked.load .int64 slot 0 = some target := by
      rw [← (walk.markPersistentMemory.agreesAt symbol).load .int64 0, Memory.State.load_store_same store,
        OnceStatics.decode_encode_int64_of_object related.representation (by trivial)]
    have later : ∀ b, reserved b → marked.validBlock b := by
      intro b rb
      unfold Memory.State.validBlock
      rw [next]
      exact keeps.validBlock (valid b rb)
    have table : (GroundStatics.mk [(name, id)] (fun _ => index)).Placed
        input.program.input reserved allocation marked := by
      intro e member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨slot, symbol, rs, related.allocated, load.trans (congrArg some
        (ValueRelation.heap_iff.mp related.representation))⟩
    obtain ⟨o, lookup, zero⟩ := CertiLean.Runtime.MarkPersistent.persistent mark index rfl
    have run := (claim (fun _ => index)).from_placed later table
    exact ⟨slot, allocation, state, stored, marked, symbol, store, mark, walk, load,
      run.groundReadReturnFrom read List.mem_cons_self lookup zero after.relation⟩
  · contradiction

end CertiLean.EndToEnd
