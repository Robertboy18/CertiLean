/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Cached.Arrays
public import CertiLean.Tactic.Certify.Cached.WithoutStatics
public import CertiLean.EndToEnd.Closing.Pack.Assign
public import CertiLean.EndToEnd.Evaluation.GroundLoad

/-! # Getters of globals written by direct assignments

The replay follows the certified initialization order, including dependencies on
once cells. A direct getter needs only the placed graph and its root pointer.
A writable slot in the real file gives an inhabitant independently of the
expected Lean value. No assumption is made about other pointer globals.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Cached.Assigned

open Lean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Claim
open CertiLean.Runtime (State)

variable {input : Closing.Input} {name : Name} {key : String} {p : Replay}
  {A : Type} {d : Decoder A} {x : A} {m : Memory.State}

/-- The designated global contains the root of this replay in the caller's
heap. This description uses only execution and memory, never a Lean output. -/
def Warm (input : Closing.Input) (name : Name) (key : String) (p : Replay) (m : Memory.State) :
    Prop :=
  (name, LP64ClightContext.sourceIdentifier key) ∈ p.units.map CellUnit.pointer ∧
  ∃ value final i a b, p.run = some (value, final) ∧ value name = .heap i ∧
    ArraysPlaced a final.view m ∧ i < a.sourceNext ∧
    (Global.ofProgram input.program.input).findSymbol
      (LP64ClightContext.sourceIdentifier key) = some b ∧ m.validBlock b ∧
    m.load .int64 b 0 = some (.pointer (a.embedding i) Offset.zero)

/-- Placing the graph in a fresh part of the initial heap leaves the slot
writable. Storing the pointer there preserves the graph and provides a caller. -/
theorem warm_exists
    (member : (name, LP64ClightContext.sourceIdentifier key) ∈ p.units.map CellUnit.pointer)
    (below : p.Bounded)
    (defined : Closing.Pack.globalDefinedCheck input.evaluation.lowered.definitions
      (LP64ClightContext.sourceIdentifier key) = true)
    (checked : p.decodeAt true arrayView name d = some x) : ∃ m, Warm input name key p m := by
  obtain ⟨value, final, i, ran, hit, lt, graph, _⟩ := Replay.decodedAt checked
  obtain ⟨statics, runs⟩ := Replay.sound ran
  obtain ⟨initial, init⟩ := input.initialMemory_exists
  obtain ⟨b, address, write⟩ := Closing.Pack.writable_of_globalDefinedCheck init defined
  have valid := Global.initialMemory_findSymbol_validBlock
    input.programCertificate.definitionNamesNodup init address
  obtain ⟨a, before, kept, held⟩ :=
    Graph.place (Graph.checked graph) (below value final.view statics runs) initial
  have within : i < a.sourceNext := held.sourceNext_eq ▸ lt
  have related : a.ValueRelation (.heap i) (.pointer (a.embedding i) Offset.zero) :=
    EmbeddedValueRelation.heap_iff.mpr ⟨within, rfl⟩
  obtain ⟨after, stored⟩ := before.store_exists_of_validAccess .int64 b 0
    (.pointer (a.embedding i) Offset.zero) (by rw [← (kept.agrees b valid).validAccess]; exact write)
  have last := kept_store held valid stored
  have placed := ArraysPlaced.of_all last
  refine ⟨after, member, value, final, i, a, b, ran, hit, placed, within, address,
    last.reservedValid _ valid, ?_⟩
  rw [Memory.State.load_store_same stored,
    OnceStatics.decode_encode_int64_of_object related.representation trivial]

/-- The getter ignores its arguments. Every argument vector of the right
length is allowed, in every heap with the replayed slot and object. -/
def inputs (input : Closing.Input) (rt : Runtime.Interface) (name : Name)
    (key : String) (p : Replay) (inhabited : ∃ m, Warm input name key p m) :
    Inputs Unit (ClightCall input.program rt) where
  Rep _ call := input.function.parameters.length = call.arguments.length ∧
    Warm input name key p call.memory ∧ call.continuation.IsCall
  covers _ := by
    obtain ⟨m, warm⟩ := inhabited
    exact ⟨⟨List.replicate input.function.parameters.length .undefined, m, .stop⟩,
      List.length_replicate.symm, warm, trivial⟩

/-- A linked assignment and a checked decode supply an inhabited domain
independently of the interface. Every call on that domain terminates with
a representation of the original Lean result in the final memory. -/
theorem total {l : GroundLoad.Layout} (getter : GroundLoad.Checked input l key)
    (member : (name, LP64ClightContext.sourceIdentifier key) ∈ p.units.map CellUnit.pointer)
    (below : p.Bounded)
    (defined : Closing.Pack.globalDefinedCheck input.evaluation.lowered.definitions
      (LP64ClightContext.sourceIdentifier key) = true)
    (checked : p.decodeAt true arrayView name d = some x) (rt : Runtime.Interface) :
    TotalCorrect (clightMemorySystem input.program rt input.function)
      (inputs input rt name key p (warm_exists member below defined checked))
      ((d.result dispatcherIds).outputs input.program rt) (fun _ => x) := by
  have correct : ∀ m, Warm input name key p m →
      TotalCorrect (clightMemorySystem input.program rt input.function)
        ((GroundLoad.inputs input rt m).atCalls fun _ _ h => h)
        ((d.result dispatcherIds).outputs input.program rt) (fun _ => x) := by
    rintro mem ⟨_, value, final, i, a, b, ran, hit, placed, within, address, valid, load⟩
    obtain ⟨_, _, j, other, root, _, _, decoded⟩ := Replay.decodedAt checked
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ran.symm.trans other))
    obtain rfl := CertiLean.Runtime.Value.heap.inj (root.symm.trans hit)
    exact getter.total rt address valid load (by trivial) fun _ kept =>
      Decoder.readbackArrays dispatcherIds placed (EmbeddedValueRelation.heap_iff.mpr ⟨within, rfl⟩)
        decoded kept
  constructor
  · rintro arg call ⟨len, warm, cont⟩
    exact (correct call.memory warm).1 arg call ⟨⟨len, .refl _⟩, cont⟩
  · rintro arg call ⟨len, warm, cont⟩
    exact (correct call.memory warm).2 arg call ⟨⟨len, .refl _⟩, cont⟩

end CertiLean.EndToEnd.Cached.Assigned
