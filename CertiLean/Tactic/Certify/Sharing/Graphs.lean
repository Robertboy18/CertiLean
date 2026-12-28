/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Sharing.Extended
public import CertiLean.Tactic.Certify.CheckedTable.AtGraph

/-!
# Sharing graphs with exact strings and scalar arrays

The bytes are obtained from the graph construction itself. The caller
only supplies the source graph, the usual runtime contracts and the
matching closure executions.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Sharing

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge

local notation "projection" => Program.GeneratedMainInlineHeader.identifiers.projection

variable {input : Closing.Input} {file : CheckedTable.File input} {member : Closing.Input}
  {ordinary : List Contract.Entry} {value : Name → SourceValue}
  {codes : Name → Value} {calls : SourceCalls} {gives : Source.Model.ForeignAnswers}
  {base : MpzGhost → Runtime.Interface}

/-- Source calls may visit strings and scalar arrays in addition to all
the operations supported by the ordinary proof. -/
def ExtendedRuns (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) : Prop :=
  ∀ (gives : Source.Model.ForeignAnswers) (base : MpzGhost → Runtime.Interface),
    RouteRuntime input.program base (.tables gives) ordinary →
    ∀ (other : Name → Value) (calls : SourceCalls),
    let codes := codePointerMap input.program (input.resolved.context input.runtime) other
    Methods file base codes calls →
      GraphRuns codes input.program
        (fun entry heap => model input.program base (MpzGhost.withMalloc entry heap).headed)
        ((file.source (tableFor (ExtendedOp (MatchedApplyClosure calls))) (fun _ => .tagged 0)
          (MatchedApplyClosure calls) gives).closeCallsAt file.globals file.declarations)
        member.function member.declaration member.code

/-- The initial source has no scalar arrays. Realizing the graph yields
all the data at once, including arrays made persistent during construction. -/
private theorem fromGraph {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {prims : CertiLean.Runtime.Primitives}
    (run : ∀ w s m, HeapHeld .all codes True (fun _ => False) w s m →
      PayloadPart ScalarContents false w s m →
      CheckedTable.File.AtGraph member input.program (runtime w s.heap) prims
        (fun _ => False) w s m) :
    GraphRuns codes input.program runtime prims member.function member.declaration member.code := by
  obtain ⟨initial, init, address, first, objects, world⟩ := input.emptyInitialWorld
  have started : StaticStart input.program (fun _ => False) first
      (GroundStatics.initialSourceOf first.sourceNext objects) initial :=
    ⟨[], [], [], address, objects, init, world, fun _ => False.elim, rfl⟩
  refine ⟨initial, address, first, objects, init, world, ?_⟩
  intro digits state graph
  obtain ⟨w, m, _, same, _, held, _, supplied⟩ :=
    graph.realizeSupplying (layout := .all) (strings := True) (started.withDigits digits).heapHeld
  refine ⟨w, m, same, held, run w state m held (supplied scalarContents_supply ?_)⟩
  intro source obj lookup
  simp only [GroundStatics.initialSourceOf] at lookup
  split at lookup
  · next below =>
    obtain ⟨_, member, _⟩ := world.2.2.2.2.2.2 source below
    cases member
  · cases lookup

/-- The checked file runs at every graph, using the same assignment of
caller words for every invocation from that graph. -/
theorem Verified.extendedRuns (v : Verified file member ordinary)
    (unused : TableFunctions input.program [])
    (statics : file.module.statics = []) (cells : file.module.cells = [])
    (readOnly : file.need.writes = false) :
    ExtendedRuns file member ordinary := by
  intro gives base ok other calls codes methods
  apply fromGraph
  intro w state m held data
  have typed : file.TypedCells (fun _ => .tagged 0) := by
    unfold CheckedTable.File.TypedCells
    rw [cells]
    exact nofun
  have warm : file.warm (fun _ => .tagged 0) (fun _ => False) w m := by
    unfold CheckedTable.File.warm
    rw [statics, cells]
    exact Closing.emptyTables _ _ _ w m
  have configured : HeapHeld file.need.toRouteNeeds codes True (fun _ => False) w state m :=
    held.of_all
  have ready := configured.tieHeld projection
  have blocks : PayloadPart ScalarBlocks false w state m := fun a o lookup uncounted _ _ _ _ eq =>
    (data a o lookup uncounted _ _ _ _ eq).1
  have exactData : Exact file.need codes (MpzGhost.withMalloc w state.heap).headed w w state m :=
    ⟨{ ready.tied with
       byteSpace := fun _ a o lookup rc => byteSpace_fact.allocated (blocks a o lookup rc)
       byteOwner := fun _ a o lookup _ => byteOwner_fact.allocated (blocks a o lookup nofun) },
      fun a o lookup _ _ _ _ _ _ => data a o lookup nofun⟩
  intro args entry result final typedArgs bound source targets related casts caller locals temps k tmp
  obtain ⟨word, after, later, trace, steps, ext, frame, relation, _, rep, tp⟩ :=
    v.extendedWarm unused readOnly ok typed (codePointers_codePointerMap _ _ other) methods
      w state.heap args state entry result final typedArgs bound source _ _ _ targets
      caller locals temps k tmp ready.relation ⟨ready.counts, exactData⟩ held.reservedValid
      warm related casts
  exact ⟨word, after, later, trace, steps, ext, frame, relation.withIds _, rep, tp⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Sharing
