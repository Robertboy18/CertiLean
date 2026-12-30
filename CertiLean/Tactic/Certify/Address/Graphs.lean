/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Address.Reached
public import CertiLean.Tactic.Certify.CheckedTable.AtGraph
public import CertiLean.Tactic.Certify.CheckedTable.Startup

/-!
# Address readers over caller heaps

For an arbitrary extended source heap the proof constructs its target
memory first. The caller may then choose any placement of observable
objects, including the immediately realized argument graph.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Address

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open Lean Lean.Compiler.LCNF CertiLean CertiLean.EndToEnd
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge

variable {input : Closing.Input} {file : CheckedTable.File input} {member : Closing.Input}
  {p : Placement} {base : BlockAllocation} {value : Name → SourceValue}
  {codes : Name → Value} {ordinary : List Contract.Entry} {gives : Source.Model.ForeignAnswers}
  {rt : MpzGhost → Runtime.Interface}
  {reserved : Block → Prop} {a : BlockAllocation} {s : CertiLean.Runtime.State}
  {m : Memory.State}

/-- The file uses the new entry world itself as the source of the
address map. A caller can instantiate this at any closure depth. -/
def Calls (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) (value : Name → SourceValue) (codes : Name → Value)
    (reserved : Block → Prop) (a : BlockAllocation) (s : CertiLean.Runtime.State)
    (m : Memory.State) : Prop :=
  ∀ (gives : Source.Model.ForeignAnswers) (p : Placement) (rt : MpzGhost → Runtime.Interface),
    RouteRuntime input.program rt (.tables gives) (ordinary ++ entries p) →
    if file.need.closures then
      ∀ (calls : SourceCalls) (depth : Nat),
        CodePointers input.program (input.resolved.context input.runtime) codes →
        file.Callbacks value rt codes calls depth →
        CheckedTable.File.AtGraph member input.program
          (nestedRouteBase input.program rt (depth + 1) (MpzGhost.withMalloc a s.heap).headed)
          ((file.source (table p a) value (MatchedApplyClosure calls) gives).closeCallsAt
            file.globals file.declarations) reserved a s m
    else
      CheckedTable.File.AtGraph member input.program (rt (MpzGhost.withMalloc a s.heap).headed)
        ((source file p a value gives).closeCallsAt file.globals file.declarations)
        reserved a s m

/-- The memory relation and the placement refer to exactly the same
allocation. Extend it through frame setup before applying the read rule. -/
theorem Verified.calls {stores : Bool} (v : Verified file member ordinary stores)
    (typed : file.TypedCells value)
    (held : HeapHeld file.need.toRouteNeeds codes (RouteStrings input.program) reserved a s m)
    (bytes : file.need.byteWrites = true → ByteStorage a s m)
    (warm : file.warm value reserved a m) :
    Calls file member ordinary value codes reserved a s m := by
  intro gives p rt runtime
  split
  · intro calls depth pointers callbacks
    refine CheckedTable.File.atGraphOn (file := file) (member := member)
      (T := table p a) (gives := gives) (apply := MatchedApplyClosure calls)
      (base := nestedRouteBase input.program rt (depth + 1)) held bytes warm ?_
    intro args entry result final
    exact v.warm (CheckedTable.nested runtime _) typed (CheckedTable.File.inPlace callbacks)
      (CheckedTable.File.Applications.ofCallbacks callbacks pointers) a (.refl _) s.heap args s entry result final
  · rename_i closed
    refine CheckedTable.File.atGraphOn (file := file) (member := member)
      (T := table p a) (gives := gives)
      (apply := (Source.Model.primsAt file.smallTags).applyClosure) (base := rt) held bytes warm ?_
    intro args entry result final
    refine v.warm runtime typed ?_ ?_ a (.refl _) s.heap args s entry result final
    · exact (Source.Model.routePrims_keepsInPlace _ _).withWarmCells _
    · intro _ _ enabled
      exact absurd enabled closed

/-- The constructed memory preserves the global cells, reserved blocks
and any required byte storage across the extension. -/
def Constructed (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) (value : Name → SourceValue) (codes : Name → Value)
    (reserved : Block → Prop) (a : BlockAllocation) (s : CertiLean.Runtime.State)
    (m : Memory.State) : Prop :=
  ∀ state, HeapGraph.Extended codes s state →
    ∃ w memory, a.Extends w ∧ w.digits = a.digits ∧
      Memory.State.PreservesReservedBlocks reserved m memory ∧
      HeapHeld file.need.toRouteNeeds codes (RouteStrings input.program) reserved w state memory ∧
      (file.need.byteWrites = true → ByteStorage w state memory) ∧
      file.warm value reserved w memory ∧ Calls file member ordinary value codes reserved w state memory

/-- The graph realization provides all the ordinary input premises. -/
theorem Verified.construct {stores : Bool} (v : Verified file member ordinary stores)
    (typed : file.TypedCells value)
    (held : HeapHeld file.need.toRouteNeeds codes (RouteStrings input.program) reserved a s m)
    (bytes : file.need.byteWrites = true → ByteStorage a s m)
    (warm : file.warm value reserved a m) :
    Constructed file member ordinary value codes reserved a s m := by
  intro state graph
  obtain ⟨w, memory, ext, same, stable, here, carry⟩ := graph.realize held
  have fresh := Closing.tablesWarm_transport _ _ _ _ _ _ _ _ _ _ warm ext stable
  have after : file.need.byteWrites = true → ByteStorage w state memory := fun on =>
    ⟨carry byteSpace_fact (bytes on).1, carry byteOwner_fact (bytes on).2⟩
  exact ⟨w, memory, ext, same, stable, here, after, fresh, v.calls typed here after fresh⟩

/-- Arbitrary argument graphs over any warm caller heap. -/
def GraphRuns (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) : Prop :=
  ∀ value, file.TypedCells value → ∀ codes reserved a s m,
    HeapHeld file.need.toRouteNeeds codes (RouteStrings input.program) reserved a s m →
    (file.need.byteWrites = true → ByteStorage a s m) →
    file.warm value reserved a m → Constructed file member ordinary value codes reserved a s m

/-- The warm heap may contain aliases, closures and persistent objects. -/
theorem Verified.graphRuns {stores : Bool} (v : Verified file member ordinary stores) : GraphRuns file member ordinary :=
  fun _ typed _ _ _ _ _ held bytes warm => v.construct typed held bytes warm

/-- Replay initializers first and realize the caller graph at any code map. -/
def afterGraphs (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) : AfterCells :=
  fun value reserved w s m => ∀ codes, Constructed file member ordinary value codes reserved w s m

/-- The replay supplies the warm cells and the whole counted heap
before the caller chooses the graph and its address placement. -/
theorem Verified.afterTied {stores : Bool} (v : Verified file member ordinary stores)
    (more : RouteConfig) (ids : ProjectionHeaderClight.Identifiers)
    (le : RouteConfig.Extends more file.need) :
    AfterCells.WithTables input.program file.members file.module.statics file.module.cells
      (AfterCells.tied more input.program ids noCode file.module.cells)
      (afterGraphs file member ordinary) := by
  refine CheckedTable.File.afterTied (file := file) le ?_
  intro value reserved a s m typed held bytes warm codes
  exact v.construct typed (held codes) bytes warm

end CertiLean.CompCert.V318.Concrete.Runtime.Address
