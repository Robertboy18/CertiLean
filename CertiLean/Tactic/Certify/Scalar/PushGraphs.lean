/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Scalar.PushFile
public import CertiLean.Tactic.Certify.CheckedTable.Member
public import CertiLean.Tactic.Certify.Built.Writes

/-!
# Binary64 push on constructed heaps

The graph construction supplies the array capacity and the permissions
of the allocated buffer for its entire width. This includes its unused
capacity and the allocation prefix. A fixed layout works for every call
with any number of shared buffers.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ScalarPush

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EndToEnd CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge
open CertiLean.Source.Model (ScalarKind)
open Contract (floatArrayPushEntry)

/-- The capacity, tag and full byte size of a newly allocated scalar
array are the facts needed even for a persistent buffer. -/
theorem layoutFact (k : ScalarKind) : ScalarFact (Part k (Layout k)) where
  reads := layoutReads k
  allocated := by
    intro payload m b blocks n c data equal
    have block := blocks _ _ _ _ equal
    refine ⟨block.header, block.capacity, ?_⟩
    cases k with
    | byte => exact block.bytes.1.fits
    | float => exact block.fits

/-- The allocation prefix and the writable interval are measured in
bytes at both element widths. -/
theorem ownerFact (k : ScalarKind) :
    ScalarFact (Part k (fun m b c => ByteOwner m b (k.offset c))) where
  reads := ownerReads k
  allocated := by
    intro payload m b blocks n c data equal
    have block := blocks _ _ _ _ equal
    cases k with
    | byte => exact block.bytes.2
    | float =>
      exact ⟨block.allocation, block.free,
        block.writable (low := 0) (by decide) (Int.natCast_nonneg _) (Int.le_refl _)⟩

variable {input : Closing.Input} {file : CheckedTable.File input} {member : Closing.Input}
  {inline : input.inlineClosure = true} {value : Name → SourceValue}
  {codes : Name → Value} {base : MpzGhost → Runtime.Interface}

/-- Carry existing storage through the graph, obtaining storage for each
new array from its actual allocation. The initial world may include
reserved blocks holding closed terms. -/
theorem onGraphs
    (layout : file.Layout floatTable value)
    (bodies : ∀ {target : Runtime.Interface} {ghost : MpzGhost}
      (layers : RouteLayers input.program target ghost true), file.Bodies floatTable bindings value
        (Source.Model.primsAt file.smallTags).applyClosure inline layers)
    (internal : file.functions = Closing.moduleFunctions file.members)
    (linked : functionAt input.program.input.definitions
      (LP64ClightContext.sourceIdentifier "lean_float_array_push") = some floatArrayPushEntry.fundef)
    (reads : file.need.floats = true) (closed : file.need.closures = false)
    (found : member ∈ file.members)
    {gives : Source.Model.ForeignAnswers}
    (runtime : RouteRuntime input.program base (.tables gives) [floatArrayPushEntry])
    {reserved : Block → Prop} {start : CertiLean.Runtime.State}
    {first : BlockAllocation} {initial : Memory.State}
    {need : RouteNeeds} {strings : Prop}
    (held : HeapHeld need codes strings reserved first start initial)
    (lower : ∀ {a s m}, HeapHeld need codes strings reserved a s m →
      HeapHeld file.need.toRouteNeeds codes (RouteStrings input.program) reserved a s m)
    (bytes : file.need.byteWrites = true → ByteStorage first start initial)
    (floats : Storage .float first start initial)
    (later : ∀ a m, first.Extends a → Memory.State.PreservesReservedBlocks reserved initial m →
      file.warm value reserved a m) :
    GraphCalls need strings codes reserved first.digits start input.program
      (fun entry heap => base (MpzGhost.withMalloc entry heap).headed)
      ((source file value).closeCallsAt file.globals file.declarations)
      member.function member.declaration member.code := by
  intro state graph
  obtain ⟨a, m, ext, same, kept, h, carried⟩ := graph.realize held
  refine ⟨a, m, same, h, ?_⟩
  intro args bound result final typed params exec targets related casts caller locals temps k tmp
  have ready := (lower h).tieHeld Program.GeneratedMainInlineHeader.identifiers.projection
  have checked := bodies (runtime.layers (MpzGhost.withMalloc a state.heap).headed)
  have tie : Invariant file.need codes (RouteStrings input.program)
      (MpzGhost.withMalloc a state.heap).headed a a state m :=
    ⟨{ ready.tied with
       byteSpace := fun w => carried byteSpace_fact (bytes w).1
       byteOwner := fun w => carried byteOwner_fact (bytes w).2 },
      carried (layoutFact .float) floats.1, carried (ownerFact .float) floats.2⟩
  obtain ⟨v, mem, w, traces, steps, extension, frame, after, _, word, type⟩ :=
    runFile (file := file) (base := base) (codes := codes) (root := a) (heap := state.heap)
      layout checked internal linked (runtime.contracts _) reads closed
      (List.mem_map_of_mem (f := Closing.Input.declaration) found)
      (checked.code found) (layout.lookup internal found) args state bound result final typed
      params exec reserved a m targets caller locals temps k tmp ready.relation
      ⟨ready.counts, tie⟩ h.reservedValid (later a m ext kept) related casts
  exact ⟨v, mem, w, traces, steps, extension, frame, after.withIds _, word, type⟩

/-- Construct the heap of every caller graph over the empty static world.
The only extra runtime operation has its registered push contract. -/
theorem graphRuns
    (layout : file.Layout floatTable value)
    (bodies : ∀ {target : Runtime.Interface} {ghost : MpzGhost}
      (layers : RouteLayers input.program target ghost true), file.Bodies floatTable bindings value
        (Source.Model.primsAt file.smallTags).applyClosure inline layers)
    (internal : file.functions = Closing.moduleFunctions file.members)
    (linked : functionAt input.program.input.definitions
      (LP64ClightContext.sourceIdentifier "lean_float_array_push") = some floatArrayPushEntry.fundef)
    (reads : file.need.floats = true) (closed : file.need.closures = false)
    (found : member ∈ file.members)
    (statics : file.module.statics = []) (cells : file.module.cells = [])
    (gives : Source.Model.ForeignAnswers) (base : MpzGhost → Runtime.Interface)
    (runtime : RouteRuntime input.program base (.tables gives) [floatArrayPushEntry])
    (codes : Name → Value) :
    GraphRuns codes input.program
      (fun entry heap => base
        (MpzGhost.withMalloc entry heap).headed)
      ((source file value).closeCallsAt file.globals file.declarations)
      member.function member.declaration member.code := by
  obtain ⟨initial, init, address, first, objects, world⟩ := input.emptyInitialWorld
  have started : StaticStart input.program (fun _ => False) first
      (GroundStatics.initialSourceOf first.sourceNext objects) initial :=
    ⟨[], [], [], address, objects, init, world, fun _ => False.elim, rfl⟩
  have absent : ∀ source obj,
      (GroundStatics.initialSourceOf first.sourceNext objects).heap source = some obj → False := by
    intro source obj lookup
    simp only [GroundStatics.initialSourceOf] at lookup
    split at lookup
    · next below =>
      obtain ⟨_, mem, _⟩ := world.2.2.2.2.2.2 source below
      cases mem
    · cases lookup
  refine ⟨initial, address, first, objects, init, world, fun digits =>
    onGraphs layout bodies internal linked reads closed found
      runtime (started.withDigits digits).heapHeld (fun h => h.of_all)
      (fun _ => ⟨fun _ _ h => (absent _ _ h).elim, fun _ _ h => (absent _ _ h).elim⟩)
      ⟨fun _ _ h => (absent _ _ h).elim, fun _ _ h => (absent _ _ h).elim⟩ ?_⟩
  intro a m _ _
  unfold CheckedTable.File.warm
  rw [statics, cells]
  exact Closing.emptyTables _ _ _ a m

end CertiLean.Tactic.Certify.ScalarPush
