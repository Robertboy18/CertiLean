/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Directory.File
public import CertiLean.Tactic.Certify.Directory.Install
public import CertiLean.Tactic.Certify.CheckedTable.AtGraph

/-!
# Callers that build their path after runtime initialization

Install the persistent empty array before constructing a caller graph.
The program retains all earlier globals and once cells. The caller can
build strings, arrays, closures and opaque objects. The same block serves
every empty listing, including in the recursive calls.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead

open Lean Lean.Compiler.LCNF CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model.DirectoryRead

variable {input : Closing.Input} {file : CheckedTable.File input} {member : Closing.Input}
  {root : SourceAddress} {slot : Block} {value : Name → SourceValue}
  {codes : Name → Value} {ordinary : List Contract.Entry}
  {reserved : Block → Prop} {a : BlockAllocation} {s : CertiLean.Runtime.State}
  {m : Memory.State}

/-- At a realized graph, apply ordinary first-order code directly and
quantify over the actual callbacks only for a higher-order body. -/
def Calls (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) (root : SourceAddress) (slot : Block)
    (value : Name → SourceValue) (codes : Name → Value)
    (reserved : Block → Prop) (a : BlockAllocation) (s : CertiLean.Runtime.State)
    (m : Memory.State) : Prop :=
  ∀ (gives : Source.Model.ForeignAnswers) (base : MpzGhost → Runtime.Interface),
    RouteRuntime input.program base (.tables gives) (ordinary ++ entries slot gives) →
    if file.need.closures then
      CodePointers input.program (input.resolved.context input.runtime) codes →
      ∀ (calls : SourceCalls) (depth : Nat),
        file.Callbacks value base codes calls depth →
        CheckedTable.File.AtGraph member input.program
          (nestedRouteBase input.program base (depth + 1) (MpzGhost.withMalloc a s.heap).headed)
          ((file.source (full root gives) value (MatchedApplyClosure calls) gives).closeCallsAt
            file.globals file.declarations) reserved a s m
    else
      CheckedTable.File.AtGraph member input.program (base (MpzGhost.withMalloc a s.heap).headed)
        ((source file root value gives).closeCallsAt file.globals file.declarations)
        reserved a s m

/-- The entry has the checked file's warm globals. The persistent root,
its slot and every argument graph are constructed by the theorem. -/
def GraphRuns (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) : Prop :=
  ∀ (value : Name → SourceValue),
    (∀ e ∈ file.module.cells, GeneratedValueType (value e.1) e.2.1) →
    ∀ codes reserved a s m,
    HeapHeld .all codes True reserved a s m →
    (file.need.byteWrites = true → ByteStorage a s m) →
    file.warm value reserved a m →
    ∃ after, m.PreservesExistingBlocks after ∧
      HeapHeld .all codes True reserved a.extend (installed s) after ∧
      Root (installed s) s.next ∧
      ∀ state, HeapGraph.Extended codes (installed s) state →
        ∃ later memory, a.extend.Extends later ∧ later.digits = a.digits ∧
          Memory.State.PreservesReservedBlocks reserved m memory ∧
          HeapHeld .all codes True reserved later state memory ∧
          Placed s.next m.nextBlock later ∧
          Calls file member ordinary s.next m.nextBlock value codes reserved later state memory

/-- The file facts common to all argument graphs, independent of the source
address of the root, the target block and the chosen answers. -/
structure Verified (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) : Prop where
  inline : input.inlineClosure = true
  layout : ∀ root gives value,
    (∀ e ∈ file.module.cells, GeneratedValueType (value e.1) e.2.1) →
      file.Layout (full root gives) value
  bodies : ∀ root gives value apply {target : Runtime.Interface} {ghost : MpzGhost}
      (layers : RouteLayers input.program target ghost true),
    file.Bodies (full root gives) bindings value apply inline layers
  linked : Linked input.program file.need
  maps : ∀ gives slot (base : MpzGhost → Runtime.Interface),
    RouteRuntime input.program base (.tables gives) (ordinary ++ entries slot gives) →
    ExternsUnit gives file.need base input file.members file.excluded ∧
      RouteFunctions file.need true input.program base
        Program.GeneratedMainInlineHeader.identifiers.projection file.declarations file.functions
  found : member ∈ file.members
  lookup : file.functions member.declaration.name = some member.function

/-- The realized graph supplies the tie, counts, and memory relation at
the same allocation at which the primitive's placement was proved. -/
theorem Verified.callsOn (v : Verified file member ordinary)
    (typed : ∀ e ∈ file.module.cells, GeneratedValueType (value e.1) e.2.1)
    (held : HeapHeld file.need.toRouteNeeds codes (RouteStrings input.program) reserved a s m)
    (bytes : file.need.byteWrites = true → ByteStorage a s m)
    (warm : file.warm value reserved a m) (loc : Placed root slot a) :
    Calls file member ordinary root slot value codes reserved a s m := by
  intro gives base runtime
  obtain ⟨tables, map⟩ := v.maps gives slot base runtime
  have contracts := runtime.part (List.subset_append_right ordinary (entries slot gives))
  have layout := v.layout root gives value typed
  have found := List.mem_map_of_mem (f := Closing.Input.declaration) v.found
  split
  · intro pointers calls depth callbacks
    have layers := RouteLayers.nested runtime.layers (depth + 1)
      (MpzGhost.withMalloc a s.heap).headed
    have checked := v.bodies root gives value (MatchedApplyClosure calls) layers
    refine CheckedTable.File.atGraphOn (file := file) (member := member)
      (T := full root gives) (gives := gives) (apply := MatchedApplyClosure calls)
      (base := nestedRouteBase input.program base (depth + 1)) held bytes warm ?_
    intro args entry result final
    exact runMember layout checked v.linked loc (nestedRouteBase_contracts contracts _ _)
      ⟨nestedRouteBase_contracts tables.contracts _, nestedRouteBase_contracts tables.arrays _,
        tables.defined, tables.outside⟩
      (map.nested (externs := .tables gives) _) pointers callbacks found (checked.code v.found) v.lookup
      args s entry result final
  · rename_i no
    have checked := v.bodies root gives value (Source.Model.primsAt file.smallTags).applyClosure
      (runtime.layers (MpzGhost.withMalloc a s.heap).headed)
    refine CheckedTable.File.atGraphOn (file := file) (member := member)
      (T := full root gives) (gives := gives) (apply := (Source.Model.primsAt file.smallTags).applyClosure)
      (base := base) held bytes warm ?_
    intro args entry result final
    exact runFile layout checked v.linked loc (contracts _) tables map
      (Bool.eq_false_iff.mpr no) found (checked.code v.found) v.lookup
      args s entry result final

/-- Specialize a call to a graph carrying all layout facts. -/
theorem Verified.calls (v : Verified file member ordinary)
    (typed : ∀ e ∈ file.module.cells, GeneratedValueType (value e.1) e.2.1)
    (held : HeapHeld .all codes True reserved a s m)
    (bytes : file.need.byteWrites = true → ByteStorage a s m)
    (warm : file.warm value reserved a m) (loc : Placed root slot a) :
    Calls file member ordinary root slot value codes reserved a s m :=
  v.callsOn typed held.of_all bytes warm loc

/-- The placement and every caller graph at a specified layout, starting
from a particular heap and memory. -/
def Constructed (file : CheckedTable.File input) (member : Closing.Input)
    (ordinary : List Contract.Entry) (layout : RouteNeeds) (strings : Prop)
    (value : Name → SourceValue) (codes : Name → Value) (reserved : Block → Prop)
    (a : BlockAllocation) (s : CertiLean.Runtime.State) (m : Memory.State) : Prop :=
    ∃ after, m.PreservesExistingBlocks after ∧
      HeapHeld layout codes strings reserved a.extend (installed s) after ∧
      Root (installed s) s.next ∧
      ∀ state, HeapGraph.Extended codes (installed s) state →
        ∃ later memory, a.extend.Extends later ∧ later.digits = a.digits ∧
          Memory.State.PreservesReservedBlocks reserved m memory ∧
          HeapHeld layout codes strings reserved later state memory ∧
          Placed s.next m.nextBlock later ∧
          Calls file member ordinary s.next m.nextBlock value codes reserved later state memory

/-- Installing the root and constructing the graph preserve the starting
layout. The call needs only the file's own part of it. -/
theorem Verified.construct (v : Verified file member ordinary)
    {layout : RouteNeeds} {strings : Prop}
    (typed : ∀ e ∈ file.module.cells, GeneratedValueType (value e.1) e.2.1)
    (held : HeapHeld layout codes strings reserved a s m)
    (bytes : file.need.byteWrites = true → ByteStorage a s m)
    (warm : file.warm value reserved a m)
    (restrict : ∀ {w st mem}, HeapHeld layout codes strings reserved w st mem →
      HeapHeld file.need.toRouteNeeds codes (RouteStrings input.program) reserved w st mem) :
    Constructed file member ordinary layout strings value codes reserved a s m := by
  obtain ⟨after, kept, first, placed, carry⟩ := installOn held
  refine ⟨after, kept, first, installed_root s, ?_⟩
  intro state graph
  obtain ⟨later, memory, ext, same, preserved, final, carried⟩ := graph.realize first
  have stable := (kept.preservesReservedBlocks held.reservedValid).trans preserved
  have loc := placed.later ext
  refine ⟨later, memory, ext, same, stable, final, loc, v.callsOn typed (restrict final) ?_ ?_ loc⟩
  · intro on
    have stored := carry (bytes on)
    exact ⟨carried byteSpace_fact stored.1, carried byteOwner_fact stored.2⟩
  · exact Closing.tablesWarm_transport _ _ _ _ _ _ _ _ _ _ warm
      ((BlockAllocation.extend_extends _).trans ext) stable

/-- Realize the runtime root first. Every graph over it preserves the
warm data and the placement, including graphs with opaque objects. -/
theorem Verified.graphRuns (v : Verified file member ordinary) : GraphRuns file member ordinary := by
  intro value typed codes reserved a s m held bytes warm
  exact v.construct typed held bytes warm (fun h => h.of_all)

end CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead
