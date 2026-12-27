/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Static.ByteArea
public import CertiLean.Tactic.Certify.Built.Statics

/-!
# Byte storage for calls on graphs

A held heap preserves storage for existing byte buffers and provides storage for
the caller's buffers while keeping the program tables reserved.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.ToClight

variable {codes : Name → Value} {globals : GlobalInfo} {need : RouteConfig}
  {base : MpzGhost → Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
  {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {program : CheckedProgram}
  {projectionIds : ProjectionHeaderClight.Identifiers}
  {P : List (Decl .impure)}
  {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
  {context : Direct.Context} {members : List Closing.Input}
  {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}

/-- The graph construction keeps the storage of every existing byte buffer
and provides storage for all the buffers of the caller. The reserved blocks
keep the program tables at the common entry to every call. -/
theorem RouteWarmModuleCallRefinesAt.onGraphsWith {layout : RouteNeeds} {strings : Prop}
    {reserved : Block → Prop} {start : CertiLean.Runtime.State}
    {first : BlockAllocation} {initial : Memory.State}
    (runs : RouteWarmModuleCallRefinesAt codes globals need base primitives warm program
      projectionIds P function declaration code)
    (held : HeapHeld layout codes strings reserved first start initial)
    (project : ∀ ⦃w s m⦄, HeapHeld layout codes strings reserved w s m →
      HeapHeld need.toRouteNeeds codes (RouteStrings program) reserved w s m)
    (bytes : need.byteWrites = true → ByteStorage first start initial)
    (later : ∀ a mem, first.Extends a → Memory.State.PreservesReservedBlocks reserved initial mem →
      warm reserved a mem) :
    GraphCalls layout strings codes reserved first.digits start program
      (fun entry entryHeap =>
        base (MpzGhost.withMalloc entry entryHeap).headed)
      (primitives.closeCallsAt globals P) function declaration code := by
  intro state graph
  obtain ⟨allocation, memory, ext, same, kept, h, carried⟩ := graph.realize held
  refine ⟨allocation, memory, same, h, ?_⟩
  intro args entry result final typed bound exec targets related casts caller locals temps k tmp
  have ready := (project h).tieHeld projectionIds
  obtain ⟨v, m', w', traces, steps, stepExt, frame, after, _, value, resultType⟩ :=
    runs allocation state.heap args state entry result final typed bound exec _ _ _
      targets
      caller locals temps k tmp ready.relation
      ⟨ready.counts, { ready.tied with
        byteSpace := fun w => carried byteSpace_fact (bytes w).1
        byteOwner := fun w => carried byteOwner_fact (bytes w).2 }⟩
      h.reservedValid (later _ _ ext kept) related casts
  exact ⟨v, m', w', traces, steps, stepExt, frame, after.withIds _, value, resultType⟩

/-- A graph from the full layout already has every ordinary reader permission. -/
theorem RouteWarmModuleCallRefinesAt.onGraphs
    {reserved : Block → Prop} {start : CertiLean.Runtime.State}
    {first : BlockAllocation} {initial : Memory.State}
    (runs : RouteWarmModuleCallRefinesAt codes globals need base primitives warm program
      projectionIds P function declaration code)
    (held : HeapHeld .all codes True reserved first start initial)
    (bytes : ByteStorage first start initial)
    (later : ∀ a mem, first.Extends a → Memory.State.PreservesReservedBlocks reserved initial mem →
      warm reserved a mem) :
    GraphCalls .all True codes reserved first.digits start program
      (fun entry entryHeap =>
        base (MpzGhost.withMalloc entry entryHeap).headed)
      (primitives.closeCallsAt globals P) function declaration code :=
  runs.onGraphsWith held (fun _ _ _ h => h.of_all) (fun _ => bytes) later

/-- At each source graph the byte storage proof completes the tie for a writer.
The same construction handles calls with and without incoming closures. -/
theorem RouteWarmModuleCallRefinesAt.graphRuns
    (runs : RouteWarmModuleCallRefinesAt codes globals need base primitives warm program
      projectionIds P function declaration code)
    (empty : ∀ a m, warm (fun _ => False) a m)
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program [] [] [] memory address allocation objects) :
    GraphRuns codes program
      (fun entry entryHeap =>
        base (MpzGhost.withMalloc entry entryHeap).headed)
      (primitives.closeCallsAt globals P) function declaration code := by
  obtain ⟨initial, init, address, first, objects, world⟩ := found
  have started : StaticStart program (fun _ => False) first
      (GroundStatics.initialSourceOf first.sourceNext objects) initial :=
    ⟨[], [], [], address, objects, init, world, fun _ => False.elim, rfl⟩
  refine ⟨initial, address, first, objects, init, world, fun digits =>
    runs.onGraphs (started.withDigits digits).heapHeld ?_ (fun _ _ _ _ => empty _ _)⟩
  have absent : ∀ source obj,
      (GroundStatics.initialSourceOf first.sourceNext objects).heap source = some obj → False := by
    intro source obj lookup
    simp only [GroundStatics.initialSourceOf] at lookup
    split at lookup
    · next below =>
      obtain ⟨_, member, _⟩ := world.2.2.2.2.2.2 source below
      cases member
    · cases lookup
  exact ⟨fun _ _ lookup => (absent _ _ lookup).elim, fun _ _ lookup => (absent _ _ lookup).elim⟩

/-- Establish byte storage from readback of the initial program, including
the packed width and the capacity of each persistent static byte array. -/
theorem RouteWarmModuleCallRefinesAt.staticGraphs
    {input : Closing.Input} {plan : StaticPlan} {names : List (Name × String)}
    (table : pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (values : value = plan.value input.programCertificate.surfaceUnit.items names)
    (sound : plan.Sound input.programCertificate.surfaceUnit.items)
    (coded : plan.CodesAt (Global.ofProgram input.program.input) codes)
    (reads : plan.readsCheck input.programCertificate.surfaceUnit.items names = true)
    (objects : Closing.Input.tableObjectsCheck members pointers = true)
    (runs : RouteWarmModuleCallRefinesAt codes globals need base primitives
      (Closing.TablesWarm members input.program.input pointers [] value)
      input.program projectionIds P function declaration code) :
    StaticGraphRuns codes input plan names
      (fun entry entryHeap =>
        base (MpzGhost.withMalloc entry entryHeap).headed)
      (primitives.closeCallsAt globals P) function declaration code := by
  subst pointers value
  obtain ⟨memory, init, allocation, worlds⟩ := input.staticWorld sound
  have world := worlds codes coded
  obtain ⟨placed, outside⟩ := input.staticWorld_placed init world reads
  have tie := world.writerTie (input := input) init ⟨.all, true⟩ True allocation.digits.ghost
  refine ⟨⟨memory, allocation, init, world, placed⟩, fun digits =>
    runs.onGraphs (first := allocation.withDigits digits) ?_ ⟨tie.byteSpace rfl, tie.byteOwner rfl⟩ ?_⟩
  · exact TieHeld.heapHeld (projectionIds := dispatcherIds)
      ⟨world.relation fun source below inside => (outside _ inside).2 source below rfl,
        world.countsReady 0, world.routeTie .all True digits.ghost⟩
      fun block inside => (outside block inside).1
  · intro a m ext kept
    have placed' := GroundStatics.placed_iff.mp placed
    refine Closing.tablesWarm_transport _ _ _ _ _ _ _ _ _ _ ?_ ext kept
    exact ⟨fun member h => placed'.placedAt (Closing.Input.of_tableObjectsCheck objects member h),
      nofun⟩

/-- Fix the program's table invariant before quantifying over calls of foreign closures. -/
theorem RouteClosuresModuleCallRefines.forGraphs {built : List Name}
    (runs : RouteClosuresModuleCallRefines need base program context projectionIds members
      pointers cells value globals built P function declaration code externs smallTags) :
    ∀ codes : Name → Value, CodePointers program context codes →
      ∀ (calls : Nat → SourceCalls) (depth : Nat),
        (∀ below ≤ depth, RouteForeignClosuresAt need base program projectionIds codes built
          (Closing.TablesWarm members program.input pointers cells value) (calls below) below) →
          RouteWarmModuleCallRefinesAt codes globals need
            (nestedRouteBase program base (depth + 1))
            (((Source.Model.routePrims externs smallTags).withWarmCells
              (Closing.tablesStored pointers cells value)).withApplyClosure
                (MatchedApplyClosure
                  (gradedCalls
                    ((Source.Model.routePrims externs smallTags).withWarmCells
                      (Closing.tablesStored pointers cells value))
                    globals P built calls depth)))
            (Closing.TablesWarm members program.input pointers cells value) program projectionIds
            P function declaration code :=
  fun codes pointed => runs codes pointed _ (Closing.tablesWarm_transport _ _ _ _ _)
    (Closing.tablesWarm_mono _ _ _ _ _) (fun _ _ _ held => held)

end CertiLean.EndToEnd
