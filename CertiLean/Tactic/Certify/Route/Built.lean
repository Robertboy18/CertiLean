/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Route.Closures
public import CertiLean.Tactic.Certify.Route.Object

/-!
# The counted route at every held heap

`ReachedFrom` and `CompleteFrom` reach the memories in which a caller placed closures and
constructor objects with the count 1. The claim here has no history of the memory: it asks that
every object of the heap is held at its block (`HeapHeld`), whatever its kind and its count, in the
parts that the certified bodies read.

* `BuiltMemory need codes program warm`: such a memory, at which the premise `warm` of the claim
  holds, for example that the once cells hold their values.
* `CallRunsIn memories after`: a Clight call runs from every world and memory of `memories` and
  returns in one of `after`. `CallRunsIn.mono` restricts the initial memories and widens the final ones.
* `BuiltRuns need codes warm`: the claim of a module at its built memories. A call from such a
  memory returns in one, in a world with the same table of digits. So the next call can start there, and it
  runs in the same runtime.
* `RouteWarmModuleCallRefinesAt.builtRuns` proves it from the claim of the counted route, and
  `RouteModuleCallRefinesOver.builtRuns`, `RouteTablesModuleCallRefinesOver.builtRuns`,
  `RouteBuiltModuleCallRefines.builtRuns` and `RouteClosuresModuleCallRefines.builtRuns` are its
  forms for the modules without closures, with closed terms, with closures and with applications of
  closures.
* `ReachedFrom.heapHeld`, `CompleteFrom.heapHeld`, `StaticStart.heapHeld`: the reached memories, the
  complete ones and the initial memory of a program have a held heap. So the claim at the built
  memories gives the one at the reached memories (`BuiltRuns.reachedRuns`).

All results hold for every program, code map and set of reserved blocks. No memory outside the class
is covered: `HeapHeld` says which layouts and counts it leaves out.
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

/-! ## Reached memories have a held heap -/

section Held

variable {need : RouteNeeds} {strings : Prop}
  {initial : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {program : CheckedProgram} {code : Name → Value} {reserved : Block → Prop}
  {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}

/-- A heap read through a particular number reader. All objects still satisfy the
state relation, counts and every enabled part of the route. The reader need not be
the allocation's digit table. -/
structure HeapHeldBy (reader : MpzGhost) (need : RouteNeeds) (code : Name → Value)
    (strings : Prop) (reserved : Block → Prop) (allocation : BlockAllocation)
    (state : CertiLean.Runtime.State) (memory : Memory.State) : Prop where
  held : ∀ ids, TieHeld ids reserved 0 (RouteTie need code strings reader allocation)
    allocation state memory
  reservedValid : ∀ block, reserved block → memory.validBlock block

/-- In a heap read through a headed ghost, every big integer has its header,
including the size word and permissions. No premise about its address is needed. -/
theorem HeapHeldBy.bigNumber {ghost : MpzGhost}
    (heap : HeapHeldBy ghost.headed need code strings reserved allocation state memory)
    {address : SourceAddress} {object : CertiLean.Runtime.HeapObject} {value : Int}
    (found : state.heap address = some object) (payload : object.payload = .mpz value) :
    MpzHeader memory (allocation.embedding address) := by
  have held := heap.held dispatcherIds
  exact held.tied.mpzHeaders _ _ _ found payload (held.relation.heapAddressBelow found)

/-- The sole extra requirement for the concrete heap is that its digit table
reads the mapped integers. The other heap objects impose no further conditions. -/
theorem HeapHeldBy.concrete_iff {reader : MpzGhost}
    (heap : HeapHeldBy reader need code strings reserved allocation state memory) :
    HeapHeld need code strings reserved allocation state memory ↔
      allocation.digits.ghost.Ties allocation state.heap memory := by
  refine ⟨fun h => (h.tieHeld dispatcherIds).tied.mpz.2, fun reads => ?_⟩
  have held := heap.held dispatcherIds
  have tied : RouteTie need code strings allocation.digits.ghost allocation allocation state memory :=
    { held.tied with mpz := ⟨.refl _, reads⟩ }
  exact TieHeld.heapHeld ⟨held.relation, held.counts, tied⟩ heap.reservedValid

/-- At the digit reader, the caller facts and the concrete object-by-object
invariant are equivalent, with the same switches and reserved blocks. -/
theorem heapHeldBy_digits_iff :
    HeapHeldBy allocation.digits.ghost need code strings reserved allocation state memory ↔
      HeapHeld need code strings reserved allocation state memory :=
  ⟨fun h => h.concrete_iff.mpr (h.held dispatcherIds).tied.mpz.2,
    fun h => ⟨h.tieHeld, h.reservedValid⟩⟩

/-- Reaching a new memory from arbitrary headed, framed readers keeps a single
such reader for the entire heap. Each start may use a different reader. -/
theorem ReachedFrom.heapHeldWith {projectionIds : ProjectionHeaderClight.Identifiers}
    (reached : ReachedFrom initial code reserved allocation state memory)
    (filled : need.scalars = true → ScalarHeapReady allocation state memory)
    (ready : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, initial allocation state memory →
        ClosureCallerReady projectionIds code allocation state memory reserved ∧
          ∀ block, reserved block → memory.validBlock block)
    (tied : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, initial allocation state memory →
        ∃ (framed : MpzGhost) (entry : BlockAllocation), framed.Framed ∧
          RouteTie { need with scalars := false } code strings framed.headed entry allocation state memory) :
    ∃ framed : MpzGhost, framed.Framed ∧
      HeapHeldBy framed.headed need code strings reserved allocation state memory := by
  obtain ⟨⟨relation, counts, _⟩, valid⟩ := reached.ready ready
  obtain ⟨_, ⟨reader, framed, rfl⟩, _, tie⟩ := reached.routeTieWith
    (fun _ r => ∃ reader : MpzGhost, reader.Framed ∧ r = reader.headed)
    (need := need) (strings := strings) filled ready fun start => by
      obtain ⟨reader, entry, framed, tie⟩ := tied start
      exact ⟨_, entry, ⟨reader, framed, rfl⟩, framed.headed, tie⟩
  refine ⟨reader, framed, fun ids => ⟨?_, counts, tie⟩, valid⟩
  exact { relation with constructors := fun address object _ _ _ found payload =>
    (relation.constructors address object _ _ _ found payload).anyIds ids }

/-- **A reached memory has a held heap**, when every start meets the caller conditions and the tie at the
ghost of its table of digits, but for the scalar areas. With `scalars` the scalar areas must be filled. -/
theorem ReachedFrom.heapHeld {projectionIds : ProjectionHeaderClight.Identifiers}
    (reached : ReachedFrom initial code reserved allocation state memory)
    (filled : need.scalars = true → ScalarHeapReady allocation state memory)
    (ready : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, initial allocation state memory →
        ClosureCallerReady projectionIds code allocation state memory reserved ∧
          ∀ block, reserved block → memory.validBlock block)
    (tied : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, initial allocation state memory →
        ∃ entry : BlockAllocation, RouteTie { need with scalars := false } code strings
          allocation.digits.ghost entry allocation state memory) :
    HeapHeld need code strings reserved allocation state memory :=
  have ⟨⟨relation, counts, _⟩, valid⟩ := reached.ready ready
  TieHeld.heapHeld ⟨relation, counts, reached.routeTie filled ready tied⟩ valid

/-- A memory reached from an initial memory with statics has a held heap. -/
theorem ClosureStaticReached.heapHeld
    (reached : ClosureStaticReached program code reserved allocation state memory)
    (filled : need.scalars = true → ScalarHeapReady allocation state memory) :
    HeapHeld need code strings reserved allocation state memory :=
  ReachedFrom.heapHeld reached filled (fun start => start.ready dispatcherIds)
    fun start => ⟨_, start.routeTie⟩

/-- **The initial memory of a program with statics has a held heap**, in every part. -/
theorem StaticStart.heapHeld (start : StaticStart program reserved allocation state memory) :
    HeapHeld need code strings reserved allocation state memory :=
  ClosureStaticReached.heapHeld (.start start) fun _ => start.scalarHeapReady

/-- **Every complete memory has a held heap** (`CompleteFrom`), in every part. -/
theorem CompleteFrom.heapHeld
    (complete : CompleteFrom program.composites (StaticStart program reserved) code reserved
      allocation state memory) :
    HeapHeld need code strings reserved allocation state memory :=
  have ready := fun {allocation state memory}
    (start : StaticStart program reserved allocation state memory) =>
      start.ready (code := code) dispatcherIds
  ClosureStaticReached.heapHeld (complete.reachedFrom ready) fun _ =>
    complete.scalarHeapReady ready

end Held

/-! ## Runs from one class of memories into another -/

/--
`CallRunsIn memories after program runtime function resultTyped arguments state finalState result`:
the Clight call of `function` in the model of the runtime `runtime allocation state.heap`, from
every set `reserved` of blocks, world and memory of `memories reserved` with the source state
`state`, with argument values related to `arguments` and cast to the parameter types, at every
caller frame, steps back to the caller with a value of `result` in the temporary. The final world
extends the first and has its table of digits, the final memory keeps the reserved blocks, and both are of
`after reserved` with the source state `finalState`.
-/
def CallRunsIn
    (memories after :
      (Block → Prop) → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (function : Clight.Function) (resultTyped : CertiLean.Runtime.Value → Prop)
    (arguments : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
    (argumentValues : List Value),
    memories reserved allocation state memory →
    allocation.ArgumentsRelation arguments argumentValues →
    ArgumentsCasted program (runtime allocation state.heap) memory
      (function.parameters.map Prod.snd) argumentValues →
    ∀ (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment
        (clightModel program (runtime allocation state.heap)))
      (callerTemps : ClightSemantics.TempEnvironment
        (clightModel program (runtime allocation state.heap)))
      (continuation : ClightSemantics.Continuation
        (clightModel program (runtime allocation state.heap)))
      (temporary : Clight.Ident),
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program (runtime allocation state.heap))
          (Clight1FunctionEntry program (runtime allocation state.heap))
          (.calling (.internal function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        finalAllocation.digits = allocation.digits ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        after reserved finalAllocation finalState finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        resultTyped result

section Runs

variable {program : CheckedProgram}
  {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
  {function : Clight.Function} {resultTyped : CertiLean.Runtime.Value → Prop}
  {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
  {result : CertiLean.Runtime.Value}

/-- A call that runs from a class of memories runs from a smaller one, into a larger one. -/
theorem CallRunsIn.mono
    {memories fewer after more :
      (Block → Prop) → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (before : ∀ {reserved allocation memory}, fewer reserved allocation state memory →
      memories reserved allocation state memory)
    (ends : ∀ {reserved allocation memory}, after reserved allocation finalState memory →
      more reserved allocation finalState memory)
    (runs : CallRunsIn memories after program runtime function resultTyped arguments state
      finalState result) :
    CallRunsIn fewer more program runtime function resultTyped arguments state finalState result :=
  fun reserved allocation memory values member related casted caller locals temps continuation
      temporary =>
    let ⟨value, finalMemory, finalAllocation, traces, steps, extension, same, frame, final, rest⟩ :=
      runs reserved allocation memory values (before member) related casted caller locals temps
        continuation temporary
    ⟨value, finalMemory, finalAllocation, traces, steps, extension, same, frame, ends final, rest⟩

end Runs

/-! ## The claim -/

/-- **The memories of the claim at built memories.** Every object of the heap of `state` is held at
its block, in the parts `need`, with the C functions `codes` of the closures, and with the bytes of
the strings when `program` defines the literals. The premise `warm` of the claim holds at the
reserved blocks. -/
def BuiltMemory (need : RouteNeeds) (codes : Name → Value) (program : CheckedProgram)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop) (reserved : Block → Prop)
    (allocation : BlockAllocation) (state : CertiLean.Runtime.State) (memory : Memory.State) :
    Prop :=
  HeapHeld need codes (RouteStrings program) reserved allocation state memory ∧
    warm reserved allocation memory

/-- `BuiltRuns need codes warm program runtime primitives function declaration code`: every
terminating run of `code` in the model of `primitives`, entered with arguments of the parameter
types of `declaration`, gives the Clight call of `function` from every memory of `BuiltMemory`, at
every set of reserved blocks, into one of `BuiltMemory`. The arguments of the call are related to
those of the run and cast to the parameter types. Nothing is said of a source run that does not
end. -/
def BuiltRuns (need : RouteNeeds) (codes : Name → Value)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop) (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface)
    (primitives : CertiLean.Runtime.Primitives) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
        (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model primitives) .empty entryState code
        (.returned result bodyState) →
    CallRunsIn (BuiltMemory need codes program warm) (BuiltMemory need codes program warm) program
      runtime function (GeneratedValueType · declaration.type)
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

section Claim

variable {codes : Name → Value} {globals : GlobalInfo} {need : RouteNeeds}
  {base : MpzGhost → Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
  {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {program : CheckedProgram}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
  {context : Direct.Context} {members : List Closing.Input}
  {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
  {externs : Source.Model.Externs} {smallTags : Bool}

/-- **The claim of the counted route at every built memory**, from the claim under the tie, when the
premise `warm` passes to later worlds. A held heap has all that the bodies ask of the caller
(`HeapHeld.tieHeld`), and the counts and the tie after the call give a held heap again, in the last world
with the table of digits of the first one (`TieHeld.heapHeld`). For every need, base runtime, table of
arities, module, function and body. -/
theorem RouteWarmModuleCallRefinesAt.builtRuns
    (refines : RouteWarmModuleCallRefinesAt codes globals need base primitives warm program
      projectionIds P function declaration code)
    (transport : WarmTransport warm) :
    BuiltRuns need codes warm program
      (fun entry entryHeap =>
        base (MpzGhost.withMalloc entry entryHeap).headed)
      (primitives.closeCallsAt globals P) function declaration code := by
  intro arguments state entryState result bodyState typed bound execution reserved allocation memory
    argumentValues ⟨held, warmed⟩ related casted caller callerLocals callerTemps continuation
    temporary
  obtain ⟨relation, counts, tied⟩ := held.tieHeld projectionIds
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final, holds,
      rest⟩ :=
    refines allocation state.heap arguments state entryState result bodyState typed bound execution
      reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation ⟨counts, tied⟩ held.reservedValid warmed related casted
  exact ⟨resultValue, finalMemory, finalAllocation.withDigits allocation.digits, traces, steps, extension,
    rfl, frame, ⟨TieHeld.heapHeld ⟨final, holds.1, holds.2⟩ fun block inside =>
        frame.validBlock (held.reservedValid block inside),
      transport _ _ _ _ _ warmed extension frame⟩, rest⟩

/-- The claim of a module without closures and closed terms at every built memory and code map: the
memory has no premise but the held heap. -/
theorem RouteModuleCallRefinesOver.builtRuns
    (refines : RouteModuleCallRefinesOver need base program projectionIds P function declaration
      code externs smallTags) (codes : Name → Value) :
    BuiltRuns need codes (fun _ _ _ => True) program
      (fun entry entryHeap =>
        base (MpzGhost.withMalloc entry entryHeap).headed)
      ((Source.Model.routePrims externs smallTags).closeCalls P) function declaration code :=
  (refines.warm codes).builtRuns fun _ _ _ _ _ _ _ _ => trivial

/-- The claim of a module with closed terms at every built memory and code map, at which the statics
are placed and the once cells filled. -/
theorem RouteTablesModuleCallRefinesOver.builtRuns
    (refines : RouteTablesModuleCallRefinesOver need base program projectionIds members pointers
      cells value P function declaration code externs smallTags) (codes : Name → Value) :
    BuiltRuns need codes (Closing.TablesWarm members program.input pointers cells value) program
      (fun entry entryHeap =>
        base (MpzGhost.withMalloc entry entryHeap).headed)
      (((Source.Model.routePrims externs smallTags).withWarmCells
        (Closing.tablesStored pointers cells value)).closeCalls P) function declaration code :=
  (refines codes).builtRuns (Closing.tablesWarm_transport _ _ _ _ _)

/-- The claim of a module that builds closures and applies none at every built memory, at the code
maps with the pointers of its program. -/
theorem RouteBuiltModuleCallRefines.builtRuns
    (refines : RouteBuiltModuleCallRefines need base program context projectionIds members pointers
      cells value globals P function declaration code externs smallTags) :
    ∀ codes : Name → Value, CodePointers program context codes →
      BuiltRuns need codes (Closing.TablesWarm members program.input pointers cells value) program
        (fun entry entryHeap =>
          base (MpzGhost.withMalloc entry entryHeap).headed)
        (((Source.Model.routePrims externs smallTags).withWarmCells
          (Closing.tablesStored pointers cells value)).closeCallsAt globals P) function declaration
        code :=
  fun codes pointed => (refines codes pointed).builtRuns (Closing.tablesWarm_transport _ _ _ _ _)

/-- The claim of a module that builds and applies closures at every built memory, at the code maps
with the pointers of its program, for all calls of the closures of other functions than `built` that
meet `RouteForeignClosuresAt`, and every nesting depth of the applications. -/
theorem RouteClosuresModuleCallRefines.builtRuns {built : List Name}
    (refines : RouteClosuresModuleCallRefines need base program context projectionIds members
      pointers cells value globals built P function declaration code externs smallTags) :
    ∀ codes : Name → Value, CodePointers program context codes →
      ∀ (calls : Nat → SourceCalls) (depth : Nat),
        (∀ below ≤ depth, RouteForeignClosuresAt need base program projectionIds codes built
          (Closing.TablesWarm members program.input pointers cells value) (calls below) below) →
            BuiltRuns need codes (Closing.TablesWarm members program.input pointers cells value)
              program
              (fun entry entryHeap =>
                nestedRouteBase program base (depth + 1)
                  (MpzGhost.withMalloc entry entryHeap).headed)
              ((((Source.Model.routePrims externs smallTags).withWarmCells
                (Closing.tablesStored pointers cells value)).withApplyClosure
                  (MatchedApplyClosure
                    (gradedCalls
                      ((Source.Model.routePrims externs smallTags).withWarmCells
                        (Closing.tablesStored pointers cells value))
                      globals P built calls depth))).closeCallsAt globals P) function declaration
              code :=
  fun codes pointed calls depth foreign =>
    (refines codes pointed _ (Closing.tablesWarm_transport _ _ _ _ _)
      (Closing.tablesWarm_mono _ _ _ _ _) (fun _ _ _ held => held) calls depth foreign).builtRuns
        (Closing.tablesWarm_transport _ _ _ _ _)

/-- **The claim at the built memories gives the claim at the reached memories**, at the same runtime
and primitives, when the caller premise `held` of the reached memories gives `warm` and, with reads
of scalar fields, the filled scalar areas (`ReachedPremise`). -/
theorem BuiltRuns.reachedRuns
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Runtime.Interface}
    {held :
      CertiLean.Runtime.State → (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (runs : BuiltRuns need codes warm program runtime primitives function declaration code)
    (premise : ReachedPremise need warm held)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    CountedStaticReachedRunsAt codes program runtime projectionIds primitives
      (nonvoidEntries declaration.params.toList) held function declaration code :=
  fun arguments state entryState result bodyState typed bound execution
      reserved allocation memory values reached holds related casted caller locals temps continuation
      temporary =>
    -- The caller gives reachability and its premise separately. Together they imply
    -- membership in the initial class. Forget the extra fields of the final held heap.
    let ⟨value, finalMemory, finalAllocation, traces, steps, extension, _, frame, final, rest⟩ :=
      runs arguments state entryState result bodyState typed bound execution reserved allocation
        memory values ⟨ClosureStaticReached.heapHeld reached fun on => premise.filled on holds,
          premise.warmed holds⟩ related casted caller locals temps continuation temporary
    ⟨value, finalMemory, finalAllocation, traces, steps, extension, frame, final.1.relation projectionIds,
      rest⟩

end Claim

end CertiLean.EndToEnd
