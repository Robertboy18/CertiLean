/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.ProgramStates
public import CertiLean.Tactic.Certify.Built.ArgumentGraph
public import CertiLean.Tactic.Certify.Built.Inline
public import CertiLean.Tactic.Certify.Built.Writes

/-!
# The functions of closures supplied by a caller

`callerCodes names codes` gives a caller building an argument graph exactly the pointers of
`codes` whose functions are in `names`. This restricts only the construction of the source heap.
Its target layout and the program still use the original `codes`.

* `HeapGraph.Extended.callbacks` and `ArgumentGraph.callbacks` derive the names of every
  closure, including closures captured by other closures and those inside mutable objects.
* `World.call_callbacks` removes the calls of functions outside a closed world from an actual
  source run. It also proves the invariant again on return.
* `World.refines_constructed` applies the certificate of a member after any sequence of such
  calls and graph constructions. No step of the sequence assumes a C execution.
* `ClosedTerms.callbacks` proves the invariant for every object left by the initializers.
* `World.onGraphs` proves C returns for all members from one placement of an argument graph.
  `World.extendGraphs` also accepts a starting heap with initialized tables.
* `World.runGraphs` constructs all C arguments from the graph values and proves the parameter
  casts. The caller supplies only the source arguments and the terminating body call.

The arities and domains of applications are those of `MatchedApplyClosure`. As in
`World.refines_reached_member`, the refinement is for terminating source runs.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

namespace CertiLean.Runtime

/-- Every address is in scope. Thus any fields, arguments or locals are in scope, and even a
closure that the caller can reach only by following a shared reference has a name in `names`. -/
abbrev State.CallbacksIn (state : State) (names : Name → Prop) : Prop :=
  state.Within (fun _ => True) names

variable {names : Name → Prop} {state : State}

/-- The empty graph contains no closure. -/
theorem State.CallbacksIn.empty : State.empty.CallbacksIn names :=
  ⟨fun _ _ => trivial, fun _ _ _ => nofun, nofun⟩

/-- Allocation only has to check the new object's own code pointer. -/
theorem State.CallbacksIn.put (prior : state.CallbacksIn names) {object : HeapObject}
    (safe : ∀ ⦃name arity args⦄, object.payload = .closure name arity args → names name) :
    (state.allocate object).1.CallbacksIn names :=
  (prior.allocate ⟨fun value _ => value.in_all, safe⟩).1

/-- The caller condition of the world claim follows for any roots, including return values
of earlier calls and values stored by other threads. -/
theorem State.CallbacksIn.closuresOf (prior : state.CallbacksIn names) (roots : Value → Prop) :
    state.ClosuresOf roots names :=
  State.closuresOf_of_objects prior.objects fun value _ => value.in_all

end CertiLean.Runtime

namespace CertiLean.EndToEnd

open CertiLean.Runtime (State)

/-- Keep exactly the certified names in the code map used to construct a caller graph. -/
noncomputable def callerCodes (names : Name → Prop) (codes : Name → Value) (name : Name) : Value :=
  open Classical in if names name then codes name else .undefined

variable {codes : Name → Value} {names : Name → Prop} {start state : State}

/-- A graph may use this pointer precisely when the name is allowed and the original map
gives it the same block and offset. -/
theorem callerCodes_pointer {name : Name} {block : Block} {offset : Offset} :
    callerCodes names codes name = .pointer block offset ↔
      names name ∧ codes name = .pointer block offset := by
  unfold callerCodes
  split <;> simp_all

/-- Removing the name filter leaves a well-formed graph for the program's map. The proof of
each closure allocation also supplies the name invariant, unchanged by count stores. -/
theorem HeapGraph.callbacks (graph : HeapGraph (callerCodes names codes) start state)
    (first : start.CallbacksIn names) :
    HeapGraph codes start state ∧ state.CallbacksIn names := by
  induction graph with
  | empty => exact ⟨.empty, first⟩
  | array _ fits room values ih =>
    exact ⟨.array ih.1 fits room values, ih.2.put nofun⟩
  | ctor _ ready arity values sizes length ih =>
    exact ⟨.ctor ih.1 ready arity values sizes length, ih.2.put nofun⟩
  | closure _ fits few pointer values ih =>
    obtain ⟨allowed, actual⟩ := callerCodes_pointer.mp pointer
    refine ⟨.closure ih.1 fits few actual values, ih.2.put ?_⟩
    intro name arity args same
    cases same
    exact allowed
  | string _ text fits ih => exact ⟨.string ih.1 text fits, ih.2.put nofun⟩
  | number _ n ih => exact ⟨.number ih.1 n, ih.2.put nofun⟩
  | scalarArray _ small length room fits ih =>
    exact ⟨.scalarArray ih.1 small length room fits, ih.2.put nofun⟩
  | cell _ obj valid single payload values ih =>
    refine ⟨.cell ih.1 obj valid single payload values, ih.2.put ?_⟩
    intro name arity args same
    rw [same] at payload
    cases payload
  | share _ found single positive bound ih =>
    exact ⟨.share ih.1 found single positive bound, ih.2.references found _⟩

/-- Tasks, promises and external objects introduce no further closure code. Ordinary graph
chunks between them may capture or refer to any previous object. -/
theorem HeapGraph.Extended.callbacks
    (graph : HeapGraph.Extended (callerCodes names codes) start state)
    (first : start.CallbacksIn names) :
    HeapGraph.Extended codes start state ∧ state.CallbacksIn names := by
  induction graph with
  | empty => exact ⟨.empty, first⟩
  | ordinary _ more ih =>
    obtain ⟨ordinary, after⟩ := more.callbacks ih.2
    exact ⟨.ordinary ih.1 ordinary, after⟩
  | finished _ value counts ih => exact ⟨.finished ih.1 value counts, ih.2.put nofun⟩
  | pending task _ valid unfinished closure dependency deleted counts ih =>
    exact ⟨.pending task ih.1 valid unfinished closure dependency deleted counts, ih.2.put nofun⟩
  | promise _ found counts ih => exact ⟨.promise ih.1 found counts, ih.2.put nofun⟩
  | external _ cls data counts ih => exact ⟨.external ih.1 cls data counts, ih.2.put nofun⟩

/-- The array route also admits persistent count stores. They change neither a closure's
function nor its captured values. -/
theorem ArgumentGraph.callbacks (graph : ArgumentGraph (callerCodes names codes) state) :
    ArgumentGraph codes state ∧ state.CallbacksIn names := by
  induction graph with
  | empty => exact ⟨.empty, .empty⟩
  | array _ fit room ok ih => exact ⟨.array ih.1 fit room ok, ih.2.put nofun⟩
  | string _ text fit ih => exact ⟨.string ih.1 text fit, ih.2.put nofun⟩
  | ctor _ ready ok arity nw nb ih =>
    exact ⟨.ctor ih.1 ready ok arity nw nb, ih.2.put nofun⟩
  | closure _ fit ok few pointer ih =>
    obtain ⟨allowed, actual⟩ := callerCodes_pointer.mp pointer
    refine ⟨.closure ih.1 fit ok few actual, ih.2.put ?_⟩
    intro name arity args same
    cases same
    exact allowed
  | cell _ valid single contents ok ih =>
    refine ⟨.cell ih.1 valid single contents ok, ih.2.put ?_⟩
    intro name arity args same
    rw [same] at contents
    cases contents
  | big _ n ih => exact ⟨.big ih.1 n, ih.2.put nofun⟩
  | count _ found single n fit ih =>
    exact ⟨.count ih.1 found single n fit, ih.2.references found _⟩

namespace World

variable {need : RouteConfig} {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
  {ids : ProjectionHeaderClight.Identifiers} {w : World need base program ids}
  {foreign : Nat → SourceCalls} {f : RouteFunction}

/-- An outside call can have any behavior, but cannot use a name of the world. -/
def Apart (w : World need base program ids) (foreign : Nat → SourceCalls) : Prop :=
  ∀ depth ⦃name arguments state later result⦄,
    foreign depth name arguments state later result → ¬ w.Names name

/-- A caller may allocate a closure for any member, at its declared arity, without proving a
pointer lookup. The certificate supplies the pointer of the function through which `lean_apply_n`
calls it. -/
theorem closure (member : w.functions f) (named : w.Named codes)
    (graph : HeapGraph (callerCodes w.Names codes) start state) {args : List SourceValue}
    (fits : f.declaration.params.size < 2 ^ 16) (few : args.length < f.declaration.params.size)
    (values : ∀ value ∈ args, GraphValue state value) :
    HeapGraph (callerCodes w.Names codes) start
      (state.allocateClosure f.declaration.name f.declaration.params.size args).1 := by
  obtain ⟨_, _, found⟩ := (w.certified member).pointer (named member)
  exact .closure graph fits few (callerCodes_pointer.mpr ⟨⟨f, member, rfl⟩, found⟩) values

/-- A source call in the world can be replayed with no outside calls at any depth.
All closures left in the heap by the call are again closures of the world. -/
theorem call_callbacks (closed : w.Closed) (member : w.functions f) (apart : w.Apart foreign)
    {depth : Nat} {arguments : List SourceValue} {later : State} {result : SourceValue}
    (prior : state.CallbacksIn w.Names)
    (run : f.source.Call (w.callsWith foreign) depth arguments state later result) :
    f.source.Call w.calls depth arguments state later result ∧ later.CallbacksIn w.Names := by
  have cert := w.certified member
  have agree := w.calls_agree closed (closed member) apart (S := fun _ => True)
    (fun value _ => value.in_all) (fun _ _ value _ => value.in_all) depth
  obtain ⟨body, after, _⟩ := run.2.within (f.primitives_stepsWithin fun value _ => value.in_all)
    (closed member) agree cert.declared cert.isCode prior fun value _ => value.in_all
  exact ⟨⟨run.1, body⟩, after⟩

/-- Source histories of a closed-world caller. A caller may share existing objects, add new
argument graphs between calls, pass results back to the world, and change the order and nesting
depth of calls. The history contains no premise on the behavior of C callbacks. -/
inductive Constructed (w : World need base program ids) (codes : Name → Value) : State → Prop
  | empty : Constructed w codes .empty
  | arguments {s} (graph : ArgumentGraph (callerCodes w.Names codes) s) :
      Constructed w codes s
  | extend {s t} (before : Constructed w codes s)
      (graph : HeapGraph.Extended (callerCodes w.Names codes) s t) : Constructed w codes t
  | call {s t f foreign depth args result} (before : Constructed w codes s)
      (member : w.functions f) (apart : w.Apart foreign)
      (run : f.source.Call (w.callsWith foreign) depth args s t result) : Constructed w codes t

/-- The construction checks the origin of each allocated closure once. Calls preserve the
invariant even when outside functions have arbitrary behavior. -/
theorem Constructed.callbacks (closed : w.Closed) (made : w.Constructed codes state) :
    state.CallbacksIn w.Names := by
  induction made with
  | empty => exact .empty
  | arguments graph => exact graph.callbacks.2
  | extend _ graph ih => exact (graph.callbacks ih).2
  | call _ member apart run ih => exact (call_callbacks closed member apart ih run).2

/-- The next call of any member refines from every constructed source heap. This derives the
closure condition for the arguments, closed terms and values of other threads together. The
usual typing, warm tables and target memory conditions of the counted route remain. -/
theorem refines_constructed (closed : w.Closed) (named : w.Named codes)
    (member : w.functions f) (apart : w.Apart foreign) (depth : Nat) :
    RouteWarmModuleCallRefinesFrom (fun _ s => w.Constructed codes s)
      codes f.globals need (nestedRouteBase program base (depth + 1))
      (f.primitives.withApplyClosure
        (MatchedApplyClosure
          (gradedCalls f.primitives f.globals f.P f.built (w.callsWith foreign) depth)))
      w.Tables program ids f.P f.function f.declaration f.code :=
  fun entry heap args s bound result last made =>
    w.refines_reached_member closed named member apart depth entry heap args s bound result last
      ((made.callbacks closed).closuresOf _)

end World

end CertiLean.EndToEnd

/-!
## Closure origins after initialization

The check of a closed term lists every function that a static closure or an initializer can use.
We prove this for *all* objects of the heap produced by an actual initializer run. Thus an argument
graph can point back into that heap, even at an object the closed terms no longer reach. The
hypothesis `ClosedTerms.Reached` by itself allows unrelated code to add arbitrary objects and
would not suffice for this purpose.
-/

namespace CertiLean.EndToEnd

open CertiLean.EmitC.Simulation
open CertiLean.EmitC.ToClight
open CertiLean.Runtime (MarkCell)

variable {names : Name → Prop} {start state : CertiLean.Runtime.State} {terms : ClosedTerms}
  {items : List Surface.ExternalItem} {value : Name → SourceValue}

/-- A persistent mark changes no closure payload, including that of an object outside the
subgraph reached from the marked value. -/
theorem _root_.CertiLean.Runtime.MarkCell.callbacks {v : SourceValue}
    (mark : MarkCell v start state) (before : start.CallbacksIn names) :
    state.CallbacksIn names := by
  refine ⟨fun _ _ => trivial, ?_, fun _ x _ => x.in_all⟩
  intro address object _ found
  have same := mark.sameContents (fun _ => True) (address := address) (.root trivial)
  rw [found] at same
  obtain ⟨prior, old, eq⟩ := Option.map_eq_some_iff.mp same
  change prior.payload = object.payload at eq
  rw [← eq]
  exact before.objects trivial old

/-- Every closure in the entire initial heap has the function recorded by its shape. -/
theorem StaticPlan.callbacks {plan : StaticPlan} (sound : plan.Sound items)
    (closures : ∀ position ∈ plan.positions, ∀ cName arity fixed,
      plan.shape? position = some (.closure cName arity fixed) → names (plan.function cName)) :
    plan.state.CallbacksIn names := by
  refine ⟨fun _ _ => trivial, ?_, nofun⟩
  intro address object _ found
  obtain ⟨position, member, rfl⟩ :=
    StaticPlan.exists_address sound.nodup (plan.heapBelowNext _ _ found)
  obtain ⟨_, shape, static⟩ := sound.statics position member
  cases (StaticPlan.heap_address member static.shape_eq).symm.trans found
  exact static.sound.payload_in (fun _ _ => trivial)
    fun cName arity fixed same =>
      closures position member cName arity fixed (same ▸ static.shape_eq)

/-- Each initializer may use the other functions in its file. All functions it or its callees
partially apply are accounted for by the check. The cold read marks the result before the next
initializer starts. No condition on an external store is needed for the name invariant. -/
theorem ClosedTerms.initializers_callbacks (checked : terms.check = true)
    (held : ∀ name ∈ terms.held, names name)
    (switches : CellUnit → Source.Model.Externs × Bool) {units : List CellUnit}
    (listed : ∀ unit ∈ units, unit ∈ terms.units)
    (initial : start.CallbacksIn names)
    (run : InitializersRun value (units.map (CellUnit.switched switches)) start state) :
    state.CallbacksIn names := by
  induction units generalizing start with
  | nil =>
    rw [List.map_nil] at run
    cases run
    exact initial
  | cons unit units ih =>
    rw [List.map_cons] at run
    cases run with
    | cons source mark rest =>
      obtain ⟨own, calls⟩ := unit_of_check checked (listed unit List.mem_cons_self)
      have steps := Source.Model.routePrims_stepsWithin (switches unit).1 (switches unit).2
        (fun _ => True) names fun value _ => value.in_all
      have inside := Exec.within
        ((steps.withWarmCells (cells := Closing.tablesStored unit.pointers unit.cells value)
          fun _ found _ => found.in_all).closeCallsAt _ (P := unit.calls)
            (fun name m => held _ (calls name m)))
        source (fun name m => held _ (own name m)) (JoinEnv.papsIn_empty _) initial.enter
      exact ih (fun u m => listed u (List.mem_cons_of_mem _ m))
        (mark.callbacks (initial.leave inside.2.1)) rest

/-- In the heap left by the initializers, any object can be used in subsequent graph
construction. Both the starting statics and all later allocations have checked origins. -/
theorem ClosedTerms.callbacks (sound : terms.plan.Sound items) (checked : terms.check = true)
    (held : ∀ name ∈ terms.held, names name)
    (switches : CellUnit → Source.Model.Externs × Bool)
    (run : InitializersRun value (terms.units.map (CellUnit.switched switches))
      terms.plan.state state) :
    state.CallbacksIn names :=
  initializers_callbacks checked held switches (fun _ m => m)
    (StaticPlan.callbacks sound fun position member cName arity fixed found =>
      held _ (plan_of_check checked position member cName arity fixed found)) run

end CertiLean.EndToEnd

/-!
## C calls on argument graphs with certified callbacks

A single placement of a source heap works for every member of a closed world, at every nesting
depth and from every caller frame. The caller provides neither a C heap for the arguments nor
proofs that their callbacks run. `World.onGraphs` covers modules without closed terms.
`World.extendGraphs` extends a heap with initialized tables, keeping their reserved blocks.
-/

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime.Contract
open CertiLean.EmitC.Simulation
open CertiLean.Runtime (State)

variable {need : RouteConfig} {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
  {ids : ProjectionHeaderClight.Identifiers} {codes : Name → Value} {names : Name → Prop}
  {start state : State} {reserved : Block → Prop} {allocation first : BlockAllocation}
  {memory initial : Memory.State} {f : RouteFunction}

/-- The arrays of an `ArgumentGraph` contain object references. A byte writer's extra storage
obligations on scalar arrays are therefore vacuous. Extended graphs handle them by allocation. -/
theorem ArgumentGraph.byteStorage (graph : ArgumentGraph codes state)
    (allocation : BlockAllocation) (memory : Memory.State) :
    ByteStorage allocation state memory := by
  have absent : ∀ address obj, state.heap address = some obj →
      ∀ n c data, obj.payload ≠ .scalarArray 1 n c data := by
    induction graph with
    | empty => exact fun _ _ => nofun
    | cell _ _ _ payload _ ih =>
      refine forall_insert ih ?_
      intro n c data eq
      rw [eq] at payload
      cases payload
    | count _ found _ _ _ ih =>
      have same := ih _ _ found
      exact forall_insert ih same
    | _ => exact forall_insert (by assumption) (fun _ _ _ => nofun)
  exact ⟨fun a o h _ n c data bad => (absent a o h n c data bad).elim,
    fun a o h _ n c data bad => (absent a o h n c data bad).elim⟩

/-- Both forms of constructed input. A count can be made persistent in the array route, and
the extended route also covers scalar arrays, tasks, promises and external objects. -/
def CallerGraph (names : Name → Prop) (codes : Name → Value) (state : State) : Prop :=
  ArgumentGraph (callerCodes names codes) state ∨
    HeapGraph.Extended (callerCodes names codes) .empty state

/-- Check the closure names and place the graph using the same program map.
The original memory is arbitrary. Its blocks are preserved by construction. -/
theorem CallerGraph.place (graph : CallerGraph names codes state) (initial : Memory.State)
    (digits : DigitTable) :
    state.CallbacksIn names ∧
      ∃ allocation memory, allocation.digits = digits ∧
        Memory.State.PreservesReservedBlocks initial.validBlock initial memory ∧
        HeapHeld .all codes True initial.validBlock allocation state memory ∧
        ByteStorage allocation state memory := by
  rcases graph with arguments | extended
  · obtain ⟨full, callbacks⟩ := arguments.callbacks
    obtain ⟨a, m, same, kept, held⟩ := full.place digits initial
    exact ⟨callbacks, a, m, same, kept.preservesReservedBlocks (fun _ h => h), held,
      full.byteStorage a m⟩
  · obtain ⟨full, callbacks⟩ := extended.callbacks .empty
    have held : HeapHeld .all codes True initial.validBlock
        (BlockAllocation.entry initial.nextBlock digits) .empty initial :=
      ⟨rfl, rfl, ⟨nofun, nofun⟩, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => h, nofun⟩
    obtain ⟨a, m, _, same, kept, ready, carried⟩ := full.realize held
    exact ⟨callbacks, a, m, same, kept, ready, carried byteSpace_fact (fun _ _ => nofun),
      carried byteOwner_fact (fun _ _ => nofun)⟩

/-- Every terminating typed body call, including the calls of callbacks, returns to its C
caller with its result represented in the new memory. The arguments must be related to the
target words and cast to the parameter types, as in `GraphCalls`. -/
def RouteFunction.ReturnsAt (f : RouteFunction) (program : CheckedProgram)
    (base : MpzGhost → Runtime.Interface) (ids : ProjectionHeaderClight.Identifiers)
    (reserved : Block → Prop) (allocation : BlockAllocation) (state : State) (memory : Memory.State)
    (calls : Nat → SourceCalls) (depth : Nat) : Prop :=
  let runtime := nestedRouteBase program base (depth + 1)
    (MpzGhost.withMalloc allocation state.heap).headed
  ∀ args later result,
    BodyCall f.primitives f.globals f.P f.declaration f.code
      (gradedCalls f.primitives f.globals f.P f.built calls depth) args state later result →
    ∀ targets,
    allocation.ArgumentsRelation (nonvoidEntries f.declaration.params.toList args) targets →
    ArgumentsCasted program runtime memory (f.function.parameters.map Prod.snd) targets →
    ∀ caller locals temps k tmp,
      ClightCallReturns program runtime ids reserved reserved f.function targets caller locals
        temps k tmp memory allocation (GeneratedValueType · f.declaration.type) later result

/-- The actual graph layout supplies the complete counted tie, including storage needed by
byte writers. The separate caller condition may be proved by the graph's closure origins. -/
theorem RouteFunction.returnsAt {calls : Nat → SourceCalls} {depth : Nat}
    {callers : List SourceValue → State → Prop}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (runs : RouteWarmModuleCallRefinesFrom callers codes f.globals need
      (nestedRouteBase program base (depth + 1))
      (f.primitives.withApplyClosure
        (MatchedApplyClosure (gradedCalls f.primitives f.globals f.P f.built calls depth)))
      warm program ids f.P f.function f.declaration f.code)
    (prior : ∀ args, callers args state)
    (held : HeapHeld .all codes True reserved allocation state memory)
    (bytes : need.byteWrites = true → ByteStorage allocation state memory)
    (tables : warm reserved allocation memory) :
    f.ReturnsAt program base ids reserved allocation state memory calls depth := by
  rintro args later result ⟨typed, entry, last, bound, exec, rfl⟩ targets related casts
    caller locals temps k tmp
  have ready :=
    (held.of_all (need := need.toRouteNeeds) (strings := RouteStrings program)).tieHeld ids
  obtain ⟨v, m', w', traces, steps, ext, frame, after, _, value, kind⟩ :=
    runs allocation state.heap args state entry result last (prior args) typed bound exec reserved
      allocation memory targets caller locals temps k tmp ready.relation
      ⟨ready.counts, { ready.tied with
        byteSpace := fun writes => (bytes writes).1
        byteOwner := fun writes => (bytes writes).2 }⟩
      held.reservedValid tables related casts
  exact ⟨v, m', w', traces, steps, ext, frame, after, value, kind⟩

/-- A function without closed terms reads neither static pointers nor once cells. -/
def RouteFunction.NoTables (f : RouteFunction) : Prop :=
  f.pointers = [] ∧ f.cells = []

/-- Empty tables are ready at every layout. -/
theorem RouteFunction.NoTables.ready (none : f.NoTables) :
    f.Tables program reserved allocation memory := by
  unfold Tables
  rw [none.1, none.2]
  exact ⟨fun _ _ => StaticValues.placed_nil _ _ _ _ _, OnceStatics.warm_nil _ _ _ _ _⟩

namespace World

variable {w : World need base program ids}

/-- One layout for all members. The source may have arbitrary calls of other functions at
every depth. Their behavior imposes no C execution premise. -/
def ReturnsAt (w : World need base program ids) (reserved : Block → Prop)
    (allocation : BlockAllocation) (state : State) (memory : Memory.State) : Prop :=
  ∀ ⦃f⦄, w.functions f → ∀ foreign, w.Apart foreign → ∀ depth,
    f.ReturnsAt program base ids reserved allocation state memory (w.callsWith foreign) depth

/-- Once a graph has been laid out, the proof for a member uses only its certificate, the
tables and the closure names derived from the construction. -/
theorem returnsAt (closed : w.Closed) (named : w.Named codes) (prior : state.CallbacksIn w.Names)
    (held : HeapHeld .all codes True reserved allocation state memory)
    (bytes : need.byteWrites = true → ByteStorage allocation state memory)
    (tables : w.Tables reserved allocation memory) :
    w.ReturnsAt reserved allocation state memory := by
  intro f member foreign apart depth
  exact RouteFunction.returnsAt (w.refines_reached_member closed named member apart depth)
    (fun _ => prior.closuresOf _) held bytes tables

/-- Extend an initialized heap by any argument graph. Keep the old C blocks needed by the
world and obtain the C returns for every member at once. -/
theorem extendGraphs (closed : w.Closed) (named : w.Named codes)
    (prior : start.CallbacksIn w.Names)
    (held : HeapHeld .all codes True reserved first start initial)
    (bytes : need.byteWrites = true → ByteStorage first start initial)
    (tables : w.Tables reserved first initial)
    (graph : HeapGraph.Extended (callerCodes w.Names codes) start state) :
    ∃ allocation memory, first.Extends allocation ∧ allocation.digits = first.digits ∧
      Memory.State.PreservesReservedBlocks reserved initial memory ∧
      HeapHeld .all codes True reserved allocation state memory ∧
      w.ReturnsAt reserved allocation state memory := by
  obtain ⟨full, callbacks⟩ := graph.callbacks prior
  obtain ⟨a, m, ext, same, kept, ready, carried⟩ := full.realize held
  exact ⟨a, m, ext, same, kept, ready, returnsAt closed named callbacks ready (fun writes =>
    ⟨carried byteSpace_fact (bytes writes).1, carried byteOwner_fact (bytes writes).2⟩)
      (w.tables_transport _ _ _ _ _ tables ext kept)⟩

/-- From an empty source heap and any starting C memory, construct the target layout for every
argument graph of a world without closed terms. The same layout works at every callback depth,
including nested calls between functions from different C files. -/
theorem onGraphs (closed : w.Closed) (named : w.Named codes)
    (empty : ∀ ⦃f⦄, w.functions f → f.NoTables)
    (graph : CallerGraph w.Names codes state) (initial : Memory.State) (digits : DigitTable) :
    ∃ allocation memory, allocation.digits = digits ∧
      Memory.State.PreservesReservedBlocks initial.validBlock initial memory ∧
      HeapHeld .all codes True initial.validBlock allocation state memory ∧
      w.ReturnsAt initial.validBlock allocation state memory := by
  obtain ⟨callbacks, a, m, same, kept, held, bytes⟩ := graph.place initial digits
  exact ⟨a, m, same, kept, held, returnsAt closed named callbacks held (fun _ => bytes)
    (fun _ member => (empty member).ready)⟩

end World

end CertiLean.EndToEnd

/-!
## Passing arguments to a certified function

The pointer in the certificate and the held source heap determine the entire C argument list.
The closure calling convention also fixes every parameter cast, including when the function's
local variables have been renamed. The remaining hypotheses of `World.GraphRuns` refer only
to the source run and its arguments.
-/

namespace CertiLean.EndToEnd

open CertiLean.Runtime (State)

variable {need : RouteConfig} {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
  {ids : ProjectionHeaderClight.Identifiers} {codes : Name → Value} {state : State}
  {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
  {f : RouteFunction} {args : List SourceValue}

/-- The C word for a graph argument at this allocation. Tagged values keep their payload
and heap pointers use the block assigned to the source address. The scalar case makes
the function total. Graph arguments themselves are objects. -/
def GraphValue.target (allocation : BlockAllocation) : SourceValue → Value
  | .tagged n => .long (taggedWord n)
  | .heap address => .pointer (allocation.embedding address) Offset.zero
  | .scalar value => scalarValue value

/-- Every list of graph arguments is represented by its own words in the caller's heap. -/
theorem GraphValue.targets (values : ∀ v ∈ args, GraphValue state v)
    (held : HeapHeld .all codes True reserved allocation state memory) :
    allocation.ArgumentsRelation args (args.map (GraphValue.target allocation)) := by
  induction args with
  | nil => exact .nil
  | cons v vs ih =>
    refine .cons ?_ (ih fun x member => values x (List.mem_cons_of_mem _ member))
    cases values v List.mem_cons_self with
    | small fits => exact ⟨.tagged _ fits, trivial⟩
    | pointer found => exact held.pointer found

/-- A certified closure entry has only non-void object parameters. Its C calling convention
casts every represented argument to itself, independently of the names of the local variables. -/
theorem RouteFunction.Certified.arguments (cert : f.Certified need base program ids)
    (pointers : CodePointers program f.context codes)
    (typed : ParametersTyped f.declaration.params.toList args)
    {targets : List Value} (related : allocation.ArgumentsRelation args targets)
    (runtime : Runtime.Interface) (memory : Memory.State) :
    allocation.ArgumentsRelation (nonvoidEntries f.declaration.params.toList args) targets ∧
    ArgumentsCasted program runtime memory (f.function.parameters.map Prod.snd) targets := by
  obtain ⟨rename, _, code⟩ := cert.closureCode codes pointers
  rw [nonvoidEntries_of_nonvoid fun p member => (code.objects p member).2]
  have type : ClightSemantics.functionType f.function =
      ClosureApplicationRuntimeLayer.calleeFunctionType f.declaration.params.toList.length :=
    (fundefType_renameLocals rename (.internal f.function)).symm.trans code.type
  simp only [ClightSemantics.functionType, ClosureApplicationRuntimeLayer.calleeFunctionType,
    Clight.CType.function.injEq] at type
  rw [type.1]
  exact ⟨related, argumentsCasted_of_objects (fun p m => (code.objects p m).1) typed related⟩

namespace World

variable {w : World need base program ids}

/-- C returns from graph arguments. Only the source arguments and their terminating body
run are supplied. The words passed to C are determined by the graph allocation. -/
def GraphRuns (w : World need base program ids) (reserved : Block → Prop)
    (allocation : BlockAllocation) (state : State) (memory : Memory.State) : Prop :=
  ∀ ⦃f⦄, w.functions f → ∀ foreign, w.Apart foreign → ∀ depth,
    let runtime := nestedRouteBase program base (depth + 1)
      (MpzGhost.withMalloc allocation state.heap).headed
    ∀ args later result, (∀ v ∈ args, GraphValue state v) →
      BodyCall f.primitives f.globals f.P f.declaration f.code
        (gradedCalls f.primitives f.globals f.P f.built (w.callsWith foreign) depth)
        args state later result →
      ∀ caller locals temps k tmp,
        ClightCallReturns program runtime ids reserved reserved f.function
          (args.map (GraphValue.target allocation)) caller locals temps k tmp memory allocation
          (GeneratedValueType · f.declaration.type) later result

/-- At any graph placement, the certificate supplies every target cast and the graph supplies
every word. This works for initialized modules as well as those without closed terms. -/
theorem ReturnsAt.runs (returns : w.ReturnsAt reserved allocation state memory)
    (named : w.Named codes) (held : HeapHeld .all codes True reserved allocation state memory) :
    w.GraphRuns reserved allocation state memory := by
  intro f member foreign apart depth runtime args later result values body
  have related := GraphValue.targets values held
  obtain ⟨words, casts⟩ :=
    (w.certified member).arguments (named member) body.1 related runtime memory
  exact returns member foreign apart depth args later result body _ words casts

/-- A caller supplies only source values, a graph and terminating calls. The proof constructs
both the C heap and all the C arguments for each member, and proves the casts and C returns.
The graph layout can be shared by all callers and callback depths. -/
theorem runGraphs (closed : w.Closed) (named : w.Named codes)
    (empty : ∀ ⦃f⦄, w.functions f → f.NoTables)
    (graph : CallerGraph w.Names codes state) (initial : Memory.State) (digits : DigitTable) :
    ∃ allocation memory, allocation.digits = digits ∧
      Memory.State.PreservesReservedBlocks initial.validBlock initial memory ∧
      HeapHeld .all codes True initial.validBlock allocation state memory ∧
      w.GraphRuns initial.validBlock allocation state memory := by
  obtain ⟨a, m, same, kept, held, returns⟩ := onGraphs closed named empty graph initial digits
  exact ⟨a, m, same, kept, held, returns.runs named held⟩

end World

end CertiLean.EndToEnd
