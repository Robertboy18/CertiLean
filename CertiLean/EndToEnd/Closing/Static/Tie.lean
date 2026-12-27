/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.CodePointers
public import CertiLean.EndToEnd.Closing.Static.World
public import CertiLean.Tactic.Certify.Route.Reached

/-!
# The counted route starts at the world of the statics

The tie of the counted route (`RouteTie`) at the initial memory of a program that holds all its
statics (`StaticWorld`), of every kind: strings, constructors with object fields, `size_t` fields
and scalar bytes, arrays, closures and byte arrays.

* `RouteTie.of_objects`: the tie of a state whose every object meets the conditions of the tie at
  its block (`RouteTie.Fresh`), for every state, memory and world.
* `StaticHeld.fresh`: a static at its block meets them, at every `need`, code map and ghost: a
  constructor static has all its scalar bytes from the start, so `scalars` asks nothing more.
* `StaticWorld.routeTie`: the tie at the world of the statics.
* `StaticPlan.Named`: the function table of a context gives each function of a closure static its C
  function; then every code map with the code pointers of the program (`CodePointers`) gives the
  closures their code (`StaticPlan.Named.codesAt`).
* `Closing.Input.staticWorld_routeTie`: **the initial memory of every closing input holds every
  static of a sound plan, tied**: there is one world of the statics, and at every code map with the
  code pointers of the program it meets the caller conditions of the claims and the tie of the
  counted route.
* `StaticPlan.Start`, `StaticPlan.Start.routeTie`: the start of the reached memories at the world of
  the statics (`ReachedFrom`), and the tie at every memory reached from it.

All results hold for every program and every plan of its statics.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- **The tie of a counted body from its objects.** When every object of the heap of `state` meets
the conditions of the tie at the block of its address (`RouteTie.Fresh`), the tie holds, with the
world itself as the entry. For every `need`, code map and ghost. With byte writes enabled,
the per-object proofs must also supply each buffer's capacity and any counted storage. -/
theorem RouteTie.of_objects {need : RouteConfig} {code : Lean.Name → Value} {strings : Prop}
    {ghost : MpzGhost} {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State}
    (objects : ∀ source object, state.heap source = some object →
      RouteTie.Fresh need code strings ghost allocation object memory
        (allocation.embedding source)) :
    RouteTie need code strings ghost allocation allocation state memory where
  mpz := ⟨.refl _, fun source object value _ found payload =>
    (objects source object found).mpz value payload⟩
  released := fun on =>
    .of_releasedHeap (fun source object found => (objects source object found).released on) _ _
  scalarHeaders := fun on source object kind found selected counted _ =>
    (objects source object found).scalarHeaders on kind selected (counted rfl)
  closureHeap := fun on source object function arity fixed found payload =>
    (objects source object found).closureHeap on function arity fixed payload
  others := fun on source object found other valid =>
    (objects source object found).others on other valid
  scalarHeap := fun on source object fields usizes bytes found payload =>
    (objects source object found).scalarHeap on fields usizes bytes payload
  reads := fun on =>
    ⟨fun source object size capacity elements found payload =>
        ((objects source object found).reads on).1 size capacity elements payload,
      fun used =>
        ⟨fun source object size capacity length bytes found payload =>
            (((objects source object found).reads on).2 used).1 size capacity length bytes payload,
          fun source object value closure found payload =>
            (((objects source object found).reads on).2 used).2 value closure payload⟩⟩
  floatArrays := fun on source object found => (objects source object found).floatArrays on
  byteSpace := fun on source object found _ => (objects source object found).byteSpace on
  byteOwner := fun on source object found counted =>
    (objects source object found).byteOwner on (counted rfl)
  byteArrays := fun on source object found => (objects source object found).byteArrays on
  stringCaps := fun drops writing source object found _ =>
    (objects source object found).stringCaps drops writing
  stringAreas := fun drops writing source object found counted =>
    (objects source object found).stringAreas drops writing (counted rfl)
  arrayWrites := fun on source object found counted =>
    (objects source object found).arrayWrites on (counted rfl)
  externals := fun on source object found _ => (objects source object found).externals on
  cellWrites := fun on source object found counted =>
    (objects source object found).cellWrites on (counted rfl)
  tasks := fun on source object found => (objects source object found).tasks on

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.ToClight

/-- **A static at its block meets the conditions of the tie**, for every kind, at every `need` and
ghost and with or without the strings. -/
theorem StaticHeld.fresh {codes : Name → Value} {allocation : BlockAllocation}
    {memory : Memory.State} {block : Block} {object : CertiLean.Runtime.HeapObject}
    (held : StaticHeld codes allocation memory block object) (need : RouteNeeds) (strings : Prop)
    (ghost : MpzGhost) :
    RouteTie.Fresh need codes strings ghost allocation object memory block := by
  cases held with
  | string text holds cap =>
    exact
      { released := fun _ => .of_count?_eq_none rfl
        scalarHeaders := fun _ _ _ counted => absurd rfl counted
        stringCaps := fun _ _ _ _ _ _ payload => by cases payload; exact cap
        stringAreas := fun _ _ counted => absurd rfl counted
        others := fun _ _ valid => .of_stringRep valid holds
        reads := fun _ => ⟨nofun, fun _ => ⟨fun _ _ _ _ payload => by
          cases payload
          exact ⟨text, rfl, CertiLean.Source.Claim.stringRep_object holds⟩, nofun⟩⟩ }
  | constructor represented scalars =>
    exact
      { released := fun _ => .of_count?_eq_none rfl
        scalarHeap := fun _ _ _ _ payload => by cases payload; exact scalars }
  | array values held related tag =>
    exact
      { released := fun _ => .of_count?_eq_none rfl
        others := fun _ _ _ => tag
        reads := fun _ => ⟨fun _ _ _ payload => by
          cases payload
          exact ⟨values, held, related⟩, fun _ => ⟨nofun, nofun⟩⟩
        arrayWrites := fun _ counted => absurd rfl counted
        tasks := fun _ counted => absurd rfl counted }
  | closure related =>
    exact
      { released := fun _ => .of_count?_eq_none rfl
        closureHeap := fun _ _ _ _ payload => by cases payload; exact related
        others := fun _ _ _ => related.headerTag (by decide) }
  | byteArray held tag =>
    exact
      { released := fun _ => .of_count?_eq_none rfl
        scalarHeaders := fun _ _ _ counted => absurd rfl counted
        others := fun _ _ _ => tag
        byteSpace := fun on => absurd on Bool.false_ne_true
        byteOwner := fun on => absurd on Bool.false_ne_true
        byteArrays := fun _ _ _ _ same => by cases same; exact held }

/-- **The tie of the counted route holds at the world of the statics**, at every `need` and ghost
and with or without the strings. -/
theorem StaticWorld.routeTie {program : Clight.ProgramInput} {items : List Surface.ExternalItem}
    {codes : Name → Value} {plan : StaticPlan} {allocation : BlockAllocation}
    {memory : Memory.State} (world : StaticWorld program items codes plan allocation memory)
    (need : RouteNeeds) (strings : Prop) (ghost : MpzGhost) :
    RouteTie need codes strings ghost allocation allocation plan.state memory :=
  .of_objects fun source _ found => by
    obtain ⟨below, rfl⟩ := world.lookup found
    exact (world.held source below).fresh need strings ghost

/-- The function table of `context` gives the Lean name of the function of each closure of the plan
its C function: the emitter can name it in a partial application
(`PartialApplicationSourceFunction`). -/
def StaticPlan.Named (plan : StaticPlan) (context : Direct.Context) : Prop :=
  ∀ position ∈ plan.positions, ∀ cName arity fixed,
    plan.shape? position = some (.closure cName arity fixed) →
      ∃ (info : Direct.FunctionInfo)
        (source : PartialApplicationSourceFunction context LP64ClightContext.context
          (plan.function cName) info),
        source.identifier = LP64ClightContext.sourceIdentifier cName

/-- Every code map with the code pointers of the program gives the functions of the closures of a
named plan their code. -/
theorem StaticPlan.Named.codesAt {plan : StaticPlan} {context : Direct.Context}
    (named : plan.Named context) {program : CheckedProgram} {codes : Name → Value}
    (pointers : CodePointers program context codes) :
    plan.CodesAt (Global.ofProgram program.input) codes := by
  intro position member cName arity fixed target shape_eq symbol
  obtain ⟨info, source, identifier_eq⟩ := named position member cName arity fixed shape_eq
  exact pointers source target (identifier_eq ▸ symbol)

/-- **The initial memory of every closing input holds every static of the program, tied.** For a
sound plan of statics whose closures are of functions that the table of `context` names, the initial
memory of the program of `input` exists and has one world `allocation` of the statics such that at
every code map `codes` with the code pointers of the program it is a world of the statics
(`StaticWorld`), and the tie of the counted route holds there at the source state of the statics, at
every `need` and ghost and with or without the strings. It has no premise about the memory: it holds
for every program, and for the plan of all its statics when that is sound and named. -/
theorem Closing.Input.staticWorld_routeTie (input : Closing.Input) {plan : StaticPlan}
    (sound : plan.Sound input.programCertificate.surfaceUnit.items) {context : Direct.Context}
    (named : plan.Named context) :
    ∃ memory, Global.initialMemory input.program.input = some memory ∧
      ∃ allocation, ∀ codes, CodePointers input.program context codes →
        StaticWorld input.program.input input.programCertificate.surfaceUnit.items codes plan
            allocation memory ∧
          ∀ (need : RouteNeeds) strings ghost,
            RouteTie need codes strings ghost allocation allocation plan.state memory := by
  obtain ⟨memory, initialized, allocation, world⟩ := input.staticWorld sound
  exact ⟨memory, initialized, allocation, fun codes pointers =>
    have world := world codes (named.codesAt pointers)
    ⟨world, world.routeTie⟩⟩

/-! ## The memories reached from the statics -/

/-- **The start at the statics of a program**: the world `allocation`, the source state `state` and
the memory `memory` are a world of the statics of `plan` at the initial memory of the program, with
the source state of the plan, where every block of `reserved` is a valid block of the memory that
no static has. -/
def StaticPlan.Start (plan : StaticPlan) (program : Clight.ProgramInput)
    (items : List Surface.ExternalItem) (codes : Name → Value) (reserved : Block → Prop)
    (allocation : BlockAllocation) (state : CertiLean.Runtime.State) (memory : Memory.State) :
    Prop :=
  Global.initialMemory program = some memory ∧
    StaticWorld program items codes plan allocation memory ∧
    (∀ block, reserved block → memory.validBlock block ∧
      ∀ source, source < allocation.sourceNext → allocation.embedding source ≠ block) ∧
    state = plan.state

/-- A start at the statics is one at every table of digits. -/
theorem StaticPlan.Start.withDigits {plan : StaticPlan} {program : Clight.ProgramInput}
    {items : List Surface.ExternalItem} {codes : Name → Value} {reserved : Block → Prop}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    (start : plan.Start program items codes reserved allocation state memory)
    (digits : DigitTable) :
    plan.Start program items codes reserved (allocation.withDigits digits) state memory :=
  ⟨start.1, start.2.1.withDigits digits, start.2.2⟩

/-- **The tie holds at every memory reached from the statics** (`ReachedFrom`): after placed
closures, constructor objects and stores into their scalar areas and into the reserved blocks, at
every `need` and with or without the strings. With `scalars` the scalar areas of the reached state
must be filled (`filled`), as for every start. -/
theorem StaticPlan.Start.routeTie {plan : StaticPlan} {program : Clight.ProgramInput}
    {items : List Surface.ExternalItem} {codes : Name → Value} {reserved : Block → Prop}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    (reached :
      ReachedFrom (plan.Start program items codes reserved) codes reserved allocation state memory)
    (need : RouteNeeds) (strings : Prop)
    (filled : need.scalars = true → ScalarHeapReady allocation state memory) :
    RouteTie need codes strings (MpzGhost.withMalloc allocation state.heap).headed allocation
      allocation state memory :=
  reached.routeTie (projectionIds := dispatcherIds) filled
    (fun {_ _ _} ⟨_, world, outside, state_eq⟩ => state_eq ▸
      ⟨world.closureCallerReady fun source below isReserved =>
          (outside _ isReserved).2 source below rfl,
        fun block isReserved => (outside block isReserved).1⟩)
    fun {allocation _ _} ⟨_, world, _, state_eq⟩ => ⟨allocation, state_eq ▸ world.routeTie _ _ _⟩

end CertiLean.EndToEnd
