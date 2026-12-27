/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Byte.Area
public import CertiLean.Contract.ExternalPart
public import CertiLean.Contract.Route.Parts
public import CertiLean.Contract.String.Area
public import CertiLean.Contract.TaskPart
public import CertiLean.EndToEnd.Certify.ContractArrayModule
public import CertiLean.Tactic.Certify.Byte.ArrayCall

/-!
# The tie of a counted body with one switch per kind of node

`RouteTie need code strings ghost entry` is the tie of the world, the source state and the memory
that the simulation of a counted body carries. It always holds the big numbers of the ghost, and
each further part only when the switch of its nodes is set in `need : RouteConfig`:

| switch | nodes | parts |
|---|---|---|
| `drops` | decrements that may be final | `ReleasedObjects`, `PayloadHeaders`, the closures |
| `closures` | partial applications, applications | the closures at the code map `code` |
| `tags` | `cases` on an object | `OtherHeaders` |
| `scalars` | reads of scalar and `size_t` fields | `ScalarHeapReady` |
| `arrays` | the tables of arrays, strings and thunks | `ReadTie strings` |
| `floats` | reads of binary64 arrays | `PayloadTie (ScalarArrayCall.Held .float)` |
| `bytes` | the reads of byte arrays | `PayloadTie ByteArrayHeld` |
| `byteWrites` | byte pushes and slice copies | `ByteSpace`, `ByteOwner` |
| `writes` | the writes of arrays, the operations that make one | `ArraysWritable` |
| `handles` | the foreign calls that take a handle | `ExternalHeld` |
| `cells` | the calls at which other threads act, and so every read and write of a reference | `RefsWritable` |
| `tasks` | the same calls, and the calls that return the value of a task | `TasksHeld` |
| `stringWrites` with `drops` | append, push and replacement | `StringCaps`, `StringAreas` |

* `ReadTie.routeKeeps`, `PayloadTie.routeKeeps`: the ties of the tables have the laws of the route.
* `RouteTie.step`: at every `need` the tie survives every step of the route (`KeepsRouteStep`), so
  it has the law of every node.
* `RouteTie.keeps`: without `scalars` it has the laws `RouteKeeps`. With `scalars` it does not
  (see `CertiLean.Contract.Route.Keeps`).
* `RouteTie.keepsInsert`: at every `need` the tie survives a new object of any kind at an address of
  the heap, when it meets the condition of each part at its block (`RouteTie.Fresh`). With
  `containers` the object may be an array, a thunk or a reference that a release may free. So the
  tie survives the allocation of such an object (`RouteTie.keepsAllocationWith`;
  `RouteTie.keepsAllocation` is the case without `containers`) and the replacement of an object by
  one, with writes into its block (`RouteTie.keepsReplacement`).
* `RouteTie.releasedTie`, `RouteTie.mpzHeaders`: what a final decrement reads.

The code map is a parameter, not an existential: an application must read the map that the partial
application wrote. All results hold for every program, world, memory, framed ghost and code map.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ArrayCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- What the read tie asks of a new object at its block: an array has its size, its capacity and
slots related to its elements there, and, when `strings` holds, a string has its bytes there and a
forced thunk a word related to its value. An object of another kind meets it. -/
def ReadTie.Fresh [ObjectReading] (strings : Prop) (allocation : BlockAllocation)
    (object : CertiLean.Runtime.HeapObject) (memory : Memory.State) (block : Block) : Prop :=
  (∀ size capacity elements, object.payload = .array size capacity elements →
    ∃ values : List Value, ArrayBlock memory block .uncounted size capacity values ∧
      ∀ i (he : i < elements.length) (hv : i < values.length),
        allocation.ValueRelation elements[i] values[i]) ∧
  (strings →
    (∀ size capacity length bytes, object.payload = .string size capacity length bytes →
      ∃ text : String, CertiLean.Runtime.stringRuntimeBytes text = bytes ∧
        ObjectReading.strings.holds memory text (.pointer block Offset.zero)) ∧
    ∀ value closure, object.payload = .thunk (some value) closure →
      ∃ word, memory.load .int64 block 8 = some word ∧ allocation.ValueRelation value word)

/-- The read tie survives a new object that it holds at its block: `GatedRouteTieAt.keepsInsert`
without counts. -/
theorem ReadTie.keepsInsert {reading : ObjectReading} (strings : Prop) :
    KeepsInsert (ReadTie.Fresh strings) (ReadTie strings) := by
  show KeepsInsert _ (RouteTieAt (fun _ => .uncounted) strings)
  rw [RouteTieAt.eq_gated]
  exact fun _ _ _ _ _ _ heap_eq isFresh => GatedRouteTieAt.keepsInsert _ strings True heap_eq
    ⟨isFresh.1, fun used => ⟨(isFresh.2 used).1, fun _ => (isFresh.2 used).2⟩⟩

/-- The read tie survives the allocation of an object that it holds at its block. -/
theorem ReadTie.keepsAllocation {reading : ObjectReading} (strings : Prop) :
    KeepsAllocation (ReadTie.Fresh strings) (ReadTie strings) :=
  (ReadTie.keepsInsert strings).keepsAllocation (KeepsJump.up (ReadTie.keepsJump strings))

/-- The read tie has the laws of the route, at every code map: a new closure is neither an array, a
string nor a thunk. -/
theorem ReadTie.routeKeeps {reading : ObjectReading} (strings : Prop)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Lean.Name → Value) :
    RouteKeeps projectionIds code (ReadTie strings) where
  toDropsKeeps := ReadTie.dropsKeeps strings projectionIds
  closure := (ReadTie.keepsAllocation strings).mono fun _ _ _ _ isFresh => by
    obtain ⟨_, _, _, rfl, _⟩ := isFresh
    exact ⟨nofun, fun _ => ⟨nofun, nofun⟩⟩
  jump := KeepsJump.up (ReadTie.keepsJump strings)
  erase := fun relation lookup tied =>
    RouteTieAt.eraseObject tied relation lookup fun _ _ => Memory.State.AgreesAt.refl _ _

end CertiLean.Tactic.Certify.ArrayCall

namespace CertiLean.Tactic.Certify.ByteArrayCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

section

variable {held : CertiLean.Runtime.Payload → Memory.State → Value → Prop}

/-- The tie of a `held` that reads a block through its contents and permissions survives a jump. -/
theorem PayloadTie.keepsJump (agrees : HeldAgrees held) : KeepsJump (PayloadTie held) := by
  intro _ _ _ _ _ _ _ _ relation same extension kept tied address object found
  rw [same] at found
  rw [extension.toBlock_eq (relation.heapAddressBelow found)]
  exact agrees (tied address object found) (kept address object found)

/-- The tie of `held` survives a new object whose payload is held at its block. -/
theorem PayloadTie.keepsInsert :
    KeepsInsert
      (fun _ object memory block => held object.payload memory (.pointer block Offset.zero))
      (PayloadTie held) :=
  fun _ _ _ _ _ _ heap_eq isFresh tied _ _ found => by
    rw [heap_eq] at found
    rcases CertiLean.Runtime.Heap.insert_cases found with ⟨rfl, rfl⟩ | old
    · exact isFresh
    · exact tied _ _ old

/-- The tie of a `held` that reads a block through its contents and permissions survives the
allocation of an object whose payload is held at its block. -/
theorem PayloadTie.keepsAllocation (agrees : HeldAgrees held) :
    KeepsAllocation
      (fun _ object memory block => held object.payload memory (.pointer block Offset.zero))
      (PayloadTie held) :=
  PayloadTie.keepsInsert.keepsAllocation (KeepsJump.up (PayloadTie.keepsJump agrees))

end

/-- Each scalar array tie has the laws of the route, at every code map. -/
theorem scalar_routeKeeps (k : CertiLean.Source.Model.ScalarKind) (projectionIds : ProjectionHeaderClight.Identifiers)
    (code : Lean.Name → Value) : RouteKeeps projectionIds code (PayloadTie (ScalarArrayCall.Held k)) where
  keeps := ScalarArrayCall.keeps k projectionIds
  increment := scalar_keepsIncrementZero k
  replaceStore := PayloadTie.keepsReplaceStore (ScalarArrayCall.held_agrees k) fun _ _ _ _ _ =>
    fun _ _ _ eq => by cases eq
  decrement := scalar_keepsDecrement k
  release := PayloadTie.keepsRelease (ScalarArrayCall.held_agrees k)
  preserveTarget := PayloadTie.keepsPreserveTarget (ScalarArrayCall.held_agrees k)
  closure := (PayloadTie.keepsAllocation (ScalarArrayCall.held_agrees k)).mono fun _ _ _ _ isFresh => by
    obtain ⟨_, _, _, rfl, _⟩ := isFresh
    exact fun _ _ _ eq => by cases eq
  jump := KeepsJump.up (PayloadTie.keepsJump (ScalarArrayCall.held_agrees k))
  erase := fun relation lookup tied =>
    PayloadTie.eraseObject (ScalarArrayCall.held_agrees k) tied relation lookup fun _ _ =>
      Memory.State.AgreesAt.refl _ _

/-- The byte instance of the scalar array laws. -/
theorem byteArrayTie_routeKeeps (projectionIds : ProjectionHeaderClight.Identifiers)
    (code : Lean.Name → Value) : RouteKeeps projectionIds code (PayloadTie ByteArrayHeld) :=
  scalar_routeKeeps .byte projectionIds code

end CertiLean.Tactic.Certify.ByteArrayCall

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall (ReadTie)
open CertiLean.Tactic.Certify.ByteArrayCall (PayloadTie ByteArrayHeld byteArrayHeld_agrees
  byteArrayTie_routeKeeps)

/-- **The parts of the tie that a module asks for**, one switch for each kind of node that reads
one. -/
structure RouteNeeds where
  /-- Decrements that may be final. -/
  drops : Bool
  /-- Partial applications and applications. -/
  closures : Bool
  /-- `cases` on an object. -/
  tags : Bool
  /-- Reads of scalar and `size_t` fields of constructor objects. -/
  scalars : Bool
  /-- Calls of the tables of arrays, strings and thunks. -/
  arrays : Bool
  /-- Calls of the table of byte array reads. -/
  bytes : Bool := false
  /-- Calls that write into an array in place. -/
  writes : Bool := false
  /-- String mutation needs exact capacities and writable storage. -/
  stringWrites : Bool := false
  /-- Reads of binary64 arrays. -/
  floats : Bool := false
  /-- Foreign calls that take a handle. -/
  handles : Bool := false
  /-- Calls that read or write a reference. -/
  cells : Bool := false
  /-- Calls that start a task, or that make or resolve a promise. -/
  tasks : Bool := false
  deriving DecidableEq, Repr

/-- **The tie survives the changes of other threads** (`RouteTie.survives`): it has the parts of the releases, of
the tasks and of the references. Every call at which other threads act needs all three. -/
def RouteNeeds.survives (need : RouteNeeds) : Bool :=
  need.drops && need.tasks && need.cells

theorem RouteNeeds.survives_iff {need : RouteNeeds} :
    need.survives = true ↔ need.drops = true ∧ need.tasks = true ∧ need.cells = true := by
  simp only [survives, Bool.and_eq_true, and_assoc]

/-- The original switches describe callers that supply only the live byte prefix.
Opting into writes additionally requires the capacity and storage of byte arrays. -/
structure RouteConfig extends RouteNeeds where
  byteWrites : Bool := false
  deriving DecidableEq, Repr

instance : Coe RouteNeeds RouteConfig := ⟨fun need => ⟨need, false⟩⟩

/-- **The tie of a counted body.** The big numbers of the heap are those of the ghost `ghost`
(`mpz`), and each further part holds when its switch is set in `need`:

* `released`, `scalarHeaders` (`drops`): the C loop frees every object that a release of the source
  model can free (`HeapObject.Released`), every array, thunk and reference whose count is a number has
  its header and the words of its children at its block, and every string, scalar array, file and lock
  that is not persistent has the header of its kind, a file or a lock with the word of some plain class
  at byte 8;
* `closureHeap` (`drops` or `closures`): the closures are related to their blocks at `code`;
* `others` (`tags`): the block of every object other than a constructor holds its tag;
* `scalarHeap` (`scalars`): the scalar area of every constructor object is related to its block;
* `reads` (`arrays`): the read tie of the array route, with strings and thunks under `strings`, in
  the reading that holds of the arrays and strings of closed terms (`ObjectReading.constant`: an
  uncounted array may lie in read-only memory, and a string may have any `m_cs_sz`);
* `floatArrays` (`floats`): binary64 elements agree with the double loads;
* `byteArrays` (`bytes`) gives the length and contents of every byte array in memory,
* `byteSpace` and `byteOwner` (`byteWrites`) give its header and capacity, and storage
  permissions when it is not persistent,
* `stringCaps`, `stringAreas` (`stringWrites` and `drops`): each string has its recorded capacity,
  and those that are not persistent have ordinary headers and writable space through the end of the
  data area,
* `arrayWrites` (`writes`): every array that is not persistent can be written at its block;
* `externals` (`handles`): every external object has the word of its class and points to some C++ object;
* `cellWrites` (`cells`): every reference that is not persistent can be written at its block;
* `tasks` (`tasks`): every task and every promise that is not persistent has its header and its words at its
  block, a task without a value can get one there, and `free` takes the block of every array, thunk, reference and
  external object that is not persistent. -/
structure RouteTie (need : RouteConfig) (code : Name → Value) (strings : Prop) (ghost : MpzGhost)
    (entry allocation : BlockAllocation) (state : CertiLean.Runtime.State)
    (memory : Memory.State) : Prop where
  mpz : MpzTied ghost entry allocation state memory
  released : need.drops = true → ReleasedObjects allocation state memory
  scalarHeaders : need.drops = true →
    PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation state memory
  closureHeap : (need.drops || need.closures) = true →
    EmbeddedClosureHeapRelation allocation.embedding code state.heap memory
  others : need.tags = true → OtherHeaders allocation.embedding state.heap memory
  scalarHeap : need.scalars = true → ScalarHeapReady allocation state memory
  reads : need.arrays = true → @ReadTie .constant strings allocation state memory
  byteSpace : need.byteWrites = true → PayloadPart (BytePart ByteSpace) false allocation state memory
  byteOwner : need.byteWrites = true → PayloadPart (BytePart ByteOwner) true allocation state memory
  byteArrays : need.bytes = true → PayloadTie ByteArrayHeld allocation state memory
  /-- A copy for an ASCII update uses the capacity of the old string, even for a static. -/
  stringCaps : need.drops = true → need.stringWrites = true → PayloadPart StringCaps false allocation state memory
  /-- The capacity of a string that is not persistent determines whether a write grows its block. -/
  stringAreas : need.drops = true → need.stringWrites = true → PayloadPart StringAreas true allocation state memory
  floatArrays : need.floats = true → PayloadTie (Tactic.Certify.ScalarArrayCall.Held .float) allocation state memory
  arrayWrites : need.writes = true → ArraysWritable allocation state memory
  externals : need.handles = true → PayloadPart ExternalHeld false allocation state memory
  cellWrites : need.cells = true → RefsWritable allocation state memory
  tasks : need.tasks = true → TasksHeld allocation state memory

namespace RouteTie

variable {need : RouteConfig} {code : Name → Value} {strings : Prop} {ghost : MpzGhost}
  {entry : BlockAllocation} {projectionIds : ProjectionHeaderClight.Identifiers}

/-- **The tie does not read the table of digits of the current world.** The big numbers of the heap
are those of `ghost`, which has the table of its entry world. -/
theorem withDigits {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State}
    (tied : RouteTie need code strings ghost entry allocation state memory)
    (digits : DigitTable) :
    RouteTie need code strings ghost entry (allocation.withDigits digits) state memory where
  mpz := tied.mpz
  released := tied.released
  scalarHeaders := tied.scalarHeaders
  closureHeap := tied.closureHeap
  others := tied.others
  scalarHeap := tied.scalarHeap
  reads := tied.reads
  byteSpace := tied.byteSpace
  byteOwner := tied.byteOwner
  byteArrays := tied.byteArrays
  stringCaps := tied.stringCaps
  stringAreas := tied.stringAreas
  floatArrays := tied.floatArrays
  arrayWrites := tied.arrayWrites
  externals := tied.externals
  cellWrites := tied.cellWrites
  tasks := tied.tasks

/-- **The tie survives every step of the route, at every `need`**: each part has the laws of the
route, and `ScalarHeapReady`, which is asked only at `scalars`, is kept by the step there. The law
of every node follows (`KeepsRouteStep.increment` and the other theorems of its namespace). -/
theorem step (framed : ghost.Framed) :
    KeepsRouteStep need.scalars projectionIds code (RouteTie need code strings ghost entry) :=
  fun _ _ _ _ _ _ scalarHeap keep tied =>
    { mpz := keep _ (framed.routeKeeps projectionIds code entry) tied.mpz
      released := fun on =>
        keep _ (ReleasedObjects.routeKeeps projectionIds code) (tied.released on)
      scalarHeaders := fun on =>
        keep _
          (PayloadHeaders.routeKeeps projectionIds code
            (fun _ _ _ _ => CertiLean.Runtime.Payload.ScalarOf.not_constructor)
            fun _ _ _ _ => CertiLean.Runtime.Payload.ScalarOf.not_closure)
          (tied.scalarHeaders on)
      closureHeap := fun on =>
        keep _ (EmbeddedClosureHeapRelation.routeKeeps code projectionIds) (tied.closureHeap on)
      others := fun on => keep _ (OtherHeaders.routeKeeps projectionIds code) (tied.others on)
      scalarHeap := fun on => scalarHeap on (tied.scalarHeap on)
      reads := fun on =>
        keep _ (CertiLean.Tactic.Certify.ArrayCall.ReadTie.routeKeeps strings projectionIds code)
          (tied.reads on)
      floatArrays := fun on => keep _ (Tactic.Certify.ByteArrayCall.scalar_routeKeeps .float projectionIds code)
        (tied.floatArrays on)
      byteSpace := fun on => keep _ (PayloadPart.routeKeeps byteSpace_reads projectionIds code)
        (tied.byteSpace on)
      byteOwner := fun on => keep _ (PayloadPart.routeKeeps byteOwner_reads projectionIds code)
        (tied.byteOwner on)
      byteArrays := fun on => keep _ (byteArrayTie_routeKeeps projectionIds code)
        (tied.byteArrays on)
      stringCaps := fun drops writing =>
        keep _ (PayloadPart.routeKeeps stringCaps_reads projectionIds code)
          (tied.stringCaps drops writing)
      stringAreas := fun drops writing =>
        keep _ (PayloadPart.routeKeeps stringAreas_reads projectionIds code)
          (tied.stringAreas drops writing)
      arrayWrites := fun on =>
        keep _ (ArraysWritable.routeKeeps projectionIds code) (tied.arrayWrites on)
      externals := fun on =>
        keep _ (PayloadPart.routeKeeps externalHeld_reads projectionIds code) (tied.externals on)
      cellWrites := fun on =>
        keep _ (PayloadPart.routeKeeps refWrites_reads projectionIds code) (tied.cellWrites on)
      tasks := fun on => keep _ (TasksHeld.routeKeeps projectionIds code) (tied.tasks on) }

/-- **Without `scalars` the tie has the laws of the route.** -/
theorem keeps (framed : ghost.Framed) (off : need.scalars = false) :
    RouteKeeps projectionIds code (RouteTie need code strings ghost entry) :=
  KeepsRouteStep.routeKeeps (off ▸ step framed)

/-- **What the tie asks of a new object at its block**: the condition of each part, under the switch
of the part. Every field but `released` is about the objects of some kinds only, and its default
proves it for an object of another kind. With `containers` (default `false`) the object may be an
array, a thunk or a reference that a release may free, which has its words at the block
(`ReleasedObjects.Fresh`). -/
structure Fresh (need : RouteConfig) (code : Name → Value) (strings : Prop) (ghost : MpzGhost)
    (allocation : BlockAllocation) (object : CertiLean.Runtime.HeapObject) (memory : Memory.State)
    (block : Block) (containers : Bool := false) : Prop where
  released : need.drops = true → ReleasedObjects.Fresh allocation object memory block containers
  mpz : ∀ value, object.payload = .mpz value → ghost.mpzOf memory block = some value := by nofun
  scalarHeaders : need.drops = true → ∀ kind, object.payload.ScalarOf kind →
    object.header.references ≠ .uncounted → SpecialHeader kind memory block := by
      rintro _ _ (⟨_, _, _, _, _, same⟩ | ⟨_, _, _, _, _, same⟩ | ⟨_, _, _, same, _⟩) <;> cases same
  closureHeap : (need.drops || need.closures) = true → ∀ function arity fixedArgs,
    object.payload = .closure function arity fixedArgs →
      ClosureBlockRelation allocation.embedding code object.header function arity fixedArgs memory
        block := by nofun
  others : need.tags = true →
    (¬ ∃ objectFields usizeFields scalarBytes,
      object.payload = .constructor objectFields usizeFields scalarBytes) →
      memory.validBlock block → HeaderTagRelation memory block object.header.tag := by
        exact fun _ other => absurd ⟨_, _, _, rfl⟩ other
  scalarHeap : need.scalars = true → ∀ objectFields usizeFields scalarBytes,
    object.payload = .constructor objectFields usizeFields scalarBytes →
      ConstructorScalarRelation objectFields usizeFields scalarBytes memory block := by nofun
  reads : need.arrays = true →
    @CertiLean.Tactic.Certify.ArrayCall.ReadTie.Fresh .constant strings allocation object memory
      block := by
      exact fun _ => ⟨nofun, fun _ => ⟨nofun, nofun⟩⟩
  byteSpace : need.byteWrites = true → BytePart ByteSpace object.payload memory block := by
    exact fun _ => nofun
  byteOwner : need.byteWrites = true → object.header.references ≠ .uncounted →
    BytePart ByteOwner object.payload memory block := by exact fun _ _ => nofun
  byteArrays : need.bytes = true →
    ByteArrayHeld object.payload memory (.pointer block Offset.zero) := by
      exact fun _ => .of_ne nofun
  stringCaps : need.drops = true → need.stringWrites = true →
    StringCaps object.payload memory block := by exact fun _ _ => nofun
  stringAreas : need.drops = true → need.stringWrites = true → object.header.references ≠ .uncounted →
    StringAreas object.payload memory block := by exact fun _ _ _ => nofun
  floatArrays : need.floats = true →
    Tactic.Certify.ScalarArrayCall.Held .float object.payload memory (.pointer block Offset.zero) := by
      exact fun _ _ _ _ eq => by cases eq
  arrayWrites : need.writes = true → object.header.references ≠ .uncounted →
    ArrayWrites object.payload memory block := by exact fun _ _ => nofun
  externals : need.handles = true → ExternalHeld object.payload memory block := by
    exact fun _ => nofun
  cellWrites : need.cells = true → object.header.references ≠ .uncounted →
    RefWrites object.payload memory block := by exact fun _ _ => nofun
  tasks : need.tasks = true → HeldTask allocation object memory block := by exact fun _ _ => trivial

/-- **The tie survives a new object that meets its conditions**, at every address of the heap, every
`need` and both values of the switch `containers` of the conditions. -/
theorem keepsInsert (containers : Bool) :
    KeepsInsert
      (fun allocation object memory block =>
        Fresh need code strings ghost allocation object memory block containers)
      (RouteTie need code strings ghost entry) :=
  fun _ _ _ _ _ _ heap_eq isFresh tied =>
    { mpz := MpzTied.keepsInsert ghost entry heap_eq isFresh.mpz tied.mpz
      released := fun on =>
        ReleasedObjects.keepsInsert containers heap_eq (isFresh.released on) (tied.released on)
      scalarHeaders := fun on =>
        PayloadHeaders.keepsInsert heap_eq
          (fun kind selected isCounted => isFresh.scalarHeaders on kind selected (isCounted rfl))
          (tied.scalarHeaders on)
      closureHeap := fun on =>
        EmbeddedClosureHeapRelation.keepsInsert code heap_eq (isFresh.closureHeap on)
          (tied.closureHeap on)
      others := fun on => OtherHeaders.keepsInsert heap_eq (isFresh.others on) (tied.others on)
      scalarHeap := fun on =>
        ScalarHeapReady.keepsInsert heap_eq (isFresh.scalarHeap on) (tied.scalarHeap on)
      reads := fun on =>
        CertiLean.Tactic.Certify.ArrayCall.ReadTie.keepsInsert strings heap_eq (isFresh.reads on)
          (tied.reads on)
      floatArrays := fun on =>
        PayloadTie.keepsInsert heap_eq (isFresh.floatArrays on) (tied.floatArrays on)
      byteSpace := fun on =>
        PayloadPart.keepsInsert heap_eq (fun _ => isFresh.byteSpace on) (tied.byteSpace on)
      byteOwner := fun on =>
        PayloadPart.keepsInsert heap_eq (fun counted => isFresh.byteOwner on (counted rfl))
          (tied.byteOwner on)
      byteArrays := fun on =>
        PayloadTie.keepsInsert heap_eq (isFresh.byteArrays on) (tied.byteArrays on)
      stringCaps := fun drops writing =>
        PayloadPart.keepsInsert heap_eq (fun _ => isFresh.stringCaps drops writing)
          (tied.stringCaps drops writing)
      stringAreas := fun drops writing =>
        PayloadPart.keepsInsert heap_eq
          (fun counted => isFresh.stringAreas drops writing (counted rfl))
          (tied.stringAreas drops writing)
      arrayWrites := fun on =>
        PayloadPart.keepsInsert heap_eq (fun isCounted => isFresh.arrayWrites on (isCounted rfl))
          (tied.arrayWrites on)
      externals := fun on =>
        PayloadPart.keepsInsert heap_eq (fun _ => isFresh.externals on) (tied.externals on)
      cellWrites := fun on =>
        PayloadPart.keepsInsert heap_eq (fun isCounted => isFresh.cellWrites on (isCounted rfl))
          (tied.cellWrites on)
      tasks := fun on => AtBlocks.keepsInsert heap_eq (isFresh.tasks on) (tied.tasks on) }

/-- The tie survives a jump. -/
theorem keepsJump (framed : ghost.Framed) :
    KeepsJumpUp (RouteTie need code strings ghost entry) :=
  fun {ids _ _ _ _ _ _ _} relation => (step (projectionIds := ids) framed).jump relation

/-- The tie survives the erasure of an object with no write. -/
theorem keepsErase (framed : ghost.Framed) :
    KeepsErase (RouteTie need code strings ghost entry) :=
  fun {ids _ _ _ _ _ _} relation => (step (projectionIds := ids) framed).erase relation

/-- **The tie survives the allocation of every object that meets its conditions**, at every `need`
and at both values of the switch `containers` of the conditions. -/
theorem keepsAllocationWith (framed : ghost.Framed) (containers : Bool) :
    KeepsAllocation
      (fun allocation object memory block =>
        Fresh need code strings ghost allocation object memory block containers)
      (RouteTie need code strings ghost entry) :=
  (keepsInsert containers).keepsAllocation (keepsJump framed)

/-- **The tie survives the replacement of an object by every object that meets its conditions**, at
every `need` and at both values of the switch `containers` of the conditions: the step may write any
bytes of the block of the object, and no other block of the heap. Each write of an array, a string
or a scalar array in place is such a step. -/
theorem keepsReplacement (framed : ghost.Framed) (containers : Bool) :
    KeepsReplacement
      (fun allocation object memory block =>
        Fresh need code strings ghost allocation object memory block containers)
      (RouteTie need code strings ghost entry) :=
  (keepsInsert containers).keepsReplacement (keepsErase framed) (keepsJump framed)

/-- `keepsAllocationWith` at an object that is no array, thunk or reference that a release may
free. -/
theorem keepsAllocation (framed : ghost.Framed) :
    KeepsAllocation (Fresh need code strings ghost) (RouteTie need code strings ghost entry) :=
  keepsAllocationWith framed false

variable {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}

/-- With `drops` the tie gives the tie of the release of an owned object of any kind. -/
theorem releasedTie (tied : RouteTie need code strings ghost entry allocation state memory)
    (on : need.drops = true) : ReleasedTie allocation state memory :=
  ⟨tied.released on, tied.scalarHeaders on, code, tied.closureHeap (by simp [on])⟩

/-- At a headed ghost the tie gives the headers of the big numbers. -/
theorem mpzHeaders (tied : RouteTie need code strings ghost.headed entry allocation state memory) :
    MpzHeaders allocation state memory :=
  MpzGhost.Ties.mpzHeaders tied.mpz.2

end RouteTie

end CertiLean.CompCert.V318.Concrete.Runtime
