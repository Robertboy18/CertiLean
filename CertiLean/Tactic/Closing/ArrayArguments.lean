/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Assumption

public import CertiLean.Assumption
public import CertiLean.EndToEnd.Certify.ArrayCounted
public import CertiLean.Runtime.RefCount.OwnedRelease

/-!
# The claims of the array route on the objects that the arguments reach

The claims of the array route (`ArrayModuleCallRefinesAt`, `CountedArrayModuleCallRefinesAt`) ask
the caller that every array, string and forced thunk object of its source heap is the C object at
its block (`ArrayTie`, `StringTie`, `ThunkTie`) and, with count steps, that every count is in its
block (`CountsReady 0`). Here these premises become one stated assumption on the objects that the
arguments reach, `ArgumentObjectsRepresented`:

* `ObjectRepresented allocation memory address object`: the block of `address` holds the C object
  of `lean.h` of the source object `object`: its count word, and the string, the array or the value
  of the forced thunk;
* `ArgumentObjectsRepresented allocation memory state arguments`: every object that the arguments
  reach is represented, a stated assumption (`@[certilean_assumption]`), with the closed instance
  `ArgumentObjectsRepresented.lean` at the string `"Lean"`;
* `GatedCountedTie.of_represented`: a source heap of represented objects has the array, string and
  thunk ties and the counts, all from one fact per object;
* `State.reachedBy arguments`: the state with the heap restricted to the objects that the arguments
  reach (`Runtime.OwnedReach`); `AllocationStateRelation.of_subheap`: a state related to a memory
  stays related to it when its heap loses objects;
* `ArgumentsArrayRuns`: the claim. Every run of the body from the objects that the arguments reach
  is a run of the C function from every memory related to the caller's state in which those objects
  are represented. Nothing is asked of the other objects of the caller;
* `ArgumentsArrayRuns.of_good`: every claim of runs under a tie that represented objects give is
  such a claim; `ArrayModuleCallRefinesAt.assumed` and `CountedArrayModuleCallRefinesAt.assumed`
  are it for the two claims of the array route, at every runtime, module and body.

The claim says what the memory after the call holds for the reached objects and the new ones, and
nothing of the objects of the caller that the arguments do not reach.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- The state `state` with the heap restricted to the objects that `arguments` reach
(`OwnedReach`): the same locals, the same next address, and no object at any other address. -/
noncomputable def State.reachedBy (state : State) (arguments : List Value) : State :=
  open Classical in
  { state with
    heap := fun address => if OwnedReach state.heap arguments address then state.heap address
      else none }

/-- The objects of `state.reachedBy arguments` are the reached objects of `state`. -/
theorem State.reachedBy_heap {state : State} {arguments : List Value} {address : Address}
    {object : HeapObject} :
    (state.reachedBy arguments).heap address = some object ↔
      OwnedReach state.heap arguments address ∧ state.heap address = some object := by
  simp [State.reachedBy]

/-- A state whose arguments reach every object is not changed by the restriction. -/
theorem State.reachedBy_eq {state : State} {arguments : List Value}
    (all : ∀ address object, state.heap address = some object →
      OwnedReach state.heap arguments address) : state.reachedBy arguments = state := by
  have same : (state.reachedBy arguments).heap = state.heap := by
    funext address
    cases found : state.heap address with
    | none => simp [State.reachedBy, found]
    | some object => exact State.reachedBy_heap.mpr ⟨all address object found, found⟩
  exact congrArg (fun heap => { state with heap }) same

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

/-- A state related to a memory stays related to it with a smaller heap: with the same next
address and only objects that the state has. -/
theorem AllocationStateRelation.of_subheap
    {ids : CertiLean.EmitC.ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation}
    {state smaller : CertiLean.Runtime.State} {memory : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (next : smaller.next = state.next)
    (sub : ∀ address object, smaller.heap address = some object →
      state.heap address = some object) :
    AllocationStateRelation ids reserved allocation smaller memory where
  sourceNext_eq := next.trans relation.sourceNext_eq
  targetNext_eq := relation.targetNext_eq
  sourceWellFormed :=
    { heapBelowNext := fun address object found =>
        next ▸ relation.sourceWellFormed.heapBelowNext address object (sub address object found)
      validObjects := fun address object found =>
        relation.sourceWellFormed.validObjects address object (sub address object found) }
  avoidsReserved := relation.avoidsReserved
  constructors := fun address object fields usizes bytes found =>
    relation.constructors address object fields usizes bytes (sub address object found)

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap
open CertiLean.Tactic.Certify.ArrayCall (ArrayBlock GatedCountedTie GatedRouteTie StringsDefined
  ThunksDefined)

/--
**The C object of a source object.** The block of `address` in the world `allocation` holds in
`memory` the object of `lean.h` of `object`:

* its word `m_rc` encodes the count of `object` (`RefCount.Encodes`: 0 for a persistent object, a
  positive count for one thread, a negative one for several) and is writable unless the object is
  persistent;
* a string is a `lean_string_object` with its UTF-8 bytes at any
  `m_cs_sz` (`Source.Claim.stringObjectRep`);
* an array is a `lean_array_object` with its size and capacity, whose slots hold values related to
  its elements, writable unless it is persistent (`ArrayBlock`);
* a forced thunk holds at offset 8, its field `m_value`, a word related to its value. Nothing is
  asked of the fields of a thunk that is not forced;
* of the other objects only the count is asked: the state relation already gives the constructors.

It is true of the objects that Lean 4.37 allocates, at every count, and of the `static const`
objects of its C files, which are persistent and read-only. `ArgumentObjectsRepresented` says of
which programs it is not.
-/
def ObjectRepresented (allocation : BlockAllocation) (memory : Memory.State)
    (address : CertiLean.Runtime.Address) (object : CertiLean.Runtime.HeapObject) : Prop :=
  ((∃ rc : Int32, DecRef.CountAt memory (allocation.embedding address) Offset.zero rc ∧
      object.header.references.Encodes rc) ∧
    (object.header.references ≠ .uncounted →
      memory.validAccess .int32 (allocation.embedding address) 0 .writable = true)) ∧
  match object.payload with
  | .string _ _ _ bytes =>
      ∃ text : String, CertiLean.Runtime.stringRuntimeBytes text = bytes ∧
        CertiLean.Source.Claim.stringObjectRep.holds memory text
          (.pointer (allocation.embedding address) Offset.zero)
  | .array size capacity elements =>
      ∃ values : List Value,
        @ArrayBlock .constant memory (allocation.embedding address) object.header.references size
          capacity values ∧
        ∀ i (he : i < elements.length) (hv : i < values.length),
          allocation.ValueRelation elements[i] values[i]
  | .thunk (some value) _ =>
      ∃ word, memory.load .int64 (allocation.embedding address) 8 = some word ∧
        allocation.ValueRelation value word
  | _ => True

/-- **The objects that the arguments reach are the C objects of `lean.h`.** Every object of the
source heap of `state` that `arguments` reach, through the fields of constructors, the arguments of
closures, the elements of arrays, the values and closures of thunks and the values of references
(`Runtime.OwnedReach`), is at its block in the world `allocation` the C object of its source object
in `memory` (`ObjectRepresented`).

It is assumed of the calls of compiled code. The source heap describes the C memory of the call, and
every object that a Lean value reaches was made by an allocation function of `lean.h` or of the
runtime, which writes the fields that `ObjectRepresented` reads, or is one of the `static const`
objects that the compiler emits with the same layout and count 0.

It holds in every program in which nothing calls `Array.markLinear`, `String.markLinear`, the
`markLinear` of the scalar array types or their propagating variants (`Array.propagateMark`,
`String.propagateMark` and so on). `markLinear` sets a bit of the header byte `m_other`; when
the environment variable `LEAN_ABORT_ON_NONLINEAR` is set, a later call that finds the marked array
or string shared panics instead of copying it, which no run of the source body does, so no claim can
cover marked objects. -/
def ArgumentObjectsRepresented (allocation : BlockAllocation) (memory : Memory.State)
    (state : CertiLean.Runtime.State) (arguments : List CertiLean.Runtime.Value) : Prop :=
  ∀ address object, CertiLean.Runtime.OwnedReach state.heap arguments address →
    state.heap address = some object → ObjectRepresented allocation memory address object

/-- There are a world and a memory in which the argument `.heap 0` of the state with the string
`"Lean"` at address 0 is represented: those of `lean_mk_string_unchecked` on its literal. -/
theorem ArgumentObjectsRepresented.exists_lean :
    ∃ world : BlockAllocation × Memory.State,
      ArgumentObjectsRepresented world.1 world.2
        (CertiLean.Runtime.State.empty.allocate (.initialString "Lean")).1 [.heap 0] := by
  obtain ⟨literal, argumentMemory, -⟩ :=
    CertiLean.Source.Claim.exists_literalStringArgumentMemory Memory.empty "Lean"
  obtain ⟨_, memory, -, allocated, holds, block, same, -, valid, -⟩ :=
    CertiLean.Source.Claim.stringAllocationMemory_fresh argumentMemory (by decide)
  cases same
  refine ⟨⟨{ sourceNext := 1
             targetNext := memory.nextBlock
             digits := .witness
             embedding :=
              { toBlock := fun _ => literal.nextBlock
                maps_below := fun _ => valid
                injective_below := fun {left right} (l : left < 1) (r : right < 1) _ =>
                  (Nat.lt_one_iff.mp l).trans (Nat.lt_one_iff.mp r).symm } }, memory⟩,
    fun address object _ found => ?_⟩
  simp only [CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert,
    CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.empty] at found
  split at found
  · cases found
    exact ⟨⟨⟨1, (stringAllocationMemory_headerReads allocated).1, by decide, by decide⟩, fun _ =>
      CertiLean.Source.Claim.stringAllocationMemory_countWritable allocated⟩, "Lean", rfl,
      CertiLean.Source.Claim.stringRep_object holds⟩
  · cases found

/-- An instance of `ArgumentObjectsRepresented`: a string argument, `"Lean"`, with the count 1. -/
theorem ArgumentObjectsRepresented.lean :
    ArgumentObjectsRepresented exists_lean.choose.1 exists_lean.choose.2
      (CertiLean.Runtime.State.empty.allocate (.initialString "Lean")).1 [.heap 0] :=
  exists_lean.choose_spec

attribute [certilean_assumption ArgumentObjectsRepresented.lean] ArgumentObjectsRepresented

/-- An encoded count has room for no increment. -/
theorem _root_.CertiLean.Runtime.RefCount.Encodes.incrementFits
    {references : CertiLean.Runtime.RefCount} {rc : Int32} (encodes : references.Encodes rc) :
    references.IncrementFits 0 := by
  cases references with
  | uncounted => trivial
  | stuck => trivial
  | singleThreaded count =>
      have := rc.toInt_lt
      have := encodes.2
      simp only [CertiLean.Runtime.RefCount.IncrementFits]
      omega
  | multiThreaded count => exact encodes.2.1

/-- **Represented objects have the ties and the counts.** At a source heap whose objects are
represented in `memory`, the array tie, the string tie, the thunk tie and the counts hold,
whatever the program defines. -/
theorem _root_.CertiLean.Tactic.Certify.ArrayCall.GatedCountedTie.of_represented
    {counts strings thunks : Prop} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory : Memory.State}
    (represented : ∀ address object, state.heap address = some object →
      ObjectRepresented allocation memory address object) :
    @GatedCountedTie .constant counts strings thunks allocation state memory := by
  refine ⟨⟨fun address object _ _ _ found payload => ?_,
    fun _ => ⟨fun address object _ _ _ _ found payload => ?_,
      fun _ address object _ _ found payload => ?_⟩⟩, fun _ address object found => ?_⟩
  · simpa only [ObjectRepresented, payload] using (represented address object found).2
  · have string := (represented address object found).2
    simp only [payload] at string
    exact string
  · simpa only [ObjectRepresented, payload] using (represented address object found).2
  · obtain ⟨⟨⟨rc, read, encodes⟩, writable⟩, -⟩ := represented address object found
    exact ⟨⟨rc, read, encodes⟩, encodes.incrementFits, writable⟩

/--
**The claim of the array route on the objects that the arguments reach.** For every ghost, every
list of arguments of the parameter types of `declaration` and every state `state`: a run of `code`
in the model of `primitives`, from the objects of `state` that the arguments reach
(`State.reachedBy`), to `result` in `bodyState` is a run of `function` at the runtime
`runtime ghost`, from every memory related to `state` in which each object that the arguments reach
is the C object of `lean.h` (the assumption `ArgumentObjectsRepresented`), to a memory related to
`Source.Model.leave state bodyState` in which `good` holds. The memory after the call is related to
the reached objects and the new ones only. -/
def ArgumentsArrayRuns
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : MpzGhost → Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : CertiLean.Runtime.Primitives) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (ghost : MpzGhost) (arguments : List CertiLean.Runtime.Value)
    (state entryState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value)
    (bodyState : CertiLean.Runtime.State),
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
        (Source.Model.enter (state.reachedBy arguments)) = some entryState →
    Exec (CertiLean.Runtime.model primitives) .empty entryState code
        (.returned result bodyState) →
    ClightCallRunBetween
      (fun allocation caller memory =>
        ArgumentObjectsRepresented allocation memory caller arguments)
      good program (runtime ghost) projectionIds function
      (GeneratedValueType · declaration.type)
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/-- **A claim under a tie of represented objects is a claim on the reached objects.** When `good`
holds at every source heap of represented objects (`tied`), a claim whose runs are
`ClightCallRunAt good` from every state gives `ArgumentsArrayRuns good`: the runs from the reached
objects of a state, whose restricted heap is related to the same memory. -/
theorem ArgumentsArrayRuns.of_good
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : MpzGhost → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure}
    (tied : ∀ {allocation state memory},
      (∀ address object, state.heap address = some object →
        ObjectRepresented allocation memory address object) → good allocation state memory)
    (refines : ∀ (ghost : MpzGhost) arguments state entryState result bodyState,
      ParametersTyped declaration.params.toList arguments →
      bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
          (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model primitives) .empty entryState code
          (.returned result bodyState) →
      ClightCallRunAt good program (runtime ghost) projectionIds function
        (GeneratedValueType · declaration.type)
        (nonvoidEntries declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result) :
    ArgumentsArrayRuns good program runtime projectionIds primitives function declaration code := by
  intro ghost arguments state entryState result bodyState typed bound execution reserved allocation
    memory argumentValues caller callerLocals callerTemps continuation temporary relation represent
  have lookup := fun {address object} =>
    CertiLean.Runtime.State.reachedBy_heap (state := state) (arguments := arguments)
      (address := address) (object := object)
  exact refines ghost arguments (state.reachedBy arguments) entryState result bodyState typed bound
    execution reserved allocation memory argumentValues caller callerLocals callerTemps
    continuation temporary
    (relation.of_subheap (smaller := state.reachedBy arguments) rfl
      fun _ _ found => (lookup.mp found).2)
    (tied fun address object found =>
      represent address object (lookup.mp found).1 (lookup.mp found).2)

variable {program : CheckedProgram} {runtime : MpzGhost → Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}

/-- **The array claim under the assumption on the arguments**, at every ghost: no tie on the
caller's heap. -/
theorem ArrayModuleCallRefinesAt.assumed
    (refines : ∀ ghost, @ArrayModuleCallRefinesAt .constant program (runtime ghost) projectionIds P
      function declaration code) :
    ArgumentsArrayRuns
      (@GatedRouteTie .constant (StringsDefined program) (ThunksDefined program)) program
      runtime projectionIds (Source.Model.prims.withArrayCalls.closeCalls P) function declaration
      code :=
  .of_good (fun represented => (GatedCountedTie.of_represented (counts := False) represented).1)
    refines

/-- **The counted array claim under the assumption on the arguments**, at every ghost: no tie and
no counts of the caller's heap. -/
theorem CountedArrayModuleCallRefinesAt.assumed
    (refines : ∀ ghost, @CountedArrayModuleCallRefinesAt .constant program (runtime ghost)
      projectionIds P function declaration code) :
    ArgumentsArrayRuns
      (@GatedCountedTie .constant True (StringsDefined program) (ThunksDefined program))
      program runtime projectionIds (Source.Model.prims.withArrayCalls.closeCalls P) function
      declaration code :=
  .of_good GatedCountedTie.of_represented refines

end CertiLean.EndToEnd
