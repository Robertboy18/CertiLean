/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.EndToEnd.Closing.Ground
import LeanCodegen.Simulation.Concrete.SelfTail.Bind

/-!
# Runs of read-and-return bodies over the ground statics

`GroundCallRefinesFrom` takes a terminating run of the body as a premise. For a body that only
reads a static and returns it, or that cases on a parameter and in the selected arm reads a static
and returns it, this module proves the run:

* `readReturn?`: the static a body reads and returns, for the body
  `let x := name; return x` or `let x := name; inc[persistent] x; return x` with no arguments in
  the application of `name` (the body of a function that returns a closed term);
* `readReturn?_run`: such a body, under `Primitives.withGroundStatics` of every primitives with
  calls closed over every module, runs from every state whose heap holds an uncounted object at
  the address of the static, returns that address, and keeps the heap and the frontier;
* `casesReturn?`: for the body `cases x ...` on a parameter `x` of distinct parameter names and a
  tag, the position of `x` among the parameters and the static that the arm selected for the tag
  (`selectAlt?`) reads and returns (`readReturn?`);
* `casesReturn?_run`: such a body, entered with arguments whose value at that position has that
  tag (`Value.caseTag?`), runs from the frame that binds the parameters, returns the address of
  the static and keeps the heap and the frontier;
* `GroundReturnAt`: the conclusion of `GroundCallRefinesFrom` with the run discharged, for given
  argument values, from one source state; `GroundReadReturnFrom`: `GroundReturnAt` for every
  argument values of the parameter types;
* `GroundCallRefinesFrom.groundReturnAt`: `GroundCallRefinesFrom` gives `GroundReturnAt` for
  arguments from whose frame the body runs to a result and keeps the heap and the frontier;
  `GroundCallRefinesFrom.groundReadReturnFrom` (a read-and-return body of a static of the table)
  and `GroundCallRefinesFrom.groundReturnAt_cases` (a cases body of `casesReturn?`) are its
  instances.
-/
namespace LeanCodegen.EndToEnd

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement

/-- The name the body `code` reads and returns: `name` when `code` binds the full application of
`name` to no arguments and returns the bound variable, either directly (`let x := name; return x`)
or after a persistent increment of it (`let x := name; inc[persistent] x; return x`). -/
def readReturn? : Code .impure → Option Name
  | .let ⟨bound, _, _, .fap name arguments _⟩ (.return result) =>
      if arguments.isEmpty ∧ bound.name = result.name then some name else none
  | .let ⟨bound, _, _, .fap name arguments _⟩ (.inc increased _ _ true (.return result)) =>
      if arguments.isEmpty ∧ increased.name = bound.name ∧ bound.name = result.name then some name
      else none
  | _ => none

/-- Reading a local whose name is that of the local just written gives the written value. -/
theorem read_write_of_name_eq {state : LeanCodegen.Runtime.State} {written read : FVarId}
    {value : LeanCodegen.Runtime.Value} (same : written.name = read.name) :
    (state.write written value).read read = some value := by
  simp [LeanCodegen.Runtime.State.read, LeanCodegen.Runtime.State.write, same]

/--
A read-and-return body of the name of an entry of `statics` (`readReturn?`), under
`Primitives.withGroundStatics statics.staticAddress` of every primitives with its calls closed over
every module `P`, runs from every state whose heap holds an uncounted object at the address of the
name: it returns that address, in a state with the same heap and frontier.
-/
theorem readReturn?_run {primitives : LeanCodegen.Runtime.Primitives} {statics : GroundStatics}
    (P : List (Decl .impure)) {code : Code .impure} {name : Name}
    (read : readReturn? code = some name) {identifier : Clight.Ident}
    (member : (name, identifier) ∈ statics.pointers) {state : LeanCodegen.Runtime.State}
    {object : LeanCodegen.Runtime.HeapObject}
    (lookup : state.heap (statics.address name) = some object)
    (uncounted : object.header.references = .uncounted) :
    ∃ bodyState : LeanCodegen.Runtime.State,
      Exec
          (LeanCodegen.Runtime.model
            ((primitives.withGroundStatics statics.staticAddress).closeCalls P))
          .empty state code (.returned (.heap (statics.address name)) bodyState) ∧
        bodyState.heap = state.heap ∧ bodyState.next = state.next := by
  have call :
      (LeanCodegen.Runtime.model
          ((primitives.withGroundStatics statics.staticAddress).closeCalls P)).call
        name [] state state (.heap (statics.address name)) :=
    Source.closedCall_prim (GroundStatics.withGroundStatics_read primitives member lookup uncounted)
  unfold readReturn? at read
  split at read
  · rename_i bound _ _ callee arguments _ result
    simp only [Array.isEmpty_iff, Option.ite_none_right_eq_some, Option.some.injEq] at read
    obtain ⟨⟨rfl, same⟩, rfl⟩ := read
    refine ⟨state.write bound (.heap (statics.address callee)),
      .letStep (.fullApply .nil call) (.return ?_), rfl, rfl⟩
    exact read_write_of_name_eq same
  · rename_i bound _ _ callee arguments _ increased _ _ result
    simp only [Array.isEmpty_iff, Option.ite_none_right_eq_some, Option.some.injEq] at read
    obtain ⟨⟨rfl, increasedSame, same⟩, rfl⟩ := read
    refine ⟨state.write bound (.heap (statics.address callee)),
      .letStep (.fullApply .nil call)
        (.increment ?_ (LeanCodegen.Runtime.Increment.persistent (.heap (statics.address callee)) _ _ _)
          (.return ?_)), rfl, rfl⟩
    · exact read_write_of_name_eq increasedSame.symm
    · exact read_write_of_name_eq same
  · cases read

/-- For the body `code` that cases on a local (`cases x ...`) and the tag `tag`: when the names
of the parameters `parameters` are distinct and `x` is the parameter at position `index`, and the
arm that `selectAlt?` selects for `tag` reads the static `name` and returns it (`readReturn?`),
the pair of `index` and `name`. -/
def casesReturn? (parameters : List (Param .impure)) (tag : Nat) :
    Code .impure → Option (Nat × Name)
  | .cases cases =>
      if (parameters.map fun parameter => parameter.fvarId.name).Nodup then
        (parameters.findIdx? fun parameter =>
            decide (parameter.fvarId.name = cases.discr.name)).bind fun index =>
          ((selectAlt? tag cases.alts.toList).bind readReturn?).map (index, ·)
      else none
  | _ => none

/-- The tag of a value (`Value.caseTag?`) depends on the state only through its heap. -/
theorem _root_.LeanCodegen.Runtime.Value.caseTag?_eq_of_heap_eq
    {value : LeanCodegen.Runtime.Value} {state other : LeanCodegen.Runtime.State}
    (heap : other.heap = state.heap) :
    value.caseTag? other = value.caseTag? state := by
  cases value <;> simp only [LeanCodegen.Runtime.Value.caseTag?, heap]

/--
A cases body of `casesReturn? parameters tag` with the position `index` and the name `name` of an
entry of `statics`, under `Primitives.withGroundStatics statics.staticAddress` of every primitives
with its calls closed over every module `P`, entered in the state `entryState` that binds
`parameters` to `arguments` (`bindParams`) from `state`, whose argument at position `index` has
the tag `tag` in `state` and whose heap holds an uncounted object at the address of the name: the
body selects the arm for `tag`, returns that address, and ends in a state with the heap and the
frontier of `state`.
-/
theorem casesReturn?_run {primitives : LeanCodegen.Runtime.Primitives} {statics : GroundStatics}
    (P : List (Decl .impure)) {parameters : List (Param .impure)} {code : Code .impure}
    {tag index : Nat} {name : Name}
    (returns : casesReturn? parameters tag code = some (index, name))
    {identifier : Clight.Ident} (member : (name, identifier) ∈ statics.pointers)
    {arguments : List LeanCodegen.Runtime.Value} {discriminant : LeanCodegen.Runtime.Value}
    (argument : arguments[index]? = some discriminant)
    {state entryState : LeanCodegen.Runtime.State}
    (bound :
      bindParams
          (LeanCodegen.Runtime.model
            ((primitives.withGroundStatics statics.staticAddress).closeCalls P))
          parameters arguments state = some entryState)
    (tagged : discriminant.caseTag? state = some tag) {object : LeanCodegen.Runtime.HeapObject}
    (lookup : state.heap (statics.address name) = some object)
    (uncounted : object.header.references = .uncounted) :
    ∃ bodyState : LeanCodegen.Runtime.State,
      Exec
          (LeanCodegen.Runtime.model
            ((primitives.withGroundStatics statics.staticAddress).closeCalls P))
          .empty entryState code (.returned (.heap (statics.address name)) bodyState) ∧
        bodyState.heap = state.heap ∧ bodyState.next = state.next := by
  unfold casesReturn? at returns
  split at returns
  · rename_i cases
    split at returns
    · rename_i distinct
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at returns
      obtain ⟨found, foundEq, returned, ⟨body, selected, read⟩, rfl, rfl⟩ := returns
      obtain ⟨inBounds, sameName, -⟩ := List.findIdx?_eq_some_iff_getElem.mp foundEq
      have sameFVarId : parameters[found].fvarId = cases.discr :=
        congrArg FVarId.mk (of_decide_eq_true sameName)
      have discriminantRead : entryState.read cases.discr = some discriminant := by
        rw [← sameFVarId]
        exact bindParams_read_of_mem_zip distinct bound
          (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr
            ⟨List.getElem?_eq_getElem inBounds, argument⟩))
      obtain ⟨entryHeap, entryNext⟩ := LeanCodegen.Runtime.State.heap_next_of_bindParams bound
      have entryLookup : entryState.heap (statics.address returned) = some object := by
        rw [entryHeap]
        exact lookup
      obtain ⟨bodyState, run, bodyHeap, bodyNext⟩ :=
        readReturn?_run P read member entryLookup uncounted
      exact ⟨bodyState,
        .cases discriminantRead ((LeanCodegen.Runtime.Value.caseTag?_eq_of_heap_eq entryHeap).trans
          tagged) selected run, bodyHeap.trans entryHeap, bodyNext.trans entryNext⟩
    · cases returns
  · cases returns

/-- A state whose heap and frontier are those of the caller's state `state` leaves `state` to the
caller (`Source.Model.leave`). -/
theorem leave_eq_of_heap_next {state bodyState : LeanCodegen.Runtime.State}
    (heap : bodyState.heap = state.heap) (next : bodyState.next = state.next) :
    Source.Model.leave state bodyState = state := by
  obtain ⟨locals, heapState, nextState⟩ := state
  obtain ⟨bodyLocals, bodyHeapState, bodyNextState⟩ := bodyState
  simp only at heap next
  subst heap next
  rfl

/--
The conclusion of `GroundCallRefinesFrom` for a body whose run from the arguments `arguments`
returns `result` and leaves the source state `state` to the caller, with no run of the body as a
premise: for every Clight argument values `argumentValues` that the world `allocation` relates to
`arguments` and that are cast to the parameter types of `function`, the call of `function` from
`memory` returns to the caller a value `resultValue` that the final world relates to `result`, in
a final memory in `AllocationStateRelation` with `state` and the final world, which extends
`allocation`; the call preserves the reserved blocks `reserved`, and `result` has the generated
type of `declaration`.
-/
def GroundReturnAt (program : CheckedProgram) (reserved : Block → Prop)
    (allocation : BlockAllocation) (memory : Memory.State) (state : LeanCodegen.Runtime.State)
    (function : Clight.Function) (declaration : Decl .impure)
    (arguments : List LeanCodegen.Runtime.Value) (result : LeanCodegen.Runtime.Value) : Prop :=
  ∀ (argumentValues : List Value) (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment (clightModel program (dispatcher program)))
    (callerTemps : ClightSemantics.TempEnvironment (clightModel program (dispatcher program)))
    (continuation : ClightSemantics.Continuation (clightModel program (dispatcher program)))
    (temporary : Clight.Ident),
    allocation.ArgumentsRelation arguments argumentValues →
    ArgumentsCasted program (dispatcher program) memory (function.parameters.map Prod.snd)
      argumentValues →
    ∃ resultValue finalMemory finalAllocation traces,
      ClightSemantics.Steps (clightModel program (dispatcher program))
        (Clight1FunctionEntry program (dispatcher program))
        (.calling (.internal function) argumentValues
          (.call (some temporary) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set temporary resultValue) finalMemory) ∧
      allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      AllocationStateRelation dispatcherIds reserved finalAllocation state finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧
      GeneratedValueType result declaration.type

/-- `GroundReturnAt` with the result `result` for every argument values of the parameter types of
`declaration`: the conclusion of `GroundCallRefinesFrom` for a body whose run returns `result`
from every such arguments and leaves the source state `state` to the caller. -/
def GroundReadReturnFrom (program : CheckedProgram) (reserved : Block → Prop)
    (allocation : BlockAllocation) (memory : Memory.State) (state : LeanCodegen.Runtime.State)
    (function : Clight.Function) (declaration : Decl .impure)
    (result : LeanCodegen.Runtime.Value) : Prop :=
  ∀ arguments, ParametersTyped declaration.params.toList arguments →
    GroundReturnAt program reserved allocation memory state function declaration arguments result

/--
`GroundCallRefinesFrom` from a source state `state` in `AllocationStateRelation` with the world,
for arguments `arguments` of the parameter types from whose frame (`bindParams` from
`Source.Model.enter state`) the body runs to `result` in a state with the heap and the frontier
of `state`, gives `GroundReturnAt`: the call returns a value related to `result` and leaves
`state` to the caller.
-/
theorem GroundCallRefinesFrom.groundReturnAt {program : CheckedProgram}
    {statics : GroundStatics} {reserved : Block → Prop} {allocation : BlockAllocation}
    {memory : Memory.State} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines :
      GroundCallRefinesFrom program statics reserved allocation memory function declaration code)
    {state : LeanCodegen.Runtime.State}
    (related : AllocationStateRelation dispatcherIds reserved allocation state memory)
    {arguments : List LeanCodegen.Runtime.Value}
    (typed : ParametersTyped declaration.params.toList arguments)
    {result : LeanCodegen.Runtime.Value}
    (run : ∀ entryState,
      bindParams
          (LeanCodegen.Runtime.model
            ((Source.Model.prims.withGroundStatics statics.staticAddress).closeCalls
              [declaration]))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      ∃ bodyState : LeanCodegen.Runtime.State,
        Exec
            (LeanCodegen.Runtime.model
              ((Source.Model.prims.withGroundStatics statics.staticAddress).closeCalls
                [declaration]))
            .empty entryState code (.returned result bodyState) ∧
          bodyState.heap = state.heap ∧ bodyState.next = state.next) :
    GroundReturnAt program reserved allocation memory state function declaration arguments
      result := by
  intro argumentValues caller callerLocals callerTemps continuation temporary argumentsRelated
    casted
  obtain ⟨entryState, bound⟩ := typed.bindParams_exists
    (primitives := (Source.Model.prims.withGroundStatics statics.staticAddress).closeCalls
      [declaration]) (Source.Model.enter state)
  obtain ⟨bodyState, execution, bodyHeap, bodyNext⟩ := run entryState bound
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended, preserved,
    finalRelated, valueRelated, resultTyped⟩ :=
    refines arguments state entryState _ bodyState typed bound execution argumentValues caller
      callerLocals callerTemps continuation temporary related argumentsRelated casted
  rw [leave_eq_of_heap_next bodyHeap bodyNext] at finalRelated
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extended, preserved,
    finalRelated, valueRelated, resultTyped⟩

/--
`GroundCallRefinesFrom` of a read-and-return body (`readReturn?`) of the name of an entry of the
table, from a source state in `AllocationStateRelation` with the world whose heap holds an
uncounted object at the address of the name, discharges the run of the body: the call returns the
address of the name and leaves that state to the caller (`GroundReadReturnFrom`), for every
argument values of the parameter types.
-/
theorem GroundCallRefinesFrom.groundReadReturnFrom {program : CheckedProgram}
    {statics : GroundStatics} {reserved : Block → Prop} {allocation : BlockAllocation}
    {memory : Memory.State} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines :
      GroundCallRefinesFrom program statics reserved allocation memory function declaration code)
    {name : Name} (read : readReturn? code = some name) {identifier : Clight.Ident}
    (member : (name, identifier) ∈ statics.pointers) {state : LeanCodegen.Runtime.State}
    {object : LeanCodegen.Runtime.HeapObject}
    (lookup : state.heap (statics.address name) = some object)
    (uncounted : object.header.references = .uncounted)
    (related : AllocationStateRelation dispatcherIds reserved allocation state memory) :
    GroundReadReturnFrom program reserved allocation memory state function declaration
      (.heap (statics.address name)) := fun _ typed =>
  refines.groundReturnAt related typed fun entryState bound => by
    obtain ⟨entryHeap, entryNext⟩ := LeanCodegen.Runtime.State.heap_next_of_bindParams bound
    have entryLookup : entryState.heap (statics.address name) = some object := by
      rw [entryHeap]
      exact lookup
    obtain ⟨bodyState, run, bodyHeap, bodyNext⟩ :=
      readReturn?_run (primitives := Source.Model.prims) [declaration] read member entryLookup
        uncounted
    exact ⟨bodyState, run, bodyHeap.trans entryHeap, bodyNext.trans entryNext⟩

/--
`GroundCallRefinesFrom` of a cases body of `casesReturn?` for the tag `tag`, with the position
`index` and the name `name` of an entry of the table, from a source state in
`AllocationStateRelation` with the world whose heap holds an uncounted object at the address of
the name, for arguments of the parameter types whose argument at position `index` has the tag
`tag`, discharges the run of the body: the call returns the address of the name and leaves that
state to the caller (`GroundReturnAt`).
-/
theorem GroundCallRefinesFrom.groundReturnAt_cases {program : CheckedProgram}
    {statics : GroundStatics} {reserved : Block → Prop} {allocation : BlockAllocation}
    {memory : Memory.State} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines :
      GroundCallRefinesFrom program statics reserved allocation memory function declaration code)
    {state : LeanCodegen.Runtime.State}
    (related : AllocationStateRelation dispatcherIds reserved allocation state memory)
    {arguments : List LeanCodegen.Runtime.Value}
    (typed : ParametersTyped declaration.params.toList arguments) {tag index : Nat} {name : Name}
    (returns : casesReturn? declaration.params.toList tag code = some (index, name))
    {identifier : Clight.Ident} (member : (name, identifier) ∈ statics.pointers)
    {discriminant : LeanCodegen.Runtime.Value} (argument : arguments[index]? = some discriminant)
    (tagged : discriminant.caseTag? state = some tag) {object : LeanCodegen.Runtime.HeapObject}
    (lookup : state.heap (statics.address name) = some object)
    (uncounted : object.header.references = .uncounted) :
    GroundReturnAt program reserved allocation memory state function declaration arguments
      (.heap (statics.address name)) :=
  refines.groundReturnAt related typed fun _ bound =>
    casesReturn?_run (primitives := Source.Model.prims) (state := Source.Model.enter state)
      [declaration] returns member argument bound
      ((LeanCodegen.Runtime.Value.caseTag?_eq_of_heap_eq (state := state)
        (other := Source.Model.enter state) rfl).trans tagged) lookup uncounted

end LeanCodegen.EndToEnd
