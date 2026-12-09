/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Simulation.Concrete.Heap.CallLet
import LeanCodegen.Simulation.Concrete.Heap.ModuleCallRec

/-!
# Count floors after a counted call

A closed call of a counted callee (whose body is a call-free counted run, `CountedRunReady`) lowers
every single-threaded count of the caller's heap at an address `a` by less than the largest floor
of a parameter bound to `a`, and at least `1` (`CountsDropWithin.entryBound`): a `dec` of the body
needs a floor above `1` on its local and lowers every floor above `1` by one, an `inc` raises one
count together with the floor of its own local, and a projection binds a local at the zero floor.
So a caller at `CountsAtLeast floor` is at `CountsAtLeast (fun y => floor y - bound)` after the
call when every parameter floor of the callee is at most `bound + 1`.

* `CountsDropWithin bound floor heap source`: every single-threaded count `c₀` of `heap` at an
  address `a` is a single-threaded count `c` of `source` with `c₀ < c + bound a`, and
  `c₀ + floor x ≤ c + bound a` for every local `x` with `0 < floor x` that names `a`. Its steps:
  `bindParams_enter` (the entry of a callee, from a positive `bound` and parameter floors at most
  `bound a` on arguments `.heap a`), `write_of_eq_zero`, `increment` (at `raiseFloor`),
  `decrementNonfinal` (at `lowerFloor`, from a floor above `1`), and `call` (at the floors lowered
  by `releases`, from a call that drops each count within a bound met by a local of the caller).
* `CountsDropWithin.entryBound`: the bound at the entry of a callee, at most `bound + 1` when every
  parameter floor is (`entryBound_le`).
* `CallsDropWithin primitives signatures`: the calls of the counted signatures keep the caller's
  reads and drop the counts within `entryBound`; `CountsAtLeast.call` and `CountsDropWithin.call`
  are its steps on the caller's facts.
* `CountedCallRunReady.countsDropWithin`: every terminating run of a counted-ready body with calls
  that meet `CallsDropWithin` keeps `CountsDropWithin`; call-free bodies are the case
  `CountedCallRunReady.ofCountedRunReady` at no signatures.
* `CountedCallees.countsDropWithin_of_closedCall`: the count drop of a closed call of a counted
  callee, and `CountedCallees.countsAtLeast_of_closedCall`,
  `CountedCallees.countsAtLeast_after_callLet` its forms on the caller's `CountsAtLeast`.
* `CountedSignature.floor_le_releases`: every parameter floor of a signature is at most
  `releases + 1`, so `bound := signature.releases` meets the premise of the bound.
* `LocatedEntryRelation.countedCalleeLetRecursive_countsAtLeast`: the counted call
  `let` of a counted callee at the facts `CountsAtLeast floor` before and
  `CountsAtLeast (fun y => floor y - bound)` after, from the static premises alone.

`Heap/CallRun.lean` uses the bound for the counted simulation of `CountedCallRunReady` bodies
that call call-free counted callees.
`Heap/ModuleRun.lean` gives it for the closed calls of a `CountedModule`, whose callees call
(`CountedModule.callsDropWithin`), and `Heap/ModuleBoundary.lean` the closed-call `HeapBoundary`
of a `CountedModule` (`CountedModule.heapBoundary_of_closedCall`).

The room premises (`CountsFit count` of `CountsDropWithin.increment`, `CountsFit (headroom + cost)`
of the call theorems) are not a weakening: under the saturating increment the statements without
them are false, since an object of single-threaded count `2 ^ 31 - 1` under `inc x; dec x` ends
`RefCount.stuck` (the increment saturates and the decrement keeps `stuck`), which no floor and no
`CountsDropWithin` accepts.

Claim level (1): the source calls are closed calls of `Source.closedCall` over
`Runtime.model primitives`.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
open LeanCodegen.Simulation.Concrete.Heap

/--
`CountsDropWithin bound floor heap source`: every object of `heap` at an address `a` with a
single-threaded count `references` is, in `source`, an object with a single-threaded count
`laterReferences` such that `references < laterReferences + bound a`, and
`references + floor x ≤ laterReferences + bound a` for every local `x` with `0 < floor x` that
`source` binds to `a`.
-/
def CountsDropWithin (bound : Runtime.Address → Nat) (floor : FVarId → Nat) (heap : Runtime.Heap)
    (source : Runtime.State) : Prop :=
  ∀ address object references, heap address = some object →
    object.header.references = .singleThreaded references →
      ∃ later laterReferences, source.heap address = some later ∧
        later.header.references = .singleThreaded laterReferences ∧
          references < laterReferences + bound address ∧
            ∀ fvarId, 0 < floor fvarId → source.read fvarId = some (.heap address) →
              references + floor fvarId ≤ laterReferences + bound address

namespace CountsDropWithin

/-- A pointwise lower floor keeps `CountsDropWithin`. -/
theorem mono {bound : Runtime.Address → Nat} {floor lower : FVarId → Nat} {heap : Runtime.Heap}
    {source : Runtime.State} (drop : CountsDropWithin bound floor heap source)
    (le : ∀ fvarId, lower fvarId ≤ floor fvarId) :
    CountsDropWithin bound lower heap source := by
  intro address object references lookup single
  obtain ⟨later, laterReferences, laterLookup, laterSingle, lt, reads⟩ :=
    drop address object references lookup single
  refine ⟨later, laterReferences, laterLookup, laterSingle, lt, fun fvarId positive read => ?_⟩
  have := reads fvarId (Nat.lt_of_lt_of_le positive (le fvarId)) read
  have := le fvarId
  omega

/-- Writing a local at the zero floor keeps `CountsDropWithin`. -/
theorem write_of_eq_zero {bound : Runtime.Address → Nat} {floor : FVarId → Nat}
    {heap : Runtime.Heap}
    {state : Runtime.State} {written : FVarId} {value : Runtime.Value}
    (drop : CountsDropWithin bound floor heap state) (unclaimed : floor written = 0) :
    CountsDropWithin bound floor heap (state.write written value) := by
  intro address object references lookup single
  obtain ⟨later, laterReferences, laterLookup, laterSingle, lt, reads⟩ :=
    drop address object references lookup single
  refine ⟨later, laterReferences, laterLookup, laterSingle, lt, fun fvarId positive read => ?_⟩
  rw [Runtime.State.read_write] at read
  split at read
  · rename_i same
    cases LeanCodegen.EmitC.SemanticBridge.fvarId_eq_of_name_eq same
    rw [unclaimed] at positive
    exact absurd positive (Nat.lt_irrefl 0)
  · exact reads fvarId positive read

/-- Writing a local whose floor is at most `bound a` when its value is `.heap a` keeps
`CountsDropWithin` from a state whose heap is `heap`. -/
theorem write_of_le {bound : Runtime.Address → Nat} {floor : FVarId → Nat} {heap : Runtime.Heap}
    {state : Runtime.State} {written : FVarId} {value : Runtime.Value}
    (drop : CountsDropWithin bound floor heap state) (heap_eq : state.heap = heap)
    (le : ∀ address, value = .heap address → floor written ≤ bound address) :
    CountsDropWithin bound floor heap (state.write written value) := by
  intro address object references lookup single
  obtain ⟨later, laterReferences, laterLookup, laterSingle, lt, reads⟩ :=
    drop address object references lookup single
  refine ⟨later, laterReferences, laterLookup, laterSingle, lt, fun fvarId positive read => ?_⟩
  rw [Runtime.State.read_write] at read
  split at read
  · rename_i same
    cases LeanCodegen.EmitC.SemanticBridge.fvarId_eq_of_name_eq same
    rw [heap_eq, lookup] at laterLookup
    cases laterLookup
    rw [single] at laterSingle
    cases laterSingle
    have := le address (Option.some.inj read)
    omega
  · exact reads fvarId positive read

/-- Binding parameters whose floors are at most `bound a` when their arguments are `.heap a`
keeps `CountsDropWithin` from a state whose heap is `heap`. -/
theorem bindParams {primitives : Runtime.Primitives} {bound : Runtime.Address → Nat}
    {floor : FVarId → Nat} {heap : Runtime.Heap} :
    ∀ {parameters : List (Param .impure)} {arguments : List Runtime.Value}
      {state entryState : Runtime.State},
      LeanCodegen.bindParams (Runtime.model primitives) parameters arguments state =
        some entryState →
      state.heap = heap →
      (∀ pair ∈ parameters.zip arguments, ∀ address, pair.2 = .heap address →
        floor pair.1.fvarId ≤ bound address) →
      CountsDropWithin bound floor heap state → CountsDropWithin bound floor heap entryState
  | [], [], state, entryState, binding, _, _, drop => by
      simp only [LeanCodegen.bindParams] at binding
      cases binding
      exact drop
  | [], _ :: _, _, _, binding, _, _, _ => by simp [LeanCodegen.bindParams] at binding
  | _ :: _, [], _, _, binding, _, _, _ => by simp [LeanCodegen.bindParams] at binding
  | parameter :: parameters, argument :: arguments, state, entryState, binding, heap_eq, le,
      drop => by
      simp only [LeanCodegen.bindParams] at binding
      exact CountsDropWithin.bindParams (state := state.write parameter.fvarId argument) binding
        heap_eq
        (fun pair member =>
          le pair (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ member))
        (drop.write_of_le heap_eq
          (le (parameter, argument) (by rw [List.zip_cons_cons]; exact List.mem_cons_self)))

/-- **Entry.** Binding parameters whose floors are at most `bound a` when their arguments are
`.heap a`, for a positive `bound`, in the fresh frame `Source.Model.enter state` gives
`CountsDropWithin bound floor state.heap`. -/
theorem bindParams_enter {primitives : Runtime.Primitives} {bound : Runtime.Address → Nat}
    {floor : FVarId → Nat} {parameters : List (Param .impure)}
    {arguments : List Runtime.Value} {state entryState : Runtime.State}
    (positive : ∀ address, 0 < bound address)
    (le : ∀ pair ∈ parameters.zip arguments, ∀ address, pair.2 = .heap address →
      floor pair.1.fvarId ≤ bound address)
    (binding : LeanCodegen.bindParams (Runtime.model primitives) parameters arguments
      (Source.Model.enter state) = some entryState) :
    CountsDropWithin bound floor state.heap entryState :=
  CountsDropWithin.bindParams (state := Source.Model.enter state) binding rfl le
    (fun address object references lookup single =>
      ⟨object, references, lookup, single, by have := positive address; omega,
        fun _ _ read => nomatch read⟩)

/-- A nonpersistent increment by `count` of the value of `x`, in a state whose objects have room
for `count` more references (`room`), keeps `CountsDropWithin` at the raised floor
`raiseFloor floor x count`: the count it changes grows by `count`, and only the floor of `x`
grows, by `count`. `CountsDropWithin` excludes stuck objects at a positive floor; without `room`
the increment can make the count stuck and the statement is false. -/
theorem increment {bound : Runtime.Address → Nat} {floor : FVarId → Nat} {heap : Runtime.Heap}
    {objectId : FVarId} {value : Runtime.Value} {count : Nat} {check : Bool}
    {source later : Runtime.State} (drop : CountsDropWithin bound floor heap source)
    (read : source.read objectId = some value)
    (step : LeanCodegen.Runtime.Increment value count check false source later)
    (room : CountsFit count source) :
    CountsDropWithin bound (CountsAtLeast.raiseFloor floor objectId count) heap later := by
  cases step with
  | taggedChecked =>
      intro address object references lookup single
      obtain ⟨found, laterReferences, foundLookup, foundSingle, lt, reads⟩ :=
        drop address object references lookup single
      refine ⟨found, laterReferences, foundLookup, foundSingle, lt,
        fun fvarId positive fvarRead => ?_⟩
      unfold CountsAtLeast.raiseFloor at positive ⊢
      split
      · rename_i raised
        cases LeanCodegen.EmitC.SemanticBridge.fvarId_eq_of_name_eq raised.1
        rw [read] at fvarRead
        cases fvarRead
      · rename_i kept
        simp only [kept, ↓reduceIte] at positive
        exact reads fvarId positive fvarRead
  | heap stepLookup =>
      rename_i stepObject stepAddress
      intro address object references lookup single
      obtain ⟨found, laterReferences, foundLookup, foundSingle, lt, reads⟩ :=
        drop address object references lookup single
      by_cases same : address = stepAddress
      · subst same
        obtain rfl : found = stepObject := Option.some.inj (foundLookup.symm.trans stepLookup)
        refine ⟨found.withReferences (found.header.references.increment count),
          laterReferences + count,
          by simp [LeanCodegen.Runtime.State.replaceObject, LeanCodegen.Runtime.Heap.insert],
          by
            have own := room _ _ stepLookup
            rw [foundSingle] at own
            rw [foundSingle]
            exact LeanCodegen.Runtime.RefCount.increment_singleThreaded_of_lt own,
          by omega, fun fvarId positive fvarRead => ?_⟩
        have sourceRead : source.read fvarId = some (.heap address) := by
          simpa only [LeanCodegen.Runtime.State.replaceObject_read] using fvarRead
        unfold CountsAtLeast.raiseFloor at positive ⊢
        split
        · rename_i raised
          have := reads fvarId raised.2 sourceRead
          omega
        · rename_i kept
          simp only [kept, ↓reduceIte] at positive
          have := reads fvarId positive sourceRead
          omega
      · refine ⟨found, laterReferences,
          by simp [LeanCodegen.Runtime.State.replaceObject, LeanCodegen.Runtime.Heap.insert,
            same, foundLookup],
          foundSingle, lt, fun fvarId positive fvarRead => ?_⟩
        have sourceRead : source.read fvarId = some (.heap address) := by
          simpa only [LeanCodegen.Runtime.State.replaceObject_read] using fvarRead
        unfold CountsAtLeast.raiseFloor at positive ⊢
        split
        · rename_i raised
          cases LeanCodegen.EmitC.SemanticBridge.fvarId_eq_of_name_eq raised.1
          rw [read] at sourceRead
          cases sourceRead
          exact absurd rfl same
        · rename_i kept
          simp only [kept, ↓reduceIte] at positive
          exact reads fvarId positive sourceRead

/-- A non-final decrement of the value of a local `x` with `1 < floor x` keeps `CountsDropWithin`
at the lowered floor `lowerFloor floor`: the count it changes drops by one, and every floor above
`1` drops by one. -/
theorem decrementNonfinal {bound : Runtime.Address → Nat} {floor : FVarId → Nat}
    {heap : Runtime.Heap}
    {objectId : FVarId} {value : Runtime.Value} {check : Bool} {knownObjects : Option Nat}
    {source later : Runtime.State} (drop : CountsDropWithin bound floor heap source)
    (read : source.read objectId = some value) (shared : 1 < floor objectId)
    (step :
      LeanCodegen.Runtime.DecrementNonfinal value check false knownObjects source later) :
    CountsDropWithin bound (CountsAtLeast.lowerFloor floor) heap later := by
  cases step with
  | taggedChecked => exact drop.mono (CountsAtLeast.lowerFloor_le floor)
  | heap stepLookup decrement =>
      rename_i stepObject newReferences stepAddress
      intro address object references lookup single
      obtain ⟨found, laterReferences, foundLookup, foundSingle, lt, reads⟩ :=
        drop address object references lookup single
      by_cases same : address = stepAddress
      · subst same
        obtain rfl : found = stepObject := Option.some.inj (foundLookup.symm.trans stepLookup)
        rw [foundSingle] at decrement
        obtain ⟨k, rfl⟩ : ∃ k, laterReferences = k + 2 := by
          match laterReferences, decrement with
          | k + 2, _ => exact ⟨k, rfl⟩
        simp only [LeanCodegen.Runtime.RefCount.decrementNonfinal,
          Option.some.injEq] at decrement
        subst decrement
        have objectBound := reads objectId (Nat.lt_trans Nat.zero_lt_one shared) read
        refine ⟨found.withReferences (.singleThreaded (k + 1)), k + 1,
          by simp [LeanCodegen.Runtime.State.replaceObject, LeanCodegen.Runtime.Heap.insert],
          rfl, by omega, fun fvarId positive fvarRead => ?_⟩
        have sourceRead : source.read fvarId = some (.heap address) := by
          simpa only [LeanCodegen.Runtime.State.replaceObject_read] using fvarRead
        have floorPositive := Nat.lt_of_lt_of_le positive (CountsAtLeast.lowerFloor_le floor fvarId)
        have := reads fvarId floorPositive sourceRead
        unfold CountsAtLeast.lowerFloor at positive ⊢
        split <;> omega
      · refine ⟨found, laterReferences,
          by simp [LeanCodegen.Runtime.State.replaceObject, LeanCodegen.Runtime.Heap.insert,
            same, foundLookup],
          foundSingle, lt, fun fvarId positive fvarRead => ?_⟩
        have sourceRead : source.read fvarId = some (.heap address) := by
          simpa only [LeanCodegen.Runtime.State.replaceObject_read] using fvarRead
        have le := CountsAtLeast.lowerFloor_le floor fvarId
        have := reads fvarId (Nat.lt_of_lt_of_le positive le) sourceRead
        omega

/-- **Calls.** A call that keeps the caller's reads (`reads`) and lowers every single-threaded
count of the caller's heap at an address `a` by less than `calleeBound a` (`calleeDrop`) keeps
`CountsDropWithin` at the floors lowered by `releases`, when `calleeBound a ≤ releases + 1` and
either `calleeBound a ≤ 1` or the caller binds a local of floor at least `calleeBound a` to `a`. -/
theorem call {bound calleeBound : Runtime.Address → Nat} {floor : FVarId → Nat}
    {heap : Runtime.Heap} {releases : Nat} {state final : Runtime.State}
    (drop : CountsDropWithin bound floor heap state)
    (reads : ∀ fvarId, final.read fvarId = state.read fvarId)
    (calleeDrop : CountsDropWithin calleeBound (fun _ => 0) state.heap final)
    (le : ∀ address, calleeBound address ≤ releases + 1)
    (witness :
      ∀ address, calleeBound address ≤ 1 ∨
        ∃ fvarId, state.read fvarId = some (.heap address) ∧ calleeBound address ≤ floor fvarId) :
    CountsDropWithin bound (fun fvarId => floor fvarId - releases) heap final := by
  intro address object references lookup single
  obtain ⟨later, laterReferences, laterLookup, laterSingle, lt, laterReads⟩ :=
    drop address object references lookup single
  obtain ⟨found, foundReferences, foundLookup, foundSingle, foundLt, -⟩ :=
    calleeDrop address later laterReferences laterLookup laterSingle
  have calleeLe := le address
  refine ⟨found, foundReferences, foundLookup, foundSingle, ?_, fun fvarId positive read => ?_⟩
  · rcases witness address with small | ⟨witnessId, witnessRead, witnessLe⟩
    · omega
    · by_cases zero : calleeBound address = 0
      · omega
      · have := laterReads witnessId (by omega) witnessRead
        omega
  · rw [reads] at read
    have positive' : 0 < floor fvarId - releases := positive
    have := laterReads fvarId (by omega) read
    show references + (floor fvarId - releases) ≤ foundReferences + bound address
    omega

/-- `entryBound floor parameters arguments a`: the largest floor of a parameter that `arguments`
binds to `.heap a`, and at least `1`; the bound of `CountsDropWithin` at the entry of a callee
(`bindParams_enter` by `one_le_entryBound` and `le_entryBound`). -/
def entryBound (floor : FVarId → Nat) :
    List (Param .impure) → List Runtime.Value → Runtime.Address → Nat
  | parameter :: parameters, argument :: arguments, address =>
      max (if argument = .heap address then floor parameter.fvarId else 1)
        (entryBound floor parameters arguments address)
  | _, _, _ => 1

/-- `entryBound` is at least `1`. -/
theorem one_le_entryBound (floor : FVarId → Nat) :
    ∀ (parameters : List (Param .impure)) (arguments : List Runtime.Value)
      (address : Runtime.Address), 1 ≤ entryBound floor parameters arguments address
  | _ :: parameters, _ :: arguments, address =>
      Nat.le_trans (one_le_entryBound floor parameters arguments address) (Nat.le_max_right _ _)
  | [], _, _ => by simp [entryBound]
  | _ :: _, [], _ => by simp [entryBound]

/-- The floor of a parameter bound to `.heap a` is at most `entryBound … a`. -/
theorem le_entryBound (floor : FVarId → Nat) :
    ∀ {parameters : List (Param .impure)} {arguments : List Runtime.Value}
      {pair : Param .impure × Runtime.Value}, pair ∈ parameters.zip arguments →
      ∀ address, pair.2 = .heap address →
        floor pair.1.fvarId ≤ entryBound floor parameters arguments address
  | parameter :: parameters, argument :: arguments, pair, member, address, heap_eq => by
      rw [List.zip_cons_cons] at member
      rw [entryBound]
      rcases List.mem_cons.1 member with rfl | member
      · dsimp only at heap_eq ⊢
        rw [ite_eq_left heap_eq]
        exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_entryBound floor member address heap_eq) (Nat.le_max_right _ _)
  | [], _, _, member, _, _ => by simp at member
  | _ :: _, [], _, member, _, _ => by simp at member

/-- `entryBound … a` is at most `1`, or at most the floor of a parameter bound to `.heap a`. -/
theorem entryBound_cases (floor : FVarId → Nat) :
    ∀ (parameters : List (Param .impure)) (arguments : List Runtime.Value)
      (address : Runtime.Address),
      entryBound floor parameters arguments address ≤ 1 ∨
        ∃ pair ∈ parameters.zip arguments, pair.2 = .heap address ∧
          entryBound floor parameters arguments address ≤ floor pair.1.fvarId
  | parameter :: parameters, argument :: arguments, address => by
      have rest := entryBound_cases floor parameters arguments address
      have one := one_le_entryBound floor parameters arguments address
      have tail :
          ∀ pair ∈ parameters.zip arguments,
            pair ∈ (parameter :: parameters).zip (argument :: arguments) :=
        fun pair member => by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ member
      have tailCase :
          entryBound floor parameters arguments address ≤ 1 ∨
            ∃ pair ∈ (parameter :: parameters).zip (argument :: arguments),
              pair.2 = .heap address ∧
                entryBound floor parameters arguments address ≤ floor pair.1.fvarId := by
        rcases rest with small | ⟨pair, member, heap_eq, le⟩
        · exact .inl small
        · exact .inr ⟨pair, tail pair member, heap_eq, le⟩
      rw [entryBound]
      by_cases heap_eq : argument = .heap address
      · rw [ite_eq_left heap_eq, Nat.max_def]
        split
        · exact tailCase
        · exact .inr ⟨(parameter, argument),
            by rw [List.zip_cons_cons]; exact List.mem_cons_self, heap_eq, Nat.le_refl _⟩
      · rw [ite_eq_right heap_eq, Nat.max_def, ite_eq_left one]
        exact tailCase
  | [], _, _ => .inl (by simp [entryBound])
  | _ :: _, [], _ => .inl (by simp [entryBound])

/-- `entryBound` is at most `bound + 1` when every parameter floor is. -/
theorem entryBound_le {floor : FVarId → Nat} {parameters : List (Param .impure)}
    {arguments : List Runtime.Value} {bound : Nat}
    (le : ∀ parameter ∈ parameters, floor parameter.fvarId ≤ bound + 1)
    (address : Runtime.Address) : entryBound floor parameters arguments address ≤ bound + 1 := by
  rcases entryBound_cases floor parameters arguments address with small | ⟨pair, member, -, below⟩
  · omega
  · exact Nat.le_trans below (le pair.1 (List.of_mem_zip member).1)

end CountsDropWithin

/-- Every element of a list of naturals is at most its `foldr max 0`. -/
private theorem le_foldr_max : ∀ {values : List Nat} {value : Nat}, value ∈ values →
    value ≤ values.foldr max 0
  | head :: tail, value, member => by
      rw [List.foldr_cons]
      rcases List.mem_cons.1 member with rfl | member
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_foldr_max member) (Nat.le_max_right _ _)

/-- Every parameter floor of a counted signature is at most `releases + 1`. -/
theorem CountedSignature.floor_le_releases
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    (signature : CountedSignature certified program runtime) :
    ∀ parameter ∈ signature.callee.declaration.params.toList,
      signature.floor parameter.fvarId ≤ signature.releases + 1 := by
  intro parameter member
  have := le_foldr_max
    (List.mem_map_of_mem (f := fun parameter : Param .impure => signature.floor parameter.fvarId)
      member)
  unfold CountedSignature.releases
  omega

/-- A call whose reads are back (`reads`) and that lowers every single-threaded count of the
caller's heap at an address `a` by less than `calleeBound a ≤ releases + 1` (`calleeDrop`, `le`)
goes from `CountsAtLeast floor` to `CountsAtLeast (fun y => floor y - releases)`. -/
theorem CountsAtLeast.call {floor : FVarId → Nat} {calleeBound : Runtime.Address → Nat}
    {releases : Nat} {state final : Runtime.State} (atLeast : CountsAtLeast floor state)
    (reads : ∀ fvarId, final.read fvarId = state.read fvarId)
    (calleeDrop : CountsDropWithin calleeBound (fun _ => 0) state.heap final)
    (le : ∀ address, calleeBound address ≤ releases + 1) :
    CountsAtLeast (fun fvarId => floor fvarId - releases) final := by
  intro fvarId address positive read
  have positive' : 0 < floor fvarId - releases := positive
  rw [reads] at read
  obtain ⟨object, references, lookup, single, ge⟩ := atLeast fvarId address (by omega) read
  obtain ⟨found, laterReferences, foundLookup, foundSingle, lt, -⟩ :=
    calleeDrop address object references lookup single
  have := le address
  exact ⟨found, laterReferences, foundLookup, foundSingle,
    show floor fvarId - releases ≤ laterReferences by omega⟩

/-- Every argument that evaluates, from `source`, from a variable whose floor is at least the
floor `calleeFloor` of its parameter is the value of such a variable. -/
theorem EvalArgs.exists_read {primitives : Runtime.Primitives}
    {floor calleeFloor : FVarId → Nat} {source : Runtime.State} :
    ∀ {arguments : List (Arg .impure)} {values : List Runtime.Value}
      {parameters : List (Param .impure)},
      EvalArgs (Runtime.model primitives) source arguments values →
      (∀ pair ∈ arguments.zip parameters,
        ∃ fvarId, pair.1 = .fvar fvarId ∧ calleeFloor pair.2.fvarId ≤ floor fvarId) →
      ∀ pair ∈ parameters.zip values,
        ∃ fvarId, source.read fvarId = some pair.2 ∧ calleeFloor pair.1.fvarId ≤ floor fvarId
  | _, _, [], _, _, _, member => by simp at member
  | [], [], _ :: _, .nil, _, _, member => by simp at member
  | argument :: _, value :: values, parameter :: parameters, .cons head tail, meets, pair,
      member => by
      change pair ∈ (parameter, value) :: parameters.zip values at member
      rcases List.mem_cons.1 member with rfl | member
      · obtain ⟨fvarId, argument_eq, le⟩ :=
          meets (argument, parameter) (by rw [List.zip_cons_cons]; exact List.mem_cons_self)
        subst argument_eq
        exact ⟨fvarId, head.fvar_read, le⟩
      · exact EvalArgs.exists_read tail
          (fun pair member =>
            meets pair (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ member))
          pair member

/--
`CallsDropWithin primitives signatures`: every call of `primitives.call` of a name with a counted
signature (`signatures`), on arguments that meet the parameter floors in the caller's heap
(`ParametersAtLeast`), keeps the caller's reads, and at every headroom `h`, from a caller heap
whose objects have room for `h + signature.cost` more references (`CountsFit`), lowers every
single-threaded count of the caller's heap at an address `a` by less than
`CountsDropWithin.entryBound … a`, the largest floor of a parameter bound to `a`, and at least
`1`, and ends with room for `h`. `CountsDropWithin` excludes stuck objects: a count it constrains
stays single-threaded. `CountsFit` accepts them.
-/
def CallsDropWithin
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} (primitives : Runtime.Primitives)
    (signatures : Name → Option (CountedSignature certified program runtime)) : Prop :=
  ∀ {name : Name} {signature : CountedSignature certified program runtime}
    {values : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value},
    signatures name = some signature →
      ParametersAtLeast signature.floor state.heap signature.callee.declaration.params.toList
        values →
        primitives.call name values state finalState result →
          (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
            ∀ headroom, CountsFit (headroom + signature.cost) state →
              CountsDropWithin
                  (CountsDropWithin.entryBound signature.floor
                    signature.callee.declaration.params.toList values)
                  (fun _ => 0) state.heap finalState ∧
                CountsFit headroom finalState

/--
**Counted runs keep the count drop.** Every terminating run of a body with `CountedCallRunReady …
signatures headroom floor code` whose calls drop the counts within their entry bounds
(`CallsDropWithin primitives signatures`), from a state with `CountsAtLeast floor` and
`CountsDropWithin bound floor heap` and room for `headroom` more references (`CountsFit`), in
every join environment, ends in a state where every single-threaded count of `heap` at an address
`a` is single-threaded and has dropped by less than `bound a`
(`CountsDropWithin bound (fun _ => 0) heap`), with room for `finalHeadroom`. The conclusion
excludes stuck objects (a constrained count stays single-threaded); the room premise rules out
saturating increments. Call-free bodies are the case
`CountedCallRunReady.ofCountedRunReady` at `signatures := fun _ => none`, where `calls` holds
vacuously.
-/
theorem CountedCallRunReady.countsDropWithin
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {finalHeadroom headroom : Nat} {floor : FVarId → Nat} {code : Code .impure}
    {bound : Runtime.Address → Nat} {heap : Runtime.Heap}
    (calls : CallsDropWithin primitives signatures)
    (ready :
      CountedCallRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures finalHeadroom headroom floor code) :
    ∀ {joins : JoinEnv} {state : Runtime.State} {value : Runtime.Value}
      {final : Runtime.State},
      CountsAtLeast floor state → CountsFit headroom state →
        CountsDropWithin bound floor heap state →
          Exec (Runtime.model primitives) joins state code (.returned value final) →
            CountsDropWithin bound (fun _ => 0) heap final ∧ CountsFit finalHeadroom final := by
  induction ready with
  | «return» fvarId _ le =>
      intro joins state value final _ fits drop execution
      obtain ⟨_, -, returned⟩ := (Exec.return_iff _ _ _ _ _).1 execution
      cases returned
      exact ⟨drop.mono fun _ => Nat.zero_le _, fits.mono le⟩
  | projection _ _ _ valueShape _ unclaimed _ nextDrop =>
      intro joins state value final above fits drop execution
      obtain ⟨evaluated, result, evaluation, next⟩ := (Exec.let_iff _ _ _ _ _ _).1 execution
      rw [valueShape] at evaluation
      obtain ⟨object, -, projection⟩ :=
        (EvalLet.objectProjection_iff _ _ _ _ _ _ _).1 evaluation
      cases projection
      exact
        nextDrop (above.write_of_eq_zero unclaimed) (fits.write _ _)
          (drop.write_of_eq_zero unclaimed) next
  | inc _ _ _ _ nextDrop =>
      intro joins state value final above fits drop execution
      obtain ⟨object, incremented, read, increment, next⟩ :=
        (Exec.increment_iff _ _ _ _ _ _ _ _ _).1 execution
      have room := fits.mono (Nat.le_add_left _ _)
      exact
        nextDrop (above.increment read increment room) (fits.increment increment)
          (drop.increment read increment room) next
  | @dec _ floor _ _ _ decrementRefinement _ _ _ shared _ nextDrop =>
      intro joins state value final above fits drop execution
      obtain ⟨object, decremented, read, decrement, next⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).1 execution
      have nonfinal :=
        CountsAbove.decrementNonfinal_of_referenceDecrement above.countsAbove
          (floor := fun fvarId => floor fvarId - 1) (Nat.sub_pos_of_lt shared) read
          (decrementRefinement.decrement decrement)
      exact
        nextDrop (above.decrementNonfinal nonfinal) (fits.decrementNonfinal nonfinal)
          (drop.decrementNonfinal read shared nonfinal) next
  | @checkedDec _ floor _ _ _ _ _ decrementRefinement _ _ _ shared _ nextDrop =>
      intro joins state value final above fits drop execution
      obtain ⟨object, decremented, read, decrement, next⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).1 execution
      have nonfinal :=
        CountsAbove.decrementNonfinal_of_referenceDecrement above.countsAbove
          (floor := fun fvarId => floor fvarId - 1) (Nat.sub_pos_of_lt shared) read
          (decrementRefinement.decrement decrement)
      exact
        nextDrop (above.decrementNonfinal nonfinal) (fits.decrementNonfinal nonfinal)
          (drop.decrementNonfinal read shared nonfinal) next
  | @decCall _ floor _ _ _ decrementRefinement _ _ shared _ nextDrop =>
      intro joins state value final above fits drop execution
      obtain ⟨object, decremented, read, decrement, next⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).1 execution
      have nonfinal :=
        CountsAbove.decrementNonfinal_of_referenceDecrement above.countsAbove
          (floor := fun fvarId => floor fvarId - 1) (Nat.sub_pos_of_lt shared) read
          (decrementRefinement.decrement decrement)
      exact
        nextDrop (above.decrementNonfinal nonfinal) (fits.decrementNonfinal nonfinal)
          (drop.decrementNonfinal read shared nonfinal) next
  | persistentInc _ nextDrop =>
      intro joins state value final above fits drop execution
      obtain ⟨object, incremented, -, increment, next⟩ :=
        (Exec.increment_iff _ _ _ _ _ _ _ _ _).1 execution
      cases increment
      exact nextDrop above fits drop next
  | persistentDec decrementRefinement _ nextDrop =>
      intro joins state value final above fits drop execution
      obtain ⟨object, decremented, -, decrement, next⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).1 execution
      obtain rfl := decrementRefinement.persistent_state_eq decrement
      exact nextDrop above fits drop next
  | @call headroom floor declaration _ signature callLet _ signature_eq _ meets unclaimed _ _ _
      nextDrop =>
      intro joins state value final above fits drop execution
      obtain ⟨evaluated, result, evaluation, next⟩ := (Exec.let_iff _ _ _ _ _ _).1 execution
      rw [callLet.value_eq] at evaluation
      obtain ⟨values, argumentsEvaluation, called⟩ := Source.evalLet_fap_inv evaluation
      obtain ⟨reads, rest⟩ :=
        calls signature_eq (ParametersAtLeast.of_evalArgs above argumentsEvaluation meets) called
      obtain ⟨calleeDrop, calleeFits⟩ := rest headroom fits
      have le := CountsDropWithin.entryBound_le (arguments := values) signature.floor_le_releases
      have witness :
          ∀ address,
            CountsDropWithin.entryBound signature.floor
                signature.callee.declaration.params.toList values address ≤ 1 ∨
              ∃ fvarId, state.read fvarId = some (.heap address) ∧
                CountsDropWithin.entryBound signature.floor
                  signature.callee.declaration.params.toList values address ≤ floor fvarId := by
        intro address
        rcases CountsDropWithin.entryBound_cases signature.floor
            signature.callee.declaration.params.toList values address with
          small | ⟨pair, member, heap_eq, below⟩
        · exact .inl small
        · obtain ⟨fvarId, read, le⟩ := EvalArgs.exists_read argumentsEvaluation meets pair member
          rw [heap_eq] at read
          exact .inr ⟨fvarId, read, Nat.le_trans below le⟩
      have zero : floor declaration.fvarId - signature.releases = 0 := by omega
      exact
        nextDrop ((above.call reads calleeDrop le).write_of_eq_zero zero) (calleeFits.write _ _)
          ((drop.call reads calleeDrop le witness).write_of_eq_zero zero) next
  | unbox _ _ boxing valueShape _ unclaimed _ nextDrop =>
      intro joins state value final above fits drop execution
      obtain ⟨evaluated, result, evaluation, next⟩ := (Exec.let_iff _ _ _ _ _ _).1 execution
      rw [valueShape] at evaluation
      obtain ⟨input, -, unbox⟩ := (EvalLet.unbox_iff _ _ _ _ _ _).1 evaluation
      cases (boxing.unbox _ _ _ _ _ unbox).preservesState
      exact
        nextDrop (above.write_of_eq_zero unclaimed) (fits.write _ _)
          (drop.write_of_eq_zero unclaimed) next

/--
**The count drop of a closed call of a counted callee.**

For the counted callees `callees` of the module `P` (`CountedCallees`), a closed call of `P` over
`primitives.call` of a name that `callees` maps to `counted`, on arguments that meet the floor of
`counted` in the caller's heap (`meets`), from a caller heap whose objects have room for
`headroom + counted.cost` more references (`room`), keeps the caller's reads, lowers every
single-threaded count of the caller's heap at an address `a` by less than
`CountsDropWithin.entryBound counted.floor … a` and ends with room for `headroom`: the body keeps
`CountsDropWithin` from its entry (`CountsDropWithin.bindParams_enter`,
`CountedCallRunReady.countsDropWithin`). `CountsDropWithin` excludes stuck objects; without `room`
an increment of the body can make a count stuck and the statement is false.
-/
theorem CountedCallees.countsDropWithin_of_closedCall
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {P : List (Decl .impure)}
    {callees : Name → Option (CountedCallee certified program runtime projectionIds primitives)}
    (module : CountedCallees P callees)
    {name : Name} {counted : CountedCallee certified program runtime projectionIds primitives}
    (counted_eq : callees name = some counted)
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name arguments state finalState result)
    (meets :
      ParametersAtLeast counted.floor state.heap counted.callee.declaration.params.toList
        arguments)
    {headroom : Nat} (room : CountsFit (headroom + counted.cost) state) :
    (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
      CountsDropWithin
          (CountsDropWithin.entryBound counted.floor counted.callee.declaration.params.toList
            arguments)
          (fun _ => 0) state.heap finalState ∧
        CountsFit headroom finalState := by
  rcases Source.closedCall_cases call with
    primitive | ⟨d, member, name_eq, body, value, entryState, bodyState, binding, execution, rfl⟩
  · rw [module.primitive _ _ _ _ _ primitive] at counted_eq
    cases counted_eq
  · obtain rfl := module.declaration_eq name counted counted_eq d member name_eq
    have code_eq : DeclValue.code body = .code counted.callee.code :=
      value.symm.trans counted.callee.value
    injection code_eq with body_eq
    subst body_eq
    have entryDrop :
        CountsDropWithin
          (CountsDropWithin.entryBound counted.floor counted.callee.declaration.params.toList
            arguments)
          counted.floor state.heap entryState :=
      CountsDropWithin.bindParams_enter
        (fun address => CountsDropWithin.one_le_entryBound counted.floor _ arguments address)
        (fun _ member => CountsDropWithin.le_entryBound counted.floor member) binding
    obtain ⟨finalDrop, finalFits⟩ :=
      (CountedCallRunReady.ofCountedRunReady (caller := counted.callee.lowered.function)
          (signatures := fun _ => none) (counted.ready headroom)).countsDropWithin
        (by intro _ _ _ _ _ _ signature_eq; cases signature_eq)
        (CountsAtLeast.bindParams_enter meets binding)
        (room.of_heap_eq (LeanCodegen.Runtime.State.heap_next_of_bindParams binding).1)
        entryDrop ((counted.ready headroom).countErasable.of_withCall execution)
    refine ⟨fun _ => rfl, fun address object references lookup single => ?_, finalFits⟩
    obtain ⟨found, laterReferences, foundLookup, foundSingle, lt, -⟩ :=
      finalDrop address object references lookup single
    exact ⟨found, laterReferences, foundLookup, foundSingle, lt,
      fun _ positive => absurd positive (Nat.lt_irrefl 0)⟩

/--
**The counts after a closed call of a counted callee.**

For the counted callees `callees` of the module `P` (`CountedCallees`), a closed call of `P` over
`primitives.call` of a name that `callees` maps to `counted`, from a caller state `state` with
`CountsAtLeast floor`, on arguments that meet the floor of `counted` in the caller's heap
(`meets`), from a caller heap whose objects have room for `headroom + counted.cost` more
references (`room`), ends in a caller state with `CountsAtLeast (fun y => floor y - bound)` when
every parameter floor of `counted` is at most `bound + 1` (`le`):
`CountedCallees.countsDropWithin_of_closedCall` at `CountsDropWithin.entryBound_le`, by
`CountsAtLeast.call`. `CountsAtLeast` excludes stuck objects at a positive floor.
-/
theorem CountedCallees.countsAtLeast_of_closedCall
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {P : List (Decl .impure)}
    {callees : Name → Option (CountedCallee certified program runtime projectionIds primitives)}
    (module : CountedCallees P callees)
    {name : Name} {counted : CountedCallee certified program runtime projectionIds primitives}
    (counted_eq : callees name = some counted)
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name arguments state finalState result)
    {floor : FVarId → Nat} {bound : Nat}
    (le :
      ∀ parameter ∈ counted.callee.declaration.params.toList,
        counted.floor parameter.fvarId ≤ bound + 1)
    (atLeast : CountsAtLeast floor state)
    (meets :
      ParametersAtLeast counted.floor state.heap counted.callee.declaration.params.toList
        arguments)
    {headroom : Nat} (room : CountsFit (headroom + counted.cost) state) :
    CountsAtLeast (fun fvarId => floor fvarId - bound) finalState := by
  obtain ⟨reads, drop, -⟩ := module.countsDropWithin_of_closedCall counted_eq call meets room
  exact atLeast.call reads drop (CountsDropWithin.entryBound_le le)

/--
**The counts after a counted call `let`.** In the closed-call semantics of the module `P`, the
`CallLet` `call` of a name that the counted callees `callees` map to `counted`, on locals whose
floors meet the floors of the callee's parameters (`meets`), with `floor y = 0` on its own local
(`unclaimed`), goes from `CountsAtLeast floor` to `CountsAtLeast (fun y => floor y - bound)` after
writing the result, from a state whose objects have room for `headroom + counted.cost` more
references (`room`), when every parameter floor of `counted` is at most `bound + 1` (`le`).
-/
theorem CountedCallees.countsAtLeast_after_callLet
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {P : List (Decl .impure)}
    {callees : Name → Option (CountedCallee certified program runtime projectionIds primitives)}
    (module : CountedCallees P callees)
    {directContext : Direct.Context} {caller : Clight.Function}
    {functions : Name → Option Clight.Function} {declaration : LetDecl .impure}
    (call : CallLet program directContext caller functions declaration)
    {counted : CountedCallee certified program runtime projectionIds primitives}
    (counted_eq : callees call.name = some counted)
    {floor : FVarId → Nat} {bound : Nat}
    (meets :
      ∀ pair ∈ call.arguments.toList.zip counted.callee.declaration.params.toList,
        ∃ fvarId, pair.1 = .fvar fvarId ∧ counted.floor pair.2.fvarId ≤ floor fvarId)
    (le :
      ∀ parameter ∈ counted.callee.declaration.params.toList,
        counted.floor parameter.fvarId ≤ bound + 1)
    (unclaimed : floor declaration.fvarId = 0)
    {sourceState evaluatedState : Runtime.State} {value : Runtime.Value}
    (atLeast : CountsAtLeast floor sourceState)
    {headroom : Nat} (room : CountsFit (headroom + counted.cost) sourceState)
    (evaluation :
      EvalLet
        (Runtime.model
          { primitives with
            call :=
              Source.closedCall (rt := Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave })
        sourceState declaration.type declaration.value evaluatedState value) :
    CountsAtLeast (fun fvarId => floor fvarId - bound)
      (evaluatedState.write declaration.fvarId value) := by
  rw [call.value_eq] at evaluation
  obtain ⟨values, argumentsEvaluation, closed⟩ := Source.evalLet_fap_inv evaluation
  have after :=
    module.countsAtLeast_of_closedCall counted_eq closed le atLeast
      (ParametersAtLeast.of_evalArgs atLeast argumentsEvaluation meets) room
  exact after.write_of_eq_zero (show floor declaration.fvarId - bound = 0 by omega)

namespace LocatedEntryRelation

/--
**The counted call `let` of a counted callee at count floors.**

In the closed-call semantics of the module `P` with counted callees `callees`, the `CallLet`
`call` of a name that `callees` maps to `counted`, whose Clight function is the generated function
of `counted`, on locals whose floors meet the floors of the callee's parameters (`meets`), with
`floor y = 0` on its own local (`unclaimed`), extends a counted simulation of the continuation at
headroom `headroom` and fact `CountsAtLeast (fun y => floor y - bound)` to the `let` at headroom
`headroom + counted.cost` and fact `CountsAtLeast floor`, when every parameter floor of `counted`
is at most `bound + 1` (`le`; `CountedSignature.floor_le_releases` gives it at `releases`), the
`let` is not a self tail call (`notTail`), the arguments have the parameter types (`parameterTypes`)
and a setup (`argumentsSetup`), and every result of the callee's result type is a value of the
`let`'s type (`resultTyped`). The premises are static: `meets` and `transport` of
`countedCalleeLetRecursive` come from `ParametersAtLeast.of_evalArgs` and
`CountedCallees.countsAtLeast_after_callLet`.
-/
theorem countedCalleeLetRecursive_countsAtLeast
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {callees : Name → Option (CountedCallee certified program runtime projectionIds primitives)}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult :
      ExecResult
        (Runtime.model
          { primitives with
            call :=
              Source.closedCall (rt := Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave })}
    {resultRelation :
      ExecResult
          (Runtime.model
            { primitives with
              call :=
                Source.closedCall (rt := Runtime.model primitives) P primitives.call
                  Source.Model.enter Source.Model.leave }) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {functions : Name → Option Clight.Function}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {headroom : Nat}
    {floor : FVarId → Nat}
    {bound : Nat}
    (module : CountedCallees P callees)
    (call : CallLet program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    {counted : CountedCallee certified program runtime projectionIds primitives}
    (counted_eq : callees call.name = some counted)
    (function_eq : call.function = counted.callee.lowered.function)
    (parameterTypes :
      CallParameterTypes directContext call.arguments.toList
        counted.callee.declaration.params.toList)
    (argumentsSetup :
      CallArgumentsSetups
        { primitives with
          call :=
            Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave }
        program runtime projectionIds directContext targetLocals call.arguments.toList
        (call.function.parameters.map Prod.snd))
    (resultTyped :
      ∀ result, GeneratedValueType result counted.callee.declaration.type →
        GeneratedValueType result declaration.type)
    (meets :
      ∀ pair ∈ call.arguments.toList.zip counted.callee.declaration.params.toList,
        ∃ fvarId, pair.1 = .fvar fvarId ∧ counted.floor pair.2.fvarId ≤ floor fvarId)
    (le :
      ∀ parameter ∈ counted.callee.declaration.params.toList,
        counted.floor parameter.fvarId ≤ bound + 1)
    (unclaimed : floor declaration.fvarId = 0)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime
        { primitives with
          call :=
            Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave }
        projectionIds directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
        headroom (CountsAtLeast fun fvarId => floor fvarId - bound) next) :
    CountedLocatedRecursiveWith program runtime
      { primitives with
        call :=
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave }
      projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
      (headroom + counted.cost) (CountsAtLeast floor) (.let declaration next) :=
  countedCalleeLetRecursive module call notTail counted_eq function_eq parameterTypes
    argumentsSetup
    resultTyped (fun atLeast evaluation => ParametersAtLeast.of_evalArgs atLeast evaluation meets)
    (fun atLeast room evaluation =>
      module.countsAtLeast_after_callLet call counted_eq meets le unclaimed atLeast room
        evaluation)
    nextRecursive

end LocatedEntryRelation

end LeanCodegen.CompCert.V318.Concrete.Runtime
