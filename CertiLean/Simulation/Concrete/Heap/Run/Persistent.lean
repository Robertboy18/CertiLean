/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.RefCount.RunKeeps
public import CertiLean.Simulation.Concrete.Heap.Counted.Cascade

import all Lean.Compiler.LCNF.Basic

/-!
# Persistent values stay persistent along a run

`LocalsRunReady.persistentWith`: every source execution of a body with `LocalsRunReady` at a table
of statics and a table of once cells whose reads leave the state unchanged, from a state whose
heap lies below its next address, keeps every persistent value persistent
(`Runtime.State.Persistent`) when every call of the primitives keeps the heap below its next
address. It holds for every program, function and code: increments, releases and writes keep
every uncounted object uncounted, a constructor is allocated at the next address, a read of a
table only writes a local, and a call keeps persistent values by the `callPersistent` field of
its node. `LocalsRunReady.persistent` is its instance at no tables.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- **Persistent values stay persistent along a run.** Every execution of a body `code` with
`LocalsRunReady certified program runtime projectionIds primitives directContext returnType
finalHeadroom pointers cells strict headroom owned borrowed code`, at every join environment, from
a state whose heap lies below its next address (`below`), to a returned `finalState`, ends with
the heap below the next address and keeps every persistent value of the state persistent, when
every call of `primitives` at a name of the tables leaves the state unchanged (`reads`) and every
call of `primitives` keeps the heap below the next address (`callBelow`). It holds for every
program, function, code and pair of tables. -/
theorem LocalsRunReady.persistentWith
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {returnType : Expr} {finalHeadroom headroom : Nat} {owned borrowed : List FVarId}
    {code : Code .impure} {strict : Bool} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident × Clight.Ident × Clight.Ident)}
    (ready :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict headroom owned borrowed code)
    (reads :
      ∀ name ∈ pointers.map Prod.fst ++ cells.map Prod.fst,
        ∀ {arguments : List CertiLean.Runtime.Value}
          {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          primitives.call name arguments state finalState result → finalState = state)
    (callBelow :
      ∀ {name values state finalState result},
        primitives.call name values state finalState result →
          CertiLean.Runtime.State.HeapBelowNext state →
            CertiLean.Runtime.State.HeapBelowNext finalState)
    {joins : JoinEnv} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} (below : state.HeapBelowNext)
    (execution :
      Exec (CertiLean.Runtime.model primitives) joins state code (.returned result finalState)) :
    finalState.HeapBelowNext ∧ ∀ value, state.Persistent value → finalState.Persistent value := by
  have writeBelow :
      ∀ {state : CertiLean.Runtime.State} {writtenId : FVarId}
        {written : CertiLean.Runtime.Value},
        state.HeapBelowNext → (state.write writtenId written).HeapBelowNext :=
    fun below => below
  have written :
      ∀ {state : CertiLean.Runtime.State} {writtenId : FVarId}
        {written value : CertiLean.Runtime.Value},
        state.Persistent value → (state.write writtenId written).Persistent value :=
    fun persists =>
      persists.of_keeps fun _ object lookup uncounted => ⟨object, lookup, uncounted⟩
  induction ready generalizing state with
  | «return» =>
      obtain ⟨_, _, returned⟩ := (Exec.return_iff _ _ _ _ _).mp execution
      cases returned
      exact ⟨below, fun _ persists => persists⟩
  | projection _ _ _ valueShape _ _ _ _ nextPersistent =>
      obtain ⟨_, _, evaluation, next⟩ := (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [valueShape] at evaluation
      obtain ⟨_, _, projection⟩ := (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp evaluation
      obtain rfl := CertiLean.Runtime.ObjectProjection.preservesState projection
      obtain ⟨finalBelow, kept⟩ := nextPersistent (writeBelow below) next
      exact ⟨finalBelow, fun value persists => kept value (written persists)⟩
  | constructor _ _ _ valueShape reference _ _ _ _ nextPersistent =>
      obtain ⟨_, _, evaluation, next⟩ := (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [valueShape] at evaluation
      obtain ⟨_, _, rfl, rfl⟩ := EvalLet.referenceConstructor_eq reference evaluation
      obtain ⟨finalBelow, kept⟩ :=
        nextPersistent (writeBelow (CertiLean.Runtime.State.allocate_heapBelowNext _ _ below))
          next
      exact ⟨finalBelow, fun value persists => kept value (written (persists.of_keeps
        (CertiLean.Runtime.State.allocateConstructor_keepsUncounted below)))⟩
  | scalarLiteral _ literalRefinement valueShape scalarLiteral _ _ nextPersistent =>
      obtain ⟨evaluatedState, _, evaluation, next⟩ := (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [valueShape] at evaluation
      have concrete := literalRefinement _ _ _ _ (EvalLet.literal_inv evaluation)
      have unchanged : evaluatedState = state := by
        cases scalarLiteral <;> cases concrete <;> rfl
      subst unchanged
      obtain ⟨finalBelow, kept⟩ := nextPersistent (writeBelow below) next
      exact ⟨finalBelow, fun value persists => kept value (written persists)⟩
  | scalarIf _ _ _ _ armsPersistent =>
      obtain ⟨_, _, _, _, _, selected, armExecution⟩ := (Exec.cases_iff _ _ _ _ _).mp execution
      obtain ⟨alternative, member, rfl⟩ := selectAlt?_mem selected
      exact armsPersistent alternative member below armExecution
  | scalarSwitch _ _ _ _ _ armsPersistent =>
      obtain ⟨_, _, _, _, _, selected, armExecution⟩ := (Exec.cases_iff _ _ _ _ _).mp execution
      obtain ⟨alternative, member, rfl⟩ := selectAlt?_mem selected
      exact armsPersistent alternative member below armExecution
  | inc _ _ _ _ _ nextPersistent =>
      obtain ⟨_, later, _, step, next⟩ := (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp execution
      have laterBelow : later.HeapBelowNext := by
        cases step with
        | taggedChecked => exact below
        | heap lookup =>
            exact CertiLean.Runtime.State.replaceObject_heapBelowNext _ _ _ _ below lookup
      obtain ⟨finalBelow, kept⟩ := nextPersistent laterBelow next
      exact ⟨finalBelow, fun value persists => kept value (persists.of_keeps step.keepsUncounted)⟩
  | dec decrementRefinement _ _ _ _ _ nextPersistent =>
      obtain ⟨_, _, _, step, next⟩ := (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp execution
      cases decrementRefinement.decrement step with
      | genericHeap _ release =>
          obtain ⟨finalBelow, kept⟩ := nextPersistent (release.preserves_heapBelowNext below) next
          exact ⟨finalBelow, fun value persists => kept value (persists.release release)⟩
  | decCall decrementRefinement _ _ _ nextPersistent =>
      obtain ⟨_, _, _, step, next⟩ := (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp execution
      cases decrementRefinement.decrement step with
      | taggedChecked => exact nextPersistent below next
      | genericHeap _ release =>
          obtain ⟨finalBelow, kept⟩ := nextPersistent (release.preserves_heapBelowNext below) next
          exact ⟨finalBelow, fun value persists => kept value (persists.release release)⟩
  | persistentInc _ nextPersistent =>
      obtain ⟨_, _, _, step, next⟩ := (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp execution
      cases step
      exact nextPersistent below next
  | persistentDec decrementRefinement _ nextPersistent =>
      obtain ⟨_, _, _, step, next⟩ := (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp execution
      cases decrementRefinement.decrement step
      exact nextPersistent below next
  | perm _ _ nextPersistent => exact nextPersistent below execution
  | boxedScalar _ _ _ valueShape _ _ _ _ nextPersistent =>
      obtain ⟨_, _, evaluation, next⟩ := (Exec.let_iff _ _ _ _ _ _).mp execution
      obtain ⟨rfl, rfl⟩ := valueShape.evalLet_result evaluation
      obtain ⟨finalBelow, kept⟩ := nextPersistent (writeBelow below) next
      exact ⟨finalBelow, fun value persists => kept value (written persists)⟩
  | closedRead member valueShape _ _ _ _ _ _ _ _ _ _ _ nextPersistent =>
      obtain ⟨_, _, evaluation, next⟩ := (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [valueShape] at evaluation
      obtain ⟨_, _, call⟩ := Source.evalLet_fap_inv evaluation
      obtain rfl := reads _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, member, rfl⟩)) call
      obtain ⟨finalBelow, kept⟩ := nextPersistent (writeBelow below) next
      exact ⟨finalBelow, fun value persists => kept value (written persists)⟩
  | onceRead member valueShape _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nextPersistent =>
      obtain ⟨_, _, evaluation, next⟩ := (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [valueShape] at evaluation
      obtain ⟨_, _, call⟩ := Source.evalLet_fap_inv evaluation
      obtain rfl := reads _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, member, rfl⟩)) call
      obtain ⟨finalBelow, kept⟩ := nextPersistent (writeBelow below) next
      exact ⟨finalBelow, fun value persists => kept value (written persists)⟩
  | @call _ _ _ _ _ _ _ argumentIds _ _ _ _ _ _ _ valueShape argumentsShape _ _ _ argumentTypes
      _ _ _ _ _ _ _ _ _ _ parametersNonempty covers _ _ callPersistent _ _ _ _
      nextPersistent =>
      obtain ⟨_, _, evaluation, next⟩ := (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [valueShape] at evaluation
      obtain ⟨values, argumentsEvaluation, call⟩ := Source.evalLet_fap_inv evaluation
      have argumentsNonempty : argumentIds ≠ [] := by
        rintro rfl
        obtain ⟨_, _, parameters_eq⟩ := List.exists_cons_of_ne_nil parametersNonempty
        rw [argumentsShape, parameters_eq] at argumentTypes
        cases argumentTypes
      have covered := (covers call).resolve_left fun empty => argumentsNonempty (by
        have length := argumentsEvaluation.length_eq
        simp only [empty, argumentsShape, List.length_map] at length
        exact List.eq_nil_of_length_eq_zero length.symm)
      obtain ⟨finalBelow, kept⟩ := nextPersistent (writeBelow (callBelow call below)) next
      exact ⟨finalBelow, fun value persists =>
        kept value (written (callPersistent covered below persists))⟩
  | decKnown decrementRefinement _ _ _ _ nextPersistent =>
      obtain ⟨_, _, _, step, next⟩ := (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp execution
      have known := decrementRefinement.decrement step
      obtain ⟨finalBelow, kept⟩ := nextPersistent (known.preserves_heapBelowNext below) next
      exact ⟨finalBelow, fun value persists => kept value (persists.of_keeps known.keepsUncounted)⟩

/-- **Persistent values stay persistent along a run with no table of statics.**
`LocalsRunReady.persistentWith` at no tables, where no call is a read. It holds for every program,
function and code. -/
theorem LocalsRunReady.persistent
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {returnType : Expr} {finalHeadroom headroom : Nat} {owned borrowed : List FVarId}
    {code : Code .impure}
    {strict : Bool}
    (ready :
      LocalsRunReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom [] [] strict headroom owned borrowed code)
    (callBelow :
      ∀ {name values state finalState result},
        primitives.call name values state finalState result →
          CertiLean.Runtime.State.HeapBelowNext state →
            CertiLean.Runtime.State.HeapBelowNext finalState)
    {joins : JoinEnv} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} (below : state.HeapBelowNext)
    (execution :
      Exec (CertiLean.Runtime.model primitives) joins state code (.returned result finalState)) :
    finalState.HeapBelowNext ∧ ∀ value, state.Persistent value → finalState.Persistent value :=
  ready.persistentWith (fun _ member => by simp at member) callBelow below execution

end CertiLean.CompCert.V318.Concrete.Runtime
