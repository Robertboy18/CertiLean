/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.IntArithBig
import LeanCodegen.Tactic.Header.NatArithRun

/-!
# The call runs of the `Int` arithmetic of `lean.h` for the source steps, under the contracts

`IntArithBig.intBinary_callReturn` runs the Clight1 `lean_int_add`, `lean_int_sub` and
`lean_int_mul` on every pair of `Int`s that a ghost reads (`IntArithBig.CallReturnsInt`). This
module relates such a run of an operation of the fast path (`IntArithClight.Operation`) with a
source step of its extern (`Source.Model.Prim.intArith`) to that source step, for every Clight
function with such a run:

* `mpzOf_of_intOf`: a pointer that a ghost reads as an `Int` points to a block whose MPZ object
  it reads as that `Int`, which is not small.
* `intObject_valid`: the MPZ object of a non-small result (`Source.Model.intObject`) is valid.
* `clightCallRunAt`: under every invariant `good` at which the ghost admits the contracts and ties
  the source heap in every later memory (`reads`), which the call keeps (`keeps`) and which grows
  with a fresh MPZ object that the ghost reads (`grows`), a source step of the operation has a
  `ClightCallRunAt good` of every function that returns the `Int` of the operation (`returns`).
  A small result is the tagged word; a larger one is the fresh block of the contract call, which
  the final world maps the fresh source address to (`AllocationStateRelation.allocateFresh`).
  None of the three operations returns an argument itself (`Source.Model.IntOp.retained?`).
* `clightCallRunAt_mpzTied`: the instance at the memory-reading invariant
  `MpzTied (MpzGhost.withWord entry entryHeap) entry` of the route, where the three premises hold.

`IntArithBig.intBinary_callReturn` gives `returns`.
-/

namespace LeanCodegen.Tactic.Header.IntArithRun

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.EmitC.IntArithClight (Operation)
open LeanCodegen.Source.Model (IntSmall intPayload intObject)
open LeanCodegen.Tactic.Header.IntArithBig

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- A pointer that the ghost reads as `i` points to a block whose MPZ object the ghost reads as
`i`, and `i` is not small. -/
theorem mpzOf_of_intOf {ghost : MpzGhost} {memory : Memory.State} {block : Block} {i : Int}
    (read : ghost.intOf memory (.pointer block Offset.zero) = some i) :
    ¬ IntSmall i ∧ ghost.mpzOf memory block = some i := by
  simp only [MpzGhost.intOf, ite_true] at read
  split at read
  · next j found =>
      split at read
      · cases read
      · next large =>
          cases read
          exact ⟨large, found⟩
  · cases read

/-- The MPZ object of an `Int` is valid. -/
theorem intObject_valid (i : Int) : (intObject i).Valid RuntimeLimits.lean64 := by
  simp [LeanCodegen.Runtime.HeapObject.Valid, intObject, LeanCodegen.Runtime.HeapObject.initialMPZ,
    LeanCodegen.Runtime.RefCount.Live]

/-- The premise `returns` of `clightCallRunAt`: the call of `function` on every `x` and `y` that
the ghost reads as `a` and `b` in every memory that preserves the blocks of `memory`, where the
ghost also admits the contracts of the family, returns `operation.apply a b`
(`CallReturnsInt`). -/
def ReturnsApply (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ghost : MpzGhost) (operation : Operation) (function : Clight.Function) : Prop :=
  ∀ ⦃x y : Value⦄ ⦃a b : Int⦄ (memory : Memory.State),
    (∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.IntArith.family.Admits ghost later ∧ ghost.intOf later x = some a ∧
        ghost.intOf later y = some b) →
      CallReturnsInt program runtime ghost function [x, y] memory (operation.apply a b)

/-- A source step of the extern of an operation of the fast path on two arguments that
represent `a` and `b` builds the result `operation.apply a b` (`Source.Model.IntResult`): none
of the three operations returns an argument itself. -/
theorem prim_inv (operation : Operation) {va vb result : LeanCodegen.Runtime.Value}
    {state finalState : LeanCodegen.Runtime.State}
    (step : Source.Model.Prim (contractOp operation).source [va, vb] state finalState result) :
    ∃ a b, Source.Model.IntRep state a va ∧ Source.Model.IntRep state b vb ∧
      Source.Model.IntResult state (operation.apply a b) finalState result := by
  rw [← (Contract.IntArith.intOp_agrees (contractOp operation) 0 0).1] at step
  obtain ⟨_, i, reps, evaluation, built⟩ := Source.Model.Prim.intArith_inv step
  cases reps with
  | cons repA rest =>
      cases rest with
      | cons repB rest =>
          cases rest
          rename_i a b
          rw [(Contract.IntArith.intOp_agrees (contractOp operation) a b).2,
            contractOp_apply] at evaluation
          cases evaluation
          refine ⟨a, b, repA, repB, ?_⟩
          have kept : (contractOp operation).intOp.retained? [va, vb] = none := by
            cases operation <;> rfl
          simpa only [Source.Model.IntOp.Result, kept] using built

/--
**A Clight function of an operation of the fast path refines the source step of its extern
under every invariant that the call keeps.** Let the call of `function` return
`operation.apply a b` on every pair of `Int`s that the ghost reads (`returns`). Then a source
step of the extern of `operation` from `state` to `finalState` with the result `result` has a
`ClightCallRunAt good` of `function`, for every invariant `good` of the world, the source state
and the memory such that:
* `reads`: at a world that `AllocationStateRelation` relates to a memory where `good` holds, the
  ghost admits the contracts of the family and ties the source heap in every memory that
  preserves the blocks of that memory;
* `keeps`: `good` at such a world gives `good` at every world that extends it, at every memory
  that preserves the blocks of that memory, with the same source state;
* `grows`: when the step allocates the MPZ object of a result `i` that is not small, `good`
  holds at the final state at every world that extends the world by one source address mapped to
  a block that the ghost reads as `i`, in every memory that preserves the blocks.
`clightCallRunAt_mpzTied` is the instance at the memory-reading invariant `MpzTied`.
-/
theorem clightCallRunAt
    {good : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop}
    {operation : Operation} {function : Clight.Function}
    {ghost : MpzGhost} (returns : ReturnsApply program runtime ghost operation function)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : LeanCodegen.Runtime.Value → Prop} {va vb result : LeanCodegen.Runtime.Value}
    {state finalState : LeanCodegen.Runtime.State}
    (reads : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → memory.PreservesExistingBlocks laterMemory →
          Contract.IntArith.family.Admits ghost laterMemory ∧
            ghost.Ties allocation state.heap laterMemory)
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory)
    (grows : ∀ ⦃i : Int⦄, ¬ IntSmall i →
      finalState = (state.allocate (intObject i)).1 →
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
          good allocation state memory → allocation.Extends laterAllocation →
            laterAllocation.sourceNext = allocation.sourceNext + 1 →
              memory.PreservesExistingBlocks laterMemory →
                ghost.mpzOf laterMemory (laterAllocation.embedding allocation.sourceNext) =
                  some i →
                  good laterAllocation finalState laterMemory)
    (step : Source.Model.Prim (contractOp operation).source [va, vb] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt good program runtime projectionIds function resultTyped [va, vb] state
      finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds valid relatedArguments _
  obtain ⟨a, b, ha, hb, built⟩ := prim_inv operation step
  obtain ⟨x, y, rfl, relatedX, relatedY⟩ : ∃ x y, argumentValues = [x, y] ∧
      allocation.ValueRelation va x ∧ allocation.ValueRelation vb y := by
    cases relatedArguments with
    | cons relatedX rest =>
        cases rest with
        | cons relatedY rest =>
            cases rest
            exact ⟨_, _, rfl, relatedX, relatedY⟩
  obtain ⟨resultValue, finalMemory, preservation, reading, fresh, run⟩ :=
    returns memory fun _ preserved => by
      obtain ⟨admits, ties⟩ := reads relation holds preserved
      exact ⟨admits, MpzGhost.intOf_of_intRep ties ha relatedX,
        MpzGhost.intOf_of_intRep ties hb relatedY⟩
  obtain ⟨traces, steps⟩ := run caller temporary callerLocals callerTemps continuation
  rcases built with ⟨small, rfl, rfl⟩ | ⟨large, rfl, rfl⟩
  · rcases Contract.NatComparison.read_shape (c := .intEq) reading with ⟨w, rfl, odd⟩ |
      ⟨block, rfl⟩
    · obtain ⟨-, rfl⟩ := Contract.IntArith.tagged_of_intOf odd reading
      obtain ⟨laterAllocation, extension, -, laterRelation⟩ :=
        relation.preserveTarget preservation
      have fits : intPayload (operation.apply a b) <
          LeanCodegen.Runtime.smallNatBound RuntimeLimits.lean64 := by
        have := Source.Model.intPayload_lt (operation.apply a b)
        rw [LeanCodegen.Runtime.smallNatBound_lean64]
        omega
      exact ⟨_, finalMemory, laterAllocation, traces, steps, extension,
        preservation.preservesReservedBlocks valid, laterRelation,
        keeps relation holds extension preservation, ⟨.tagged _ fits, trivial⟩, typed⟩
    · exact absurd small (mpzOf_of_intOf reading).1
  · obtain ⟨block, rfl, above, below⟩ := fresh large
    obtain ⟨-, mpz⟩ := mpzOf_of_intOf reading
    have notReserved : ¬ reserved block := fun reservedBlock => by
      have stale := valid block reservedBlock
      unfold Memory.State.validBlock at stale
      omega
    obtain ⟨laterAllocation, extension, laterNext, mapped, laterRelation, allocated⟩ :=
      relation.allocateFresh preservation above below notReserved
        (intObject (operation.apply a b)) (intObject_valid _)
        (fun _ _ _ => by simp [intObject])
    exact ⟨_, finalMemory, laterAllocation, traces, steps, extension,
      preservation.preservesReservedBlocks valid, laterRelation,
      grows large rfl relation holds extension laterNext preservation
        (by rw [mapped]; exact mpz),
      allocated, typed⟩

/--
**The non-vacuity of `clightCallRunAt`: its premises hold at the ghost of the route.** At the
memory-reading invariant `MpzTied (MpzGhost.withWord entry entryHeap) entry` and the ghost
`MpzGhost.withWord entry entryHeap`, every source step of the extern of the operation has a
`ClightCallRunAt` of the function: `NatArithRun.mpzTied_reads` at `Contract.IntArith.family` gives
`reads`, `MpzTied.of_preservesExistingBlocks` gives `keeps` and `NatArithRun.mpzTied_grows` at the
MPZ object of the result (`Source.Model.intObject`) gives `grows`.
-/
theorem clightCallRunAt_mpzTied {operation : Operation}
    {function : Clight.Function} {entry : BlockAllocation} {entryHeap : LeanCodegen.Runtime.Heap}
    (returns : ReturnsApply program runtime (MpzGhost.withWord entry entryHeap) operation
      function)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : LeanCodegen.Runtime.Value → Prop} {va vb result : LeanCodegen.Runtime.Value}
    {state finalState : LeanCodegen.Runtime.State}
    (step : Source.Model.Prim (contractOp operation).source [va, vb] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program runtime
      projectionIds function resultTyped [va, vb] state finalState result :=
  clightCallRunAt returns
    (fun _ _ _ _ relation tied preserved =>
      NatArithRun.mpzTied_reads Contract.IntArith.family relation tied preserved)
    (MpzTied.of_preservesExistingBlocks (MpzGhost.withWord_framed entry entryHeap))
    (fun _ _ allocates _ _ _ _ _ relation tied extension laterNext preserved reading => by
      subst allocates
      exact NatArithRun.mpzTied_grows rfl relation tied extension laterNext preserved reading)
    step typed

/-- A source step of the extern of an operation of the fast path has two arguments. -/
theorem arguments_of_prim (operation : Operation) {arguments : List LeanCodegen.Runtime.Value}
    {state finalState : LeanCodegen.Runtime.State} {result : LeanCodegen.Runtime.Value}
    (step : Source.Model.Prim (contractOp operation).source arguments state finalState result) :
    ∃ va vb, arguments = [va, vb] := by
  rw [← (Contract.IntArith.intOp_agrees (contractOp operation) 0 0).1] at step
  obtain ⟨_, _, reps, evaluation, -⟩ := Source.Model.Prim.intArith_inv step
  rcases reps with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;>
    first
      | exact ⟨_, _, rfl⟩
      | (cases operation <;>
          simp [contractOp, Contract.IntArith.intOp, Source.Model.IntOp.eval] at evaluation)

/-- The Clight function `function` of an operation of the fast path: every name whose canonical
name (`Source.canonical`) is the source name of its extern maps to `function`, and no other name
maps to a function. -/
def functions (operation : Operation) (function : Clight.Function) :
    Lean.Name → Option Clight.Function :=
  fun name => if Source.canonical name = (contractOp operation).source then some function else none

/--
**An operation of the fast path refines on the call route under the memory-reading invariant.**
Under the premises of `clightCallRunAt_mpzTied`, for every module `P` that declares no name whose
canonical name is the source name of the extern of `operation` (`undeclared`), the typed calls of
the modeled externs (`Source.Model.prim`) refine over `functions operation function` under
`MpzTied (MpzGhost.withWord entry entryHeap) entry` (`CallsRefineAt`): a call of the source name,
or of another constant with its C function (`Source.Model.Prim.toCanonical`), keeps the locals of
the caller, and `clightCallRunAt_mpzTied` runs it on Clight, including the call that allocates an
MPZ object.
-/
theorem callsRefineAt_prim {operation : Operation}
    {function : Clight.Function} {entry : BlockAllocation} {entryHeap : LeanCodegen.Runtime.Heap}
    (returns : ReturnsApply program runtime (MpzGhost.withWord entry entryHeap) operation
      function)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, Source.canonical d.name ≠ (contractOp operation).source) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program runtime
      projectionIds P (functions operation function) Source.Model.prim := by
  intro name arguments state finalState result ⟨_, call⟩ function mapped
  unfold functions at mapped
  split at mapped
  case isFalse => cases mapped
  case isTrue named =>
    cases mapped
    have step : Source.Model.Prim (contractOp operation).source arguments state finalState
        result := by
      rw [← named]
      exact Source.Model.Prim.toCanonical call
    obtain ⟨va, vb, rfl⟩ := arguments_of_prim operation step
    obtain ⟨_, _, -, -, built⟩ := prim_inv operation step
    refine ⟨?_, clightCallRunAt_mpzTied returns step ?_⟩
    · rcases built with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> exact fun _ => rfl
    · rintro ⟨d, member, declared⟩
      exact (undeclared d member (by rw [declared]; exact named)).elim

end LeanCodegen.Tactic.Header.IntArithRun
