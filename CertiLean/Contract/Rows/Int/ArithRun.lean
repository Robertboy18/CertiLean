/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Int.DivisionBig
public import CertiLean.Contract.Rows.Nat.ArithRun

/-!
# The call runs of the `Int` arithmetic of `lean.h` for the source steps, under the contracts

`IntArithBig.intNeg_callReturn`, `IntArithBig.intBinary_callReturn` and
`IntArithBig.DivisionTargets.callReturn` run the Clight1 `lean_int_neg`, `lean_int_add`,
`lean_int_sub`, `lean_int_mul` and the division functions on every `Int` or pair of `Int`s that a
ghost reads (`IntArithBig.CallReturnsInt`), where the slow path builds its result. This module
relates such a run of an operation of the source table (`Source.Model.IntOp`) whose steps build
their result (`retained?` is `none`) with a source step of its extern
(`Source.Model.Prim.intArith`) to that source step, for every Clight function with such a run and
every number of arguments:

* `intOp`, `slow` and `retained?_intOp`: the source operation and the runtime function of
  `Contract.IntArith.family` of each kind of the fast path (`IntArithClight.Kind`); the steps of a
  kind that builds its result (`Kind.builds`: all but the remainders) build their result.
* `mpzOf_of_intOf`: a pointer that a ghost reads as an `Int` points to a block whose MPZ object
  it reads as that `Int`, which is not small.
* `intObject_valid`: the MPZ object of a non-small result (`Source.Model.intObject`) is valid.
* `returnsEval_of`: `ReturnsEval` of a kind from the call returns of its function on one or two
  arguments (the negation, the binary kinds and the divisions).
* `intOf_of_intReps`: the ghost reads the target values of source values that represent a list
  of `Int`s as those `Int`s.
* `clightCallRunAt_ofResult`: a built result (`Source.Model.IntResult`) has a `ClightCallRunAt` of
  every function that returns its `Int` on the related arguments, under the premises `keeps` and
  `grows` below; it also serves the operations whose other steps retain an argument.
* `clightCallRunAt`: under every invariant `good` at which the ghost admits the contracts and ties
  the source heap in every later memory (`reads`), which the call keeps (`keeps`) and which grows
  with a fresh MPZ object that the ghost reads and whose count is 1 (`grows`), a source step of the operation has a
  `ClightCallRunAt good` of every function that returns the `Int` of the operation (`returns`,
  `ReturnsEval`). A small result is the tagged word; a larger one is the fresh block of the
  contract call, which the final world maps the fresh source address to
  (`AllocationStateRelation.allocateFresh`).
* `clightCallRunAt_mpzTied`: the instance at the memory-reading invariant
  `MpzTied (MpzGhost.withWord entry entryHeap) entry` of the route, where the three premises hold.
* `result_read` and `callsRefineAt_prim_of`: a source step keeps the locals, so under every
  invariant at which the steps of an operation run, the typed calls of the modeled externs refine
  over the function of the operation (`functions`).
* `callsRefineAt_prim`: its instance at `clightCallRunAt_mpzTied`.

`IntArithBig.intNeg_callReturn`, `IntArithBig.intBinary_callReturn` and
`IntArithBig.DivisionTargets.callReturn` give `returns` (`IntArithRun.Slice.returnsEval`).
-/

@[expose] public section

namespace CertiLean.Tactic.Header.IntArithRun

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.IntArithClight (Kind Division)
open CertiLean.Source.Model (IntSmall intPayload intObject)
open CertiLean.Tactic.Header.IntArithBig

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- The operation of the source table of a kind of the fast path: `neg` for `lean_int_neg`, the
source operation of `contractOp operation` for a binary kind and of `op.contract` for a division
`op`. -/
def intOp : Kind → Source.Model.IntOp
  | .neg => .neg
  | .binary operation => (contractOp operation).intOp
  | .division op => op.contract.intOp

/-- The runtime function of `Contract.IntArith.family` that the Clight1 body of a kind calls on a
heap argument: `lean_int_big_neg` (`neg`) or the slow path of the operation. -/
def slow : Kind → Contract.IntArith.Slow
  | .neg => .neg
  | .binary operation => .big (contractOp operation)
  | .division op => .big op.contract

/-- No source step of the extern of a kind that builds its result (`Kind.builds`: every kind but
the remainders `Int.tmod` and `Int.emod`) returns an argument itself. -/
theorem retained?_intOp (kind : Kind) (builds : kind.builds = true)
    (vs : List CertiLean.Runtime.Value) : (intOp kind).retained? vs = none := by
  rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;>
    first | rfl | exact absurd builds (by decide)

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
  simp [CertiLean.Runtime.HeapObject.Valid, intObject, CertiLean.Runtime.HeapObject.initialMPZ,
    CertiLean.Runtime.RefCount.Live]

/-- The premise `returns` of `clightCallRunAt`: the call of `function` on every list `xs` of values
that the ghost reads as the `Int`s `is` in every memory that preserves the blocks of `memory`,
where the ghost also admits the contracts of the family, returns the value `i` of `op` on `is`
(`Source.Model.IntOp.eval`, `CallReturnsInt`). -/
def ReturnsEval (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ghost : MpzGhost) (op : Source.Model.IntOp) (function : Clight.Function) : Prop :=
  ∀ ⦃xs : List Value⦄ ⦃is : List Int⦄ ⦃i : Int⦄ (memory : Memory.State), op.eval is = some i →
    (∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.IntArith.family.Admits ghost later ∧ xs.map (ghost.intOf later) = is.map some) →
      CallReturnsInt program runtime ghost function xs memory i

/-- **`ReturnsEval` of a kind from the call returns of its function.** If `function` returns `-a`
on every value that the ghost reads as `a` (`unary`, at `neg`) and `operation.apply a b` on every
pair of values that it reads as `a` and `b` (`binary`, at `binary operation`) and
`op.contract.apply a b` on every such pair (`division`, at `division op`), from every memory where
the ghost admits the contracts and reads the arguments in every memory that preserves its blocks,
then it returns the value of `intOp kind` on every list of values that the ghost reads as the
arguments of that value (`ReturnsEval`). -/
theorem returnsEval_of {ghost : MpzGhost} {kind : Kind} {function : Clight.Function}
    (unary : kind = .neg → ∀ ⦃x : Value⦄ ⦃a : Int⦄ (memory : Memory.State),
      (∀ later : Memory.State, memory.PreservesExistingBlocks later →
        Contract.IntArith.family.Admits ghost later ∧ ghost.intOf later x = some a) →
      CallReturnsInt program runtime ghost function [x] memory (-a))
    (binary : ∀ ⦃operation : IntArithClight.Operation⦄, kind = .binary operation →
      ∀ ⦃x y : Value⦄ ⦃a b : Int⦄ (memory : Memory.State),
      (∀ later : Memory.State, memory.PreservesExistingBlocks later →
        Contract.IntArith.family.Admits ghost later ∧ ghost.intOf later x = some a ∧
          ghost.intOf later y = some b) →
      CallReturnsInt program runtime ghost function [x, y] memory (operation.apply a b))
    (division : ∀ ⦃op : Division⦄, kind = .division op →
      ∀ ⦃x y : Value⦄ ⦃a b : Int⦄ (memory : Memory.State),
      (∀ later : Memory.State, memory.PreservesExistingBlocks later →
        Contract.IntArith.family.Admits ghost later ∧ ghost.intOf later x = some a ∧
          ghost.intOf later y = some b) →
      CallReturnsInt program runtime ghost function [x, y] memory (op.contract.apply a b)) :
    ReturnsEval program runtime ghost (intOp kind) function := by
  intro xs is i memory evaluation reads
  have shape := (reads memory (Memory.State.PreservesExistingBlocks.refl memory)).2
  rcases kind with _ | operation | op
  · rcases is with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp only [intOp, Source.Model.IntOp.eval,
      reduceCtorEq, Option.some.injEq] at evaluation
    subst evaluation
    rcases xs with _ | ⟨x, _ | ⟨_, _⟩⟩ <;> simp at shape
    exact unary rfl memory fun later preserved => by
      obtain ⟨admits, read⟩ := reads later preserved
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at read
      exact ⟨admits, read⟩
  · obtain ⟨a, b, rfl, rfl⟩ : ∃ a b, is = [a, b] ∧ i = operation.apply a b := by
      cases operation <;> rcases is with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;>
        simp only [intOp, contractOp, Contract.IntArith.intOp,
          Source.Model.IntOp.eval, reduceCtorEq, Option.some.injEq] at evaluation <;>
        exact ⟨a, b, rfl, evaluation.symm⟩
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩ <;> simp at shape
    exact binary rfl memory fun later preserved => by
      obtain ⟨admits, read⟩ := reads later preserved
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at read
      exact ⟨admits, read⟩
  · obtain ⟨a, b, rfl, rfl⟩ : ∃ a b, is = [a, b] ∧ i = op.contract.apply a b := by
      cases op <;> rcases is with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;>
        simp only [intOp, Division.contract, Contract.IntArith.intOp,
          Source.Model.IntOp.eval, reduceCtorEq, Option.some.injEq] at evaluation <;>
        exact ⟨a, b, rfl, evaluation.symm⟩
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩ <;> simp at shape
    exact division rfl memory fun later preserved => by
      obtain ⟨admits, read⟩ := reads later preserved
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at read
      exact ⟨admits, read⟩

/-- A ghost that ties the source heap reads the target values of source values that represent the
`Int`s `is` as those `Int`s. -/
theorem intOf_of_intReps {ghost : MpzGhost} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory : Memory.State} {is : List Int}
    {vs : List CertiLean.Runtime.Value} {xs : List Value}
    (ties : ghost.Ties allocation state.heap memory) (reps : Source.Model.IntReps state is vs)
    (related : allocation.ArgumentsRelation vs xs) :
    xs.map (ghost.intOf memory) = is.map some := by
  induction reps generalizing xs with
  | nil => cases related; rfl
  | cons head _ tail =>
      cases related with
      | cons relatedHead relatedTail =>
          simp only [List.map_cons, MpzGhost.intOf_of_intRep ties head relatedHead,
            tail relatedTail]

/-- A signed result preserves the caller's reserved blocks and extends the value
relation. A small integer is immediate. A large integer adds the fresh, writable
MPZ block returned by the runtime. The memory `dropped` may already account for
a released argument. -/
theorem intReturn
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {ghost : MpzGhost} {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {result : CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State} {i : Int}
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
                DecRef.CountAt laterMemory (laterAllocation.embedding allocation.sourceNext)
                  Offset.zero 1 →
                laterMemory.validAccess .int32 (laterAllocation.embedding allocation.sourceNext) 0
                  .writable = true →
                  good laterAllocation finalState laterMemory)
    (built : Source.Model.IntResult state i finalState result)
    (typed : resultTyped result)
    {reserved : Block → Prop} {allocation : BlockAllocation}
    {memory dropped finalMemory : Memory.State} {resultValue : Value}
    (relation : AllocationStateRelation projectionIds reserved allocation state dropped)
    (holds : good allocation state dropped)
    (valid : ∀ block, reserved block → memory.validBlock block)
    (reservedDropped : memory.PreservesReservedBlocks reserved dropped)
    (preservation : dropped.PreservesExistingBlocks finalMemory)
    (reading : ghost.intOf finalMemory resultValue = some i)
    (fresh : ¬ IntSmall i → ∃ block : Block, resultValue = .pointer block Offset.zero ∧
      dropped.nextBlock.toNat ≤ block.toNat ∧ block.toNat < finalMemory.nextBlock.toNat ∧
      DecRef.CountAt finalMemory block Offset.zero 1 ∧
      finalMemory.validAccess .int32 block 0 .writable = true) :
    ∃ finalAllocation : BlockAllocation, allocation.Extends finalAllocation ∧
      memory.PreservesReservedBlocks reserved finalMemory ∧
      AllocationStateRelation projectionIds reserved finalAllocation finalState finalMemory ∧
      good finalAllocation finalState finalMemory ∧
      finalAllocation.ValueRelation result resultValue ∧ resultTyped result := by
  have droppedValid : ∀ block, reserved block → dropped.validBlock block :=
    fun block member => reservedDropped.validBlock (valid block member)
  have frame : memory.PreservesReservedBlocks reserved finalMemory :=
    reservedDropped.trans (preservation.preservesReservedBlocks droppedValid)
  rcases built with ⟨small, rfl, rfl⟩ | ⟨large, rfl, rfl⟩
  · rcases Contract.NatComparison.read_shape (c := .intEq) reading with ⟨w, rfl, odd⟩ |
      ⟨block, rfl⟩
    · obtain ⟨-, rfl⟩ := Contract.IntArith.tagged_of_intOf odd reading
      obtain ⟨laterAllocation, extension, -, laterRelation⟩ :=
        relation.preserveTarget preservation
      have fits : intPayload i < CertiLean.Runtime.smallNatBound RuntimeLimits.lean64 := by
        have := Source.Model.intPayload_lt i
        rw [CertiLean.Runtime.smallNatBound_lean64]
        omega
      exact ⟨laterAllocation, extension, frame, laterRelation,
        keeps relation holds extension preservation, ⟨.tagged _ fits, trivial⟩, typed⟩
    · exact absurd small (mpzOf_of_intOf reading).1
  · obtain ⟨block, rfl, above, below, count, writable⟩ := fresh large
    obtain ⟨-, mpz⟩ := mpzOf_of_intOf reading
    have notReserved : ¬ reserved block := fun reservedBlock => by
      have stale := droppedValid block reservedBlock
      unfold Memory.State.validBlock at stale
      omega
    obtain ⟨laterAllocation, extension, laterNext, mapped, laterRelation, allocated⟩ :=
      relation.allocateFresh preservation above below notReserved
        (intObject i) (intObject_valid _)
        (fun _ _ _ => by simp [intObject])
    exact ⟨laterAllocation, extension, frame, laterRelation,
      grows large rfl relation holds extension laterNext preservation
        (by rw [mapped]; exact mpz) (by rw [mapped]; exact count) (by rw [mapped]; exact writable),
      allocated, typed⟩

/--
**A built `Int` result refines its source step under every invariant that the call keeps.** Let
the call of `function` on every list of values related to `vs`, from every memory related to
`state` where `good` holds, return a value that the ghost reads as `i` (`returns`), and let the
source result be built from `state` (`Source.Model.IntResult`: the tagged payload of a small `i`,
or one fresh MPZ object). Then the step from `state` to `finalState` with the result `result` has a
`ClightCallRunAt good` of `function`, under the premises `keeps` and `grows` of `clightCallRunAt`.
It is the run of every built result, whether or not other steps of the operation retain an
argument.
-/
theorem clightCallRunAt_ofResult
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {function : Clight.Function} {ghost : MpzGhost}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {vs : List CertiLean.Runtime.Value}
    {result : CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State} {i : Int}
    (returns : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄
      ⦃xs : List Value⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.ArgumentsRelation vs xs →
          CallReturnsInt program runtime ghost function xs memory i)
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
                DecRef.CountAt laterMemory (laterAllocation.embedding allocation.sourceNext)
                  Offset.zero 1 →
                laterMemory.validAccess .int32 (laterAllocation.embedding allocation.sourceNext) 0
                  .writable = true →
                  good laterAllocation finalState laterMemory)
    (built : Source.Model.IntResult state i finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt good program runtime projectionIds function resultTyped vs state
      finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds valid relatedArguments _
  obtain ⟨resultValue, finalMemory, preservation, reading, fresh, run⟩ :=
    returns relation holds relatedArguments
  obtain ⟨traces, steps⟩ := run caller temporary callerLocals callerTemps continuation
  obtain ⟨laterAllocation, post⟩ := intReturn keeps grows built typed relation holds valid
    (Memory.State.PreservesReservedBlocks.refl reserved memory) preservation reading fresh
  exact ⟨_, finalMemory, laterAllocation, traces, steps, post⟩

/--
**A Clight function of an operation of the source table refines the source step of its extern
under every invariant that the call keeps.** Let no step of `op` return an argument itself
(`kept`), and let the call of `function` return the value of `op` on every list of `Int`s that the
ghost reads (`returns`). Then a source step of the extern of `op` from `state` to `finalState`
with the result `result` has a `ClightCallRunAt good` of `function`, for every invariant `good` of
the world, the source state and the memory such that:
* `reads`: at a world that `AllocationStateRelation` relates to a memory where `good` holds, the
  ghost admits the contracts of the family and ties the source heap in every memory that
  preserves the blocks of that memory;
* `keeps`: `good` at such a world gives `good` at every world that extends it, at every memory
  that preserves the blocks of that memory, with the same source state;
* `grows`: when the step allocates the MPZ object of a result `i` that is not small, `good`
  holds at the final state at every world that extends the world by one source address mapped to
  a block that the ghost reads as `i` and whose `m_rc` field is a writable 32-bit location holding
  the count 1, in every memory that preserves the blocks.
`clightCallRunAt_mpzTied` is the instance at the memory-reading invariant `MpzTied`.
-/
theorem clightCallRunAt
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {op : Source.Model.IntOp} (kept : ∀ vs, op.retained? vs = none) {function : Clight.Function}
    {ghost : MpzGhost} (returns : ReturnsEval program runtime ghost op function)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {vs : List CertiLean.Runtime.Value}
    {result : CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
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
                DecRef.CountAt laterMemory (laterAllocation.embedding allocation.sourceNext)
                  Offset.zero 1 →
                laterMemory.validAccess .int32 (laterAllocation.embedding allocation.sourceNext) 0
                  .writable = true →
                  good laterAllocation finalState laterMemory)
    (step : Source.Model.Prim op.name vs state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt good program runtime projectionIds function resultTyped vs state
      finalState result := by
  obtain ⟨is, i, reps, evaluation, built⟩ := Source.Model.Prim.intArith_inv step
  simp only [Source.Model.IntOp.Result, kept] at built
  exact clightCallRunAt_ofResult
    (fun _ _ memory _ relation holds related => returns memory evaluation fun _ preserved => by
      obtain ⟨admits, ties⟩ := reads relation holds preserved
      exact ⟨admits, intOf_of_intReps ties reps related⟩)
    keeps grows built typed

/-- An integer operation that builds a result preserves the tie at any route ghost. -/
theorem clightCallRunAt_route {op : Source.Model.IntOp} (kept : ∀ vs, op.retained? vs = none)
    {function : Clight.Function} {entry : BlockAllocation} {ghost : MpzGhost} [route : ghost.Route entry]
    (returns : ReturnsEval program runtime ghost op function)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {vs : List CertiLean.Runtime.Value}
    {result : CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim op.name vs state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt (MpzTied ghost entry) program runtime
      projectionIds function resultTyped vs state finalState result :=
  clightCallRunAt kept returns
    (fun _ _ _ _ relation tied preserved =>
      NatArithRun.mpzTied_reads Contract.IntArith.family relation tied preserved)
    (MpzTied.of_preservesExistingBlocks route.framed)
    (fun _ _ allocates _ _ _ _ _ relation tied extension laterNext preserved reading _ _ => by
      subst allocates
      exact NatArithRun.mpzTied_grows rfl relation tied extension laterNext preserved reading)
    step typed

/--
**The non-vacuity of `clightCallRunAt`: its premises hold at the ghost of the route.** At the
memory-reading invariant `MpzTied (MpzGhost.withWord entry entryHeap) entry` and the ghost
`MpzGhost.withWord entry entryHeap`, every source step of the extern of an operation whose steps
build their result has a `ClightCallRunAt` of the function: `NatArithRun.mpzTied_reads` at
`Contract.IntArith.family` gives `reads`, `MpzTied.of_preservesExistingBlocks` gives `keeps` and
`NatArithRun.mpzTied_grows` at the MPZ object of the result (`Source.Model.intObject`) gives
`grows`.
-/
theorem clightCallRunAt_mpzTied {op : Source.Model.IntOp} (kept : ∀ vs, op.retained? vs = none)
    {function : Clight.Function} {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap}
    (returns : ReturnsEval program runtime (MpzGhost.withWord entry entryHeap) op function)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {vs : List CertiLean.Runtime.Value}
    {result : CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim op.name vs state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program runtime
      projectionIds function resultTyped vs state finalState result :=
  clightCallRunAt_route kept returns step typed

/-- The Clight function `function` of an operation of the source table: every name whose
canonical name (`Source.canonical`) is the extern of the operation maps to `function`, and no other
name maps to a function. -/
def functions (op : Source.Model.IntOp) (function : Clight.Function) :
    Lean.Name → Option Clight.Function :=
  fun name => if Source.canonical name = op.name then some function else none

/-- A source step of an operation of the source table keeps the locals: its retained result
increments a reference count (`Source.Model.IntOp.Result`) and its built result keeps the state or
allocates one object (`Source.Model.IntResult`). -/
theorem result_read {op : Source.Model.IntOp} {vs : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {i : Int} {result : CertiLean.Runtime.Value}
    (built : op.Result vs state i finalState result) :
    ∀ fvarId, finalState.read fvarId = state.read fvarId := by
  unfold Source.Model.IntOp.Result at built
  split at built
  · obtain ⟨-, step⟩ := built
    cases step <;> exact fun _ => rfl
  · rcases built with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> exact fun _ => rfl

/--
**An operation of the source table refines on the call route under every invariant at which its
steps run.** For every invariant `good` and every operation `op` of the source table, if every
source step of the extern of `op` has a `ClightCallRunAt good` of `function` (`run`), then for
every module `P` that declares no name whose canonical name is the extern of `op` (`undeclared`),
the typed calls of the modeled externs (`Source.Model.prim`) refine over `functions op function`
under `good` (`CallsRefineAt`): a call of the source name, or of another constant with its C
function (`Source.Model.Prim.toCanonical`), keeps the locals of the caller (`result_read`), and
`run` runs it on Clight.
-/
theorem callsRefineAt_prim_of
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {op : Source.Model.IntOp} {function : Clight.Function}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (run : ∀ {resultTyped : CertiLean.Runtime.Value → Prop} {vs : List CertiLean.Runtime.Value}
      {result : CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State},
      Source.Model.Prim op.name vs state finalState result → resultTyped result →
        ClightCallRunAt good program runtime projectionIds function resultTyped vs state
          finalState result)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, Source.canonical d.name ≠ op.name) :
    CallsRefineAt good program runtime projectionIds P (functions op function)
      Source.Model.prim := by
  intro name arguments state finalState result ⟨_, call⟩ function mapped
  unfold functions at mapped
  split at mapped
  case isFalse => cases mapped
  case isTrue named =>
    cases mapped
    have step : Source.Model.Prim op.name arguments state finalState result := by
      rw [← named]
      exact Source.Model.Prim.toCanonical call
    obtain ⟨_, _, -, -, built⟩ := Source.Model.Prim.intArith_inv step
    refine ⟨result_read built, run step ?_⟩
    rintro ⟨d, member, declared⟩
    exact (undeclared d member (by rw [declared]; exact named)).elim

/--
**An operation of the source table refines on the call route under the memory-reading invariant.**
Under the premises of `clightCallRunAt_mpzTied`, for every module `P` that declares no name whose
canonical name is the extern of `op` (`undeclared`), the typed calls of the modeled externs
(`Source.Model.prim`) refine over `functions op function` under
`MpzTied (MpzGhost.withWord entry entryHeap) entry` (`CallsRefineAt`): `callsRefineAt_prim_of` at
`clightCallRunAt_mpzTied`, which runs every call on Clight, including the call that allocates an
MPZ object.
-/
theorem callsRefineAt_prim {op : Source.Model.IntOp} (kept : ∀ vs, op.retained? vs = none)
    {function : Clight.Function} {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap}
    (returns : ReturnsEval program runtime (MpzGhost.withWord entry entryHeap) op function)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, Source.canonical d.name ≠ op.name) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program runtime
      projectionIds P (functions op function) Source.Model.prim :=
  callsRefineAt_prim_of (clightCallRunAt_mpzTied kept returns) undeclared

end CertiLean.Tactic.Header.IntArithRun
