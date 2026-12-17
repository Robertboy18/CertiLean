/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.CoveredReuse
import CertiLean.Simulation.Concrete.Heap.CountedScalarProj
import CertiLean.Simulation.Concrete.Heap.ResetHeldNested
import CertiLean.Runtime.Contract.OwnedBigRun

/-!
# Field reads of a holder with scalar field reads

The holder `h` of an inner reset block reads its object fields before its `isShared` switch
(`HolderReads`, Heap/ResetHeldNested.lean). When the constructor of `h` has a scalar area, Lean's
expansion of a nested field update `{ s with a := { s.a with b := v } }` also reads the scalar
fields of `h` there (`let y := sproj[n, k] h`), to store them into the new object. A scalar read
needs the scalar areas of the constructor objects of the source heap related to the target memory
(`ScalarHeapReady`), so these reads are simulated under one further entry premise `extra` that
gives it.

* `HolderScalarReads`: the field reads of the holder, in order: object reads `let y := h.i`, which
  advance the field positions as in `HolderReads`, and scalar reads `let y := sproj[n, k] h` into a
  local whose name neither the holder nor a masked local has, which keep them.
  `HolderScalarReads.ofReads`: every `HolderReads` is one with no scalar read, and
  `HolderReads.not_sproj`: its `let`s read no scalar field.
  `HolderScalarReads.ne_nil`: reads that change the masked locals are not empty.
* `ResetPositions.write_scalar_holder`: a scalar read of the holder, at its field count
  (`HolderFields`), gives the field positions with no masked local.
* `LocatedEntryRelation.countedHolderScalarReadsRecursiveWith`: such reads extend a counted
  simulation of their continuation under the entry premises `CountsReady headroom`, the fact and
  the field positions after them, and `extra`, to one of the reads followed by the continuation
  under the same premises at the positions before them, when `extra` survives the assignment of a
  local (`KeepsLetAssign`), as `ScalarHeapReady` itself does (`ScalarHeapReady.keepsLetAssign`),
  and gives `ScalarHeapReady` if some read is a scalar read. Each object read is
  `LocatedEntryRelation.countedProjectionLetRecursiveWith` with `ResetPositions.write_projection`,
  each scalar read `LocatedEntryRelation.countedScalarProjectionLetRecursiveWith` with
  `ResetPositions.write`.
* `LocatedEntryRelation.countedHolderFieldsScalarReadsRecursiveWith`: the same from the field count
  of the holder (`HolderFields`), when there is at least one read: the first read, an object read
  or a scalar read, gives the field positions.

It holds for every program, holder, list of `let`s, pairs, locals, indices, fact and headroom.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- `HolderScalarReads x lets released masked indices released' masked' indices'`: the `let`s
`lets` read, in order, fields of `x`. An object read `let y := x.i` at an object type reads the
field at the position of the first pair not yet read into a local whose name neither `x` nor a
masked local has, which joins the masked locals at their head with its position, as in
`HolderReads`. A scalar read `let y := sproj[n, k] x` whose result type is the expression of the
scalar field type `fieldType` (`typed`), with `k` a multiple of the field's width (`aligned`) and
`8 * n + k < 2 ^ 32` (`fit`), reads into a local whose name neither `x` nor a masked local has and
changes no pair, local or index. From the pairs `released`, the locals `masked` and the indices
`indices`, the reads end at `released'`, `masked'` and `indices'`. -/
inductive HolderScalarReads (x : FVarId) :
    List (LetDecl .impure) → List (FVarId × Nat) → List FVarId → List Nat →
      List (FVarId × Nat) → List FVarId → List Nat → Prop where
  /-- No read. -/
  | nil {released : List (FVarId × Nat)} {masked : List FVarId} {indices : List Nat} :
      HolderScalarReads x [] released masked indices released masked indices
  /-- An object read `let y := x.index` of the first pair `(pending, index)`, then more reads. -/
  | read {declaration : LetDecl .impure} {lets : List (LetDecl .impure)} {pending : FVarId}
      {index : Nat} {released released' : List (FVarId × Nat)} {masked masked' : List FVarId}
      {indices indices' : List Nat}
      (valueShape : declaration.value = .oproj index x)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : x.name ≠ declaration.fvarId.name ∧
        ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
      (rest : HolderScalarReads x lets released (declaration.fvarId :: masked) (index :: indices)
        released' masked' indices') :
      HolderScalarReads x (declaration :: lets) ((pending, index) :: released) masked indices
        released' masked' indices'
  /-- A scalar read `let y := sproj[wordIndex, offset] x`, then more reads. -/
  | scalar {declaration : LetDecl .impure} {lets : List (LetDecl .impure)}
      {released released' : List (FVarId × Nat)} {masked masked' : List FVarId}
      {indices indices' : List Nat} {wordIndex offset : Nat} {fieldType : ScalarFieldType}
      (valueShape : declaration.value = .sproj wordIndex offset x)
      (typed : fieldType.supported.expr = declaration.type)
      (aligned : offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) = 0)
      (fit : 8 * wordIndex + offset < UInt32.size)
      (fresh : x.name ≠ declaration.fvarId.name ∧
        ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
      (rest : HolderScalarReads x lets released masked indices released' masked' indices') :
      HolderScalarReads x (declaration :: lets) released masked indices released' masked'
        indices'

/-- Every `HolderReads` is a `HolderScalarReads` with no scalar read and the same ends, for every
holder, list of `let`s, pairs, locals and indices. -/
theorem HolderScalarReads.ofReads {x : FVarId} {lets : List (LetDecl .impure)}
    {released released' : List (FVarId × Nat)} {masked masked' : List FVarId}
    {indices indices' : List Nat}
    (reads : HolderReads x lets released masked indices released' masked' indices') :
    HolderScalarReads x lets released masked indices released' masked' indices' := by
  induction reads with
  | nil => exact .nil
  | read valueShape objectType fresh _ ih => exact .read valueShape objectType fresh ih

/-- Object reads read no scalar field: no `let` of a `HolderReads` of `x` is a scalar read of `x`,
for every holder, list of `let`s, pairs, locals and indices. -/
theorem HolderReads.not_sproj {x : FVarId} {lets : List (LetDecl .impure)}
    {released released' : List (FVarId × Nat)} {masked masked' : List FVarId}
    {indices indices' : List Nat}
    (reads : HolderReads x lets released masked indices released' masked' indices') :
    ¬ ∃ declaration ∈ lets, ∃ wordIndex offset,
      declaration.value = .sproj wordIndex offset x := by
  induction reads with
  | nil => exact fun ⟨_, member, _⟩ => nomatch member
  | read valueShape _ _ _ ih =>
      rintro ⟨declaration, member, wordIndex, offset, scalar⟩
      rcases List.mem_cons.mp member with rfl | member
      · rw [valueShape] at scalar
        cases scalar
      · exact ih ⟨declaration, member, wordIndex, offset, scalar⟩

/-- One scalar read of the first byte of the scalar area of `x` (word `0`, offset `0`, `uint8`)
into a local of another name is a `HolderScalarReads` that changes no pair, local or index. -/
example (x : FVarId) (declaration : LetDecl .impure)
    (valueShape : declaration.value = .sproj 0 0 x)
    (typed : ScalarFieldType.uint8.supported.expr = declaration.type)
    (fresh : x.name ≠ declaration.fvarId.name) :
    HolderScalarReads x [declaration] [] [] [] [] [] [] :=
  .scalar valueShape typed (Nat.zero_mod _) (by decide) ⟨fresh, fun _ member => nomatch member⟩
    .nil

/-- Reads that end at other masked locals than they start from are not empty, for every holder,
list of `let`s, pairs, locals and indices: no read keeps the masked locals. -/
theorem HolderScalarReads.ne_nil {x : FVarId} {lets : List (LetDecl .impure)}
    {released released' : List (FVarId × Nat)} {masked masked' : List FVarId}
    {indices indices' : List Nat}
    (reads : HolderScalarReads x lets released masked indices released' masked' indices')
    (grown : masked' ≠ masked) : lets ≠ [] := by
  rintro rfl
  cases reads
  exact grown rfl

/-- **A scalar read of the holder.** When every object that `x` reads has `count` object fields and
the positions of `pairs` are, up to order, those of `count` fields, a scalar read
`sproj[n, k] x` that evaluates from `state` to `value`, written into a local `y` whose name is not
that of `x`, gives the field positions `ResetPositions x pairs [] []` with no masked local after
the write, for every local, pairs, count, word index, offset, result type, primitives, state and
value: the read shows that `x` holds the address of a constructor. -/
theorem ResetPositions.write_scalar_holder {x y : FVarId} {pairs : List (FVarId × Nat)}
    {count wordIndex offset : Nat} {resultType : Expr} {primitives : CertiLean.Runtime.Primitives}
    {state : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds : HolderFields x count state)
    (positions : (pairs.map Prod.snd).Perm (List.range count)) (fresh : x.name ≠ y.name)
    (step : EvalLet (CertiLean.Runtime.model primitives) state resultType
      (.sproj wordIndex offset x) state value) :
    ResetPositions x pairs [] [] (state.write y value) := by
  obtain ⟨object, read, projection⟩ := (EvalLet.scalarProjection_iff _ _ _ _ _ _ _ _).mp step
  change CertiLean.Runtime.ScalarProjection primitives.byteOrder _ _ _ _ _ _ _ at projection
  cases projection with
  | constructor lookup _ _ _ _ _ _ =>
      change state.read x = some _ at read
      obtain ⟨fields, usizeFields, scalarBytes, payload, length⟩ := holds _ read _ lookup
      have start : ResetPositions x pairs [] [] state := by
        refine ⟨_, _, fields, usizeFields, scalarBytes, read, lookup, payload, rfl, ?_⟩
        rw [List.append_nil, length]
        exact positions
      exact start.write fresh fun _ member => nomatch member

open CertiLean.EmitC.GeneratedMain in
/--
**Field reads of a holder with scalar field reads.** The `let`s `lets` of `HolderScalarReads x
lets released masked indices released' masked' indices'` extend a simulation of their continuation
`next` under the entry premises `CountsReady headroom`, `fact` with the field positions
`ResetPositions x released' masked' indices'`, and `extra`, to one of `lets` followed by `next`
under `CountsReady headroom`, `fact` with `ResetPositions x released masked indices`, and `extra`,
at the same result relation, execution continuation, lexical root `root` and Clight tail
`clightTail`, for every program, runtime, primitives, context, local, list of `let`s, pairs,
locals, indices, fact, headroom and `extra`, when `extra` survives the assignment of a local
(`keeps`), the write of each read local keeps `fact` (`keepWrite`), and, if some `let` of `lets` is
a scalar read of `x`, `extra` gives `ScalarHeapReady` (`scalarReady`) and `getters` holds: reads
with no scalar read, such as those of `HolderReads` (`HolderReads.not_sproj`), need neither.
`certificate`, `composites_eq`, `getters`, `functionNames`, `compatibility` and `littleEndian` are
the premises of `LocatedEntryRelation.countedScalarProjectionLetRecursiveWith`; at
`extra := ScalarHeapReady`, `scalarReady` is the identity and `keeps` is
`ScalarHeapReady.keepsLetAssign`.
-/
theorem LocatedEntryRelation.countedHolderScalarReadsRecursiveWith
    {x : FVarId} {lets : List (LetDecl .impure)} {next : Code .impure}
    {released released' : List (FVarId × Nat)} {masked masked' : List FVarId}
    {indices indices' : List Nat}
    (reads : HolderScalarReads x lets released masked indices released' masked' indices')
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters :
      (∃ declaration ∈ lets, ∃ wordIndex offset, declaration.value = .sproj wordIndex offset x) →
        GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (littleEndian : primitives.byteOrder = .little)
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (scalarReady :
      (∃ declaration ∈ lets, ∃ wordIndex offset, declaration.value = .sproj wordIndex offset x) →
      ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State},
        extra allocation state memory → ScalarHeapReady allocation state memory)
    (keeps : KeepsLetAssign extra)
    {headroom : Nat} {fact : CertiLean.Runtime.State → Prop}
    (keepWrite : ∀ declaration ∈ lets, ∀ {state : CertiLean.Runtime.State}
      {value : CertiLean.Runtime.Value}, fact state → fact (state.write declaration.fvarId value))
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next clightTail root
        (entryPremises :=
          [CountsReady headroom,
            fun _ sourceState _ =>
              fact sourceState ∧ ResetPositions x released' masked' indices' sourceState,
            extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (lets.foldr (fun declaration code => .let declaration code) next)
      clightTail root
      (entryPremises :=
        [CountsReady headroom,
          fun _ sourceState _ =>
            fact sourceState ∧ ResetPositions x released masked indices sourceState,
          extra]) := by
  induction reads with
  | nil => exact nextRecursive
  | read valueShape objectType fresh _ ih =>
      rw [List.foldr_cons]
      exact LocatedEntryRelation.countedProjectionLetRecursiveWith certificate composites_eq
        functionNames compatibility valueShape objectType
        (fact := fun state => fact state ∧ ResetPositions x _ _ _ state)
        (fun holds read projection =>
          ⟨keepWrite _ List.mem_cons_self holds.1,
            holds.2.write_projection fresh.1 fresh.2 read projection⟩)
        (fun _ outcome preservation held =>
          keeps outcome.initialRelation.runtime outcome.finalRelation.runtime rfl
            outcome.allocationExtension preservation outcome.destinationLookup outcome.assignment
            held)
        (ih (fun ⟨declaration, member, scalar⟩ =>
            getters ⟨declaration, List.mem_cons_of_mem _ member, scalar⟩)
          (fun ⟨declaration, member, scalar⟩ =>
            scalarReady ⟨declaration, List.mem_cons_of_mem _ member, scalar⟩)
          (fun declaration member => keepWrite declaration (List.mem_cons_of_mem _ member))
          nextRecursive)
  | scalar valueShape typed aligned fit fresh _ ih =>
      rw [List.foldr_cons]
      exact LocatedEntryRelation.countedScalarProjectionLetRecursiveWith certificate composites_eq
        (getters ⟨_, List.mem_cons_self, _, _, valueShape⟩) functionNames compatibility valueShape
        typed aligned fit littleEndian
        (scalarReady ⟨_, List.mem_cons_self, _, _, valueShape⟩)
        keeps (fact := fun state => fact state ∧ ResetPositions x _ _ _ state)
        (fun holds _ => ⟨keepWrite _ List.mem_cons_self holds.1, holds.2.write fresh.1 fresh.2⟩)
        (ih (fun ⟨declaration, member, scalar⟩ =>
            getters ⟨declaration, List.mem_cons_of_mem _ member, scalar⟩)
          (fun ⟨declaration, member, scalar⟩ =>
            scalarReady ⟨declaration, List.mem_cons_of_mem _ member, scalar⟩)
          (fun declaration member => keepWrite declaration (List.mem_cons_of_mem _ member))
          nextRecursive)

open CertiLean.EmitC.GeneratedMain in
/--
**Field reads of a holder with scalar field reads, from its field count.** The `let`s `lets` of
`HolderScalarReads x lets pairs [] [] released' masked' indices'` from no masked local, whose pairs
`pairs` have, up to order, the positions of `count` fields, and which read at least one field
(`nonempty`), extend a simulation of their continuation `next` under the entry premises
`CountsReady headroom`, `fact` with `ResetPositions x released' masked' indices'`, and `extra`, to
one of `lets` followed by `next` under `CountsReady headroom`, `fact` with `HolderFields x count`,
and `extra`, at the same result relation, execution continuation, lexical root `root` and Clight
tail `clightTail`, for every program, runtime, primitives, context, local, list of `let`s, pairs,
locals, indices, count, fact, headroom and `extra`, under the premises of
`LocatedEntryRelation.countedHolderScalarReadsRecursiveWith`. The first read gives the field
positions (`ResetPositions.write_holder` for an object read, `ResetPositions.write_scalar_holder`
for a scalar read), and the reads after it are
`LocatedEntryRelation.countedHolderScalarReadsRecursiveWith`. Reads that read an object field are
not empty (`HolderScalarReads.ne_nil`).
-/
theorem LocatedEntryRelation.countedHolderFieldsScalarReadsRecursiveWith
    {x : FVarId} {lets : List (LetDecl .impure)} {next : Code .impure}
    {pairs released' : List (FVarId × Nat)} {masked' : List FVarId} {indices' : List Nat}
    {count : Nat}
    (reads : HolderScalarReads x lets pairs [] [] released' masked' indices')
    (nonempty : lets ≠ [])
    (positions : (pairs.map Prod.snd).Perm (List.range count))
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters :
      (∃ declaration ∈ lets, ∃ wordIndex offset, declaration.value = .sproj wordIndex offset x) →
        GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (littleEndian : primitives.byteOrder = .little)
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (scalarReady :
      (∃ declaration ∈ lets, ∃ wordIndex offset, declaration.value = .sproj wordIndex offset x) →
      ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State},
        extra allocation state memory → ScalarHeapReady allocation state memory)
    (keeps : KeepsLetAssign extra)
    {headroom : Nat} {fact : CertiLean.Runtime.State → Prop}
    (keepWrite : ∀ declaration ∈ lets, ∀ {state : CertiLean.Runtime.State}
      {value : CertiLean.Runtime.Value}, fact state → fact (state.write declaration.fvarId value))
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next clightTail root
        (entryPremises :=
          [CountsReady headroom,
            fun _ sourceState _ =>
              fact sourceState ∧ ResetPositions x released' masked' indices' sourceState,
            extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (lets.foldr (fun declaration code => .let declaration code) next)
      clightTail root
      (entryPremises :=
        [CountsReady headroom,
          fun _ sourceState _ => fact sourceState ∧ HolderFields x count sourceState,
          extra]) := by
  cases reads with
  | nil => exact absurd rfl nonempty
  | read valueShape objectType fresh rest =>
      rw [List.foldr_cons]
      exact LocatedEntryRelation.countedProjectionLetRecursiveWith certificate composites_eq
        functionNames compatibility valueShape objectType
        (fact := fun state => fact state ∧ HolderFields x count state)
        (fun holds read projection =>
          ⟨keepWrite _ List.mem_cons_self holds.1,
            ResetPositions.write_holder holds.2 positions fresh.1 read projection⟩)
        (fun _ outcome preservation held =>
          keeps outcome.initialRelation.runtime outcome.finalRelation.runtime rfl
            outcome.allocationExtension preservation outcome.destinationLookup outcome.assignment
            held)
        (LocatedEntryRelation.countedHolderScalarReadsRecursiveWith rest certificate composites_eq
          (fun ⟨declaration, member, scalar⟩ =>
            getters ⟨declaration, List.mem_cons_of_mem _ member, scalar⟩)
          functionNames compatibility littleEndian
          (fun ⟨declaration, member, scalar⟩ =>
            scalarReady ⟨declaration, List.mem_cons_of_mem _ member, scalar⟩)
          keeps
          (fun declaration member => keepWrite declaration (List.mem_cons_of_mem _ member))
          nextRecursive)
  | scalar valueShape typed aligned fit fresh rest =>
      rw [List.foldr_cons]
      exact LocatedEntryRelation.countedScalarProjectionLetRecursiveWith certificate composites_eq
        (getters ⟨_, List.mem_cons_self, _, _, valueShape⟩) functionNames compatibility valueShape
        typed aligned fit littleEndian
        (scalarReady ⟨_, List.mem_cons_self, _, _, valueShape⟩)
        keeps (fact := fun state => fact state ∧ HolderFields x count state)
        (fun holds step => ⟨keepWrite _ List.mem_cons_self holds.1,
          ResetPositions.write_scalar_holder holds.2 positions fresh.1 (valueShape ▸ step)⟩)
        (LocatedEntryRelation.countedHolderScalarReadsRecursiveWith rest certificate composites_eq
          (fun ⟨declaration, member, scalar⟩ =>
            getters ⟨declaration, List.mem_cons_of_mem _ member, scalar⟩)
          functionNames compatibility littleEndian
          (fun ⟨declaration, member, scalar⟩ =>
            scalarReady ⟨declaration, List.mem_cons_of_mem _ member, scalar⟩)
          keeps
          (fun declaration member => keepWrite declaration (List.mem_cons_of_mem _ member))
          nextRecursive)

end CertiLean.CompCert.V318.Concrete.Runtime
