/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Reset.Nested

/-!
# The entry of a reset block of an owned local of an enclosing `resetjp`

In Lean's expansion of a nested field update, the body of the join point `resetjp` of an outer
reset block reads the fields of one of its owned locals, the holder, and resets the holder with an
inner block. The holder's object is not the outer reuse cell, so the entry fact of the outer reuse
switch does not say how many object fields it has; that count is carried as `HolderFields`
through the outer `isShared` arms, which only change counts, free objects and write the token and
the flag.

* `HolderFields x count`: every object that `x` reads is a constructor with `count` object fields.
  `HolderFields.write` and `HolderFields.of_countErasure` are its steps.
* `ResetPositions.write_holder`: the first field read of the holder starts the field positions
  `ResetPositions` of the inner block.
* `ResetPositions.maskedBoxed`: the field locals of `ResetPositions` read no unboxed scalar when
  the holder's object is outside the open reuse cells.
* `ResetReuseEntryHeldCells.nestedEntry`: the entry fact of the outer reuse switch, the field
  positions of the holder and no unboxed scalar in an owned local give the entry fact of
  `JumpStructuralEnvironment.countedCoveredResetNestedLiteralsReuseRecursive`.
* `HolderReads`: the field reads of the holder before the inner block, in order.
  `LocatedEntryRelation.countedHolderReadsRecursive` simulates them at the field positions, and
  `LocatedEntryRelation.countedHolderFieldsReadsRecursive` from `HolderFields`, its first read
  starting the positions.
* `JumpStructuralEnvironment.countedHeldNestedResetRecursive`: the field reads of the holder and
  the inner reset block whose reuse body goes on to the enclosing reuse switch.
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

/-- `HolderFields x count state`: every object at a heap address that `x` reads is a constructor
with `count` object fields. -/
def HolderFields (x : FVarId) (count : Nat) (state : CertiLean.Runtime.State) : Prop :=
  ∀ cell, state.read x = some (.heap cell) → ∀ object, state.heap cell = some object →
    ∃ fields usizeFields scalarBytes,
      object.payload = .constructor fields usizeFields scalarBytes ∧ fields.length = count

/-- A local that reads no heap address has `HolderFields` at every count, for every local and
count: the empty state is one. -/
example (x : FVarId) (count : Nat) : HolderFields x count CertiLean.Runtime.State.empty := by
  intro _ read
  cases read

/-- Writing a local whose name is not that of `x` keeps `HolderFields x count`, for every local,
count, state and value: the heap stays. -/
theorem HolderFields.write {x localId : FVarId} {count : Nat} {state : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value} (holds : HolderFields x count state)
    (fresh : x.name ≠ localId.name) : HolderFields x count (state.write localId value) := by
  intro cell read object lookup
  rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ fresh] at read
  exact holds cell read object lookup

/-- A step that changes only counts and frees objects keeps `HolderFields`, for every local, count
and pair of states: the locals stay and every object after the step is an object before it up to
its count (`State.CountErasure`), with the same payload. -/
theorem HolderFields.of_countErasure {x : FVarId} {count : Nat}
    {state later : CertiLean.Runtime.State} (holds : HolderFields x count state)
    (erasure : later.CountErasure state) : HolderFields x count later := by
  intro cell read object lookup
  obtain ⟨references, before⟩ := erasure.objects cell object lookup
  obtain ⟨fields, usizeFields, scalarBytes, payload, length⟩ :=
    holds cell ((erasure.read x).symm.trans read) _ before
  exact ⟨fields, usizeFields, scalarBytes, payload, length⟩

/-- **The first field read of the holder.** When every object that `x` reads has `count` object
fields and the positions of `(pending, index) :: pairs` are, up to order, those of `count` fields,
reading the field at `index` of the object of `x` into a local `y` whose name is not that of `x`
gives the field positions `ResetPositions x pairs [y] [index]` after the write of `y`
(`ResetPositions.write_projection`), for every local, pairs, index, count, state and value: the
read shows that `x` holds the address of a constructor. -/
theorem ResetPositions.write_holder {x y pending : FVarId} {pairs : List (FVarId × Nat)}
    {index count : Nat} {state : CertiLean.Runtime.State}
    {holder result : CertiLean.Runtime.Value} (holds : HolderFields x count state)
    (positions : (((pending, index) :: pairs).map Prod.snd).Perm (List.range count))
    (fresh : x.name ≠ y.name) (read : state.read x = some holder)
    (projection : CertiLean.Runtime.ObjectProjection index holder state state result) :
    ResetPositions x pairs [y] [index] (state.write y result) := by
  have start : ResetPositions x ((pending, index) :: pairs) [] [] state := by
    rcases projection with ⟨lookup, _, _⟩
    obtain ⟨fields, usizeFields, scalarBytes, payload, length⟩ := holds _ read _ lookup
    refine ⟨_, _, fields, usizeFields, scalarBytes, read, lookup, payload, rfl, ?_⟩
    rw [List.append_nil, length]
    exact positions
  exact start.write_projection fresh (fun _ member => nomatch member) read projection

/-- The field locals of `ResetPositions` read no unboxed scalar when the object of `x` lies outside
the open reuse cells, for every context, frame, owned locals, cells, pairs, locals, indices and
state: they read synchronous children of that object, which are present (`ResetCellsFact.present`),
and a scalar is not. -/
theorem ResetPositions.maskedBoxed {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {owned masked : List FVarId}
    {cells : List CertiLean.Runtime.Address} {x : FVarId} {released : List (FVarId × Nat)}
    {indices : List Nat} {state : CertiLean.Runtime.State}
    (holds : ResetCellsFact frame owned cells [] state)
    (positions : ResetPositions x released masked indices state)
    (outside : ∀ cell, state.read x = some (.heap cell) → cell ∉ cells) :
    ObjectLocalsBoxed context masked state := by
  obtain ⟨cell, object, fields, usizeFields, scalarBytes, read, lookup, payload, maskedReads, _⟩ :=
    positions
  intro id scalar _ member scalarRead _
  obtain ⟨children, synchronous, present⟩ := holds.present cell object (outside cell read) lookup
  rw [payload] at synchronous
  simp only [CertiLean.Runtime.Payload.synchronousChildren?, Option.some.injEq] at synchronous
  subst synchronous
  have mapped : state.read id ∈ indices.map (fun index => fields[index]?) := by
    rw [← maskedReads]
    exact List.mem_map.mpr ⟨id, member, rfl⟩
  obtain ⟨_, _, field⟩ := List.mem_map.mp mapped
  rw [scalarRead] at field
  exact (show False from present _ (List.mem_of_getElem? field)).elim

/-- **The entry of the inner block.** At the entry fact of the outer reuse switch with the owned
locals `held` and the open reuse cells `cells`, each named by a frame value, no unboxed scalar in an
owned local, the field positions of the holder `x` and `held` equal to `x :: owned` up to order, the
entry fact holds at `x :: owned`, and no field local nor owned local reads an unboxed scalar, for
every context, frame, locals, indices, size, token, flag, cells, pairs and state:
`ResetCellsFact.perm`, and the object of `x` is no open cell (`ResetCellsFact.away` for the outer
reuse cell, `ResetCellsFact.away_frame` for the others), so `ResetPositions.maskedBoxed` applies.
These are the facts that `JumpStructuralEnvironment.countedCoveredResetNestedLiteralsReuseRecursive`
enters with. -/
theorem ResetReuseEntryHeldCells.nestedEntry {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {held owned masked outerMasked : List FVarId}
    {indices outerIndices : List Nat} {size : Nat} {token flag x : FVarId}
    {cells : List CertiLean.Runtime.Address} {released : List (FVarId × Nat)}
    {state : CertiLean.Runtime.State}
    (holds : ResetReuseEntryHeldCells context frame held outerMasked outerIndices size token flag
      cells state)
    (named : ∀ cell ∈ cells, CertiLean.Runtime.Value.heap cell ∈ frame)
    (boxed : ObjectLocalsBoxed context held state)
    (positions : ResetPositions x released masked indices state)
    (reorder : held.Perm (x :: owned)) :
    ResetReuseEntryHeldCells context frame (x :: owned) outerMasked outerIndices size token flag
        cells state ∧
      ResetPositions x released masked indices state ∧
      ObjectLocalsBoxed context (masked ++ owned) state := by
  have combine : ObjectLocalsBoxed context masked state →
      ObjectLocalsBoxed context (masked ++ owned) state := fun maskedBoxed _ _ _ member read
        lookup =>
    (List.mem_append.mp member).elim (fun found => maskedBoxed found read lookup)
      (fun found => boxed (reorder.mem_iff.mpr (List.mem_cons_of_mem _ found)) read lookup)
  have holder : x ∈ held := reorder.mem_iff.mpr List.mem_cons_self
  rcases holds with ⟨cell, fields, flagRead, cellFact, tokenRead, objectFact, outerReads,
      nonScalar, length⟩ | ⟨flagRead, cellsFact, slowBoxed⟩
  · refine ⟨.inl ⟨cell, fields, flagRead, cellFact.perm ((reorder.cons token).filterMap _),
      tokenRead, objectFact, outerReads, nonScalar, length⟩, positions, combine ?_⟩
    refine positions.maskedBoxed (holds := cellFact) fun other read inside => ?_
    rcases List.mem_cons.mp inside with same | inside
    · rw [same] at read
      exact ResetCellsFact.away (holds := cellFact) tokenRead (.heap cell)
        (List.mem_append_left _ (List.mem_filterMap.mpr ⟨x, holder, read⟩)) rfl
    · exact ResetCellsFact.away_frame (holds := cellFact) (List.mem_cons_of_mem _ inside)
        (named other inside) (.heap other) (List.mem_append_right _
          (List.mem_filterMap.mpr ⟨x, List.mem_cons_of_mem _ holder, read⟩)) rfl
  · refine ⟨.inr ⟨flagRead, cellsFact.perm (reorder.filterMap _),
      slowBoxed.subset fun _ member => reorder.mem_iff.mpr member⟩, positions, combine ?_⟩
    exact positions.maskedBoxed (holds := cellsFact) fun other read inside =>
      ResetCellsFact.away_frame (holds := cellsFact) inside (named other inside) (.heap other)
        (List.mem_append_right _ (List.mem_filterMap.mpr ⟨x, holder, read⟩)) rfl

/-- `HolderReads x lets released masked indices released' masked' indices'`: the `let`s `lets` read,
in order, fields of `x` at object types: each reads the field at the position of the first pair not
yet read into a local whose name neither `x` nor a masked local has, which joins the masked locals
at their head with its position. From the pairs `released`, the locals `masked` and the indices
`indices`, the reads end at `released'`, `masked'` and `indices'`. -/
inductive HolderReads (x : FVarId) :
    List (LetDecl .impure) → List (FVarId × Nat) → List FVarId → List Nat →
      List (FVarId × Nat) → List FVarId → List Nat → Prop where
  /-- No read. -/
  | nil {released : List (FVarId × Nat)} {masked : List FVarId} {indices : List Nat} :
      HolderReads x [] released masked indices released masked indices
  /-- A read `let y := x.index` of the first pair `(pending, index)`, then more reads. -/
  | read {declaration : LetDecl .impure} {lets : List (LetDecl .impure)} {pending : FVarId}
      {index : Nat} {released released' : List (FVarId × Nat)} {masked masked' : List FVarId}
      {indices indices' : List Nat}
      (valueShape : declaration.value = .oproj index x)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : x.name ≠ declaration.fvarId.name ∧
        ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
      (rest : HolderReads x lets released (declaration.fvarId :: masked) (index :: indices)
        released' masked' indices') :
      HolderReads x (declaration :: lets) ((pending, index) :: released) masked indices released'
        masked' indices'

/-- One read of the field `0` of `x` into a local of another name, at an object type, is a
`HolderReads` from the one pair `(pending, 0)` and no masked local. -/
example (x pending : FVarId) (declaration : LetDecl .impure)
    (valueShape : declaration.value = .oproj 0 x)
    (objectType : Direct.isObjectType declaration.type = true)
    (fresh : x.name ≠ declaration.fvarId.name) :
    HolderReads x [declaration] [(pending, 0)] [] [] [] [declaration.fvarId] [0] :=
  .read valueShape objectType ⟨fresh, fun _ member => nomatch member⟩ .nil

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**Field reads of a holder.** The `let`s `lets` of `HolderReads x lets released masked indices
released' masked' indices'` extend a counted simulation of their continuation `next` from
`headroom` at a fact `fact` and the field positions `ResetPositions x released' masked' indices'`
to one of `lets` followed by `next` at `fact` and `ResetPositions x released masked indices`, at
the same result relation, execution continuation, lexical root `root` and Clight tail
`clightTail`, for every program, runtime, primitives, context, local, list of `let`s, pairs,
locals, indices, fact and headroom, when the write of each read local keeps `fact` (`keepWrite`).
Each read is `countedProjectionLetRecursive`, whose positions step is
`ResetPositions.write_projection`.
-/
theorem LocatedEntryRelation.countedHolderReadsRecursive
    {x : FVarId} {lets : List (LetDecl .impure)} {next : Code .impure}
    {released released' : List (FVarId × Nat)} {masked masked' : List FVarId}
    {indices indices' : List Nat}
    (reads : HolderReads x lets released masked indices released' masked' indices')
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
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {headroom : Nat} {fact : CertiLean.Runtime.State → Prop}
    (keepWrite : ∀ declaration ∈ lets, ∀ {state : CertiLean.Runtime.State}
      {value : CertiLean.Runtime.Value}, fact state → fact (state.write declaration.fvarId value))
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (fun state => fact state ∧ ResetPositions x released' masked' indices' state)
        next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom
      (fun state => fact state ∧ ResetPositions x released masked indices state)
      (lets.foldr (fun declaration code => .let declaration code) next) root clightTail := by
  induction reads with
  | nil => exact nextRecursive
  | read valueShape objectType fresh _ ih =>
      rw [List.foldr_cons]
      exact LocatedEntryRelation.countedProjectionLetRecursive certificate composites_eq
        functionNames compatibility valueShape objectType
        (fun holds read projection =>
          ⟨keepWrite _ List.mem_cons_self holds.1,
            holds.2.write_projection fresh.1 fresh.2 read projection⟩)
        (ih (fun declaration member => keepWrite declaration (List.mem_cons_of_mem _ member))
          nextRecursive)

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**Field reads of a holder from its field count.** The `let`s `lets` of `HolderReads x lets pairs []
[] released' masked' indices'` from no masked local, whose pairs `pairs` have, up to order, the
positions of `count` fields, extend a counted simulation of their continuation `next` from
`headroom` at `fact` and `ResetPositions x released' masked' indices'` to one of `lets` followed by
`next` at `fact` and `HolderFields x count`, at the same result relation, execution continuation,
lexical root `root` and Clight tail `clightTail`, for every program, runtime, primitives, context,
local, list of `let`s, pairs, locals, indices, count, fact and headroom, when the write of each read
local keeps `fact` (`keepWrite`). The first read is `countedProjectionLetRecursive` with
`ResetPositions.write_holder`; the others are `LocatedEntryRelation.countedHolderReadsRecursive`.
With no read the block resets no field local, and the theorem asks for one.
-/
theorem LocatedEntryRelation.countedHolderFieldsReadsRecursive
    {x : FVarId} {lets : List (LetDecl .impure)} {next : Code .impure}
    {pairs released' : List (FVarId × Nat)} {masked' : List FVarId} {indices' : List Nat}
    {count : Nat}
    (reads : HolderReads x lets pairs [] [] released' masked' indices')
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
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {headroom : Nat} {fact : CertiLean.Runtime.State → Prop}
    (keepWrite : ∀ declaration ∈ lets, ∀ {state : CertiLean.Runtime.State}
      {value : CertiLean.Runtime.Value}, fact state → fact (state.write declaration.fvarId value))
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (fun state => fact state ∧ ResetPositions x released' masked' indices' state)
        next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom
      (fun state => fact state ∧ HolderFields x count state)
      (lets.foldr (fun declaration code => .let declaration code) next) root clightTail := by
  cases reads with
  | nil => exact absurd rfl nonempty
  | read valueShape objectType fresh rest =>
      rw [List.foldr_cons]
      exact LocatedEntryRelation.countedProjectionLetRecursive certificate composites_eq
        functionNames compatibility valueShape objectType
        (fun holds read projection =>
          ⟨keepWrite _ List.mem_cons_self holds.1,
            ResetPositions.write_holder holds.2 positions fresh.1 read projection⟩)
        (LocatedEntryRelation.countedHolderReadsRecursive rest certificate composites_eq
          functionNames compatibility
          (fun declaration member => keepWrite declaration (List.mem_cons_of_mem _ member))
          nextRecursive)

namespace JumpStructuralEnvironment

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**A reset block of an owned local of an enclosing `resetjp`, after its field reads.** In the body
of an enclosing `resetjp`, at a fact `fact` that gives the entry fact `ResetReuseEntryHeldCells
directContext frame held outerMasked outerIndices outerSize outerToken outerFlag cells` of the
enclosing reuse switch (`entry`), with `held` equal to
`sw.origin :: owned` up to order for the holder `sw.origin` (`reorder`), and with `HolderFields
sw.origin count`: the field reads `lets` of the holder (`HolderReads`, from the pairs
`holderPairs` of the positions of `count` fields to the pairs, locals and indices of its reset),
followed by the reset block of
`countedCoveredResetNestedLiteralsReuseRecursive` at no `let`, have a counted simulation from
`headroom + sw.masked.length`, for every frame, list of locals, cells, enclosing field locals,
indices and size, fact and count, under the premises of that theorem, when the write of each read
local keeps `fact` (`keepWrite`). The reads are
`LocatedEntryRelation.countedHolderFieldsReadsRecursive`, and their end state enters the block by
`ResetReuseEntryHeldCells.nestedEntry`, where a typed source state holds no unboxed scalar in a
local of object type (`SourceStateTyped.objectLocalsBoxed`).
-/
theorem countedHeldNestedResetRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : DataRuntimeHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {clightTail : List Clight.Statement}
    {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    {cells : List CertiLean.Runtime.Address}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (params : decl.params.toList = [token, flag])
    (typed : Source.Ownership.resetArmsTyped next = true)
    (declarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8)
    (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
    (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
    (checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name)
    (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
    (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (named : ∀ cell ∈ cells, CertiLean.Runtime.Value.heap cell ∈ frame)
    {outerMasked : List FVarId} {outerIndices : List Nat} {outerSize : Nat}
    {outerToken outerFlag : FVarId}
    (outerFresh : ∀ other ∈ outerToken :: outerFlag :: outerMasked, other.name ≠ sw.check.name ∧
      other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
      ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program ids.release.projection)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    (value :
      decl.value = .jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel token.fvarId alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag.fvarId = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31)
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : (sw.masked ++ owned).Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ sw.masked.zip indices)
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm
        (sw.masked ++ owned))
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (reuseFresh : ∀ other ∈ outerToken :: outerFlag :: outerMasked,
      other.name ≠ rsw.alloc.fvarId.name ∧ other.name ≠ z.fvarId.name)
    (ownedAllocFresh : ∀ other ∈ owned, other.name ≠ rsw.alloc.fvarId.name)
    (restKept : ∀ id ∈ restOwned, id ∈ owned)
    {lets : List (LetDecl .impure)} {holderPairs : List (FVarId × Nat)} {count : Nat}
    {held : List FVarId} {fact : CertiLean.Runtime.State → Prop}
    (reads : HolderReads sw.origin lets holderPairs [] [] sw.released sw.masked indices)
    (nonempty : lets ≠ [])
    (positions : (holderPairs.map Prod.snd).Perm (List.range count))
    (keepWrite : ∀ declaration ∈ lets, ∀ {state : CertiLean.Runtime.State}
      {value : CertiLean.Runtime.Value}, fact state → fact (state.write declaration.fvarId value))
    (entry : ∀ state, fact state →
      ResetReuseEntryHeldCells directContext frame held outerMasked outerIndices outerSize
        outerToken outerFlag cells state)
    (reorder : held.Perm (sw.origin :: owned))
    (reuseBodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context reuseJoin.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives ids.release.projection directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation
              ((sourceJoins.insert decl).insert reuseJoin) sourceResult resultRelation
              reuseJoin.value
              bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ => ResetReuseEntryHeldCells directContext
                    frame (z.fvarId :: restOwned) outerMasked outerIndices outerSize outerToken
                    outerFlag cells sourceState])) :
    CountedLocatedRecursiveWith program runtime primitives ids.release.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
      (headroom + sw.masked.length)
      (fun source => fact source ∧ HolderFields sw.origin count source)
      (lets.foldr (fun declaration code => .let declaration code) (.jp decl next)) root
      clightTail := by
  have nested := countedCoveredResetNestedLiteralsReuseRecursive (lets := [])
    (clightTail := clightTail) (executionContinuation := executionContinuation)
    (reserved := reserved) (rootMemory := rootMemory) (targetLocals := targetLocals)
    (rootAllocation := rootAllocation) (sourceJoins := sourceJoins) (sourceResult := sourceResult)
    (resultRelation := resultRelation) (outerIndices := outerIndices) (outerSize := outerSize)
    projection_eq certificate composites_eq
    includes decrementRefinement checkedProgramInput directTarget exclusive objectLayout namesNodup
    incrementHeader decrementHeader functionNames compatibility argumentsEnvironment header
    structural switch params typed declarationType discriminantType releasedFresh checkReleased
    checkFresh tokenFresh flagFresh distinct named outerFresh constructorIncludes setterIncludes
    objectSetHeader tagHeader setters littleEndian value (fun empty => absurd rfl empty)
    (fun _ member => absurd member List.not_mem_nil) reuseSwitch reuseTarget reuseParams
    flagType reference room fits consumedArgs consumedTypes slowReorder allocFresh keptPairs
    storedPositions fastReorder zFresh reuseFresh ownedAllocFresh restKept (fun same => by
      intro _ _ _ _ bodyLowering valid avoids below unreserved _ _ _ _ _ located counts holds
      exact reuseBodyRecursive same bodyLowering valid avoids below unreserved located counts
        holds.1)
  rw [projection_eq] at nested ⊢
  exact LocatedEntryRelation.countedHolderFieldsReadsRecursive reads nonempty positions
    certificate composites_eq functionNames compatibility keepWrite (by
      intro valid avoids below unreserved _ _ _ _ _ located counts holds typedState
      exact nested valid avoids below unreserved located counts
        ((entry _ holds.1).nestedEntry named typedState.objectLocalsBoxed holds.2 reorder)
        typedState)

end JumpStructuralEnvironment

end CertiLean.CompCert.V318.Concrete.Runtime
