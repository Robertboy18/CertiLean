/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.Closing
public import CertiLean.Simulation.Concrete.SelfTail.Counted

import all Lean.Compiler.LCNF.Basic

/-!
# The entry premise of the contract line on the steps of object `cases` and field projections

The counted contract simulation (`CalleeBodyReadyWith.countedFramedLocatedRecursiveOn`) runs
under the entry premise `WithCounts 0 good`: the counts and a predicate `good` of the world, the
source state and the memory, for example the tie `MpzTied ghost entry` of the MPZ objects of a
framed ghost. The steps of the object `cases` and the field projections of
`CountedShapedReadyWith` (`Body/Counted/Shaped.lean`) need two more laws of that entry premise,
which this module proves for every `good` that has them:

* `KeepsPreserveTarget.withCounts`: `WithCounts headroom good` survives target-only activity that
  keeps every existing block (the setup call of `lean_obj_tag`), when `good` does;
* `KeepsLetAssign.withCounts`: `WithCounts headroom good` survives a `let` run as a call and the
  assignment of a local block (the call of `lean_ctor_get`), when `good` does;
* `MpzGhost.Framed.keepsLetAssign`: the tie of a framed ghost survives such a `let`, since the
  assigned block is a local block, which no allocated source address maps to;
* `KeepsJump.withCounts` and `MpzGhost.Framed.keepsJump`: `WithCounts headroom good` and the tie
  of a framed ghost survive the assignments of a self tail call, which keep the heap and the
  blocks of its objects.

With them, `CountedShapedReadyAt.countedRecursiveAt` runs every body certified by
`CountedShapedReadyAt … pointers cells claims` whose `body` arms pass `ContractLine.checkCounted`
under the entry premise `WithCounts 0 good`, on the states of the heap-shape invariant, at a root
frame where the statics of `pointers` are placed and the once cells of `cells` are filled, when the
`lean_obj_tag` callee runs on every discriminant whose shape implies a claimed shape
(`CountedShapedReadyOn.countedRecursiveAt` is it with no static and no cell), and
`SelfTailCallee.countedShapedOnCallRefinesAt` closes such a body whose arms may make self tail
calls into a contract claim of its generated function (`ShapedCallRefinesAt`): from every caller
world and memory with `WithCounts 0 good` to a final world and memory with `WithCounts 0 good`,
for every `good` with these laws that does not read the frame's locals. At the constructor claims
of `CountedShapedReadyWith` the callee runs on every discriminant
(`ObjectTagCalleeRuns.of_constructorClaim`): these are
`CountedShapedReadyWith.countedRecursiveAt` and `SelfTailCallee.countedShapedCallRefinesAt`
(`SelfTailCallee.countedShapedCallRefinesAt_mpzTied` at the tie of a framed ghost).

They hold for every program.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- `WithCounts headroom good` survives target-only activity that keeps every existing block, for
a world that extends the earlier one, when `good` does (`CountsReady.keepsPreserveTarget`). -/
theorem KeepsPreserveTarget.withCounts
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : KeepsPreserveTarget good) (headroom : Nat) :
    KeepsPreserveTarget (WithCounts headroom good) :=
  fun relation extension preservation both =>
    ⟨CountsReady.keepsPreserveTarget headroom relation extension preservation both.1,
      keeps relation extension preservation both.2⟩

/-- `WithCounts headroom good` survives a `let` run as a call that keeps every existing block,
followed by the assignment of a local block, when `good` does (`CountsReady.keepsLetAssign`). -/
theorem KeepsLetAssign.withCounts
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : KeepsLetAssign good) (headroom : Nat) :
    KeepsLetAssign (WithCounts headroom good) :=
  fun relation laterRelation heap_eq extension preservation lookup assignment both =>
    ⟨CountsReady.keepsLetAssign headroom relation laterRelation heap_eq extension preservation
        lookup assignment both.1,
      keeps relation laterRelation heap_eq extension preservation lookup assignment both.2⟩

/-- The tie of a framed ghost survives a `let` run as a call that keeps every existing block
(`MpzTied.of_preservesExistingBlocks`), followed by the assignment of a local block: the block of
an allocated source address is not a local block (`AllocationStateRelation.heapBlock_not_reserved`
after the assignment), so the assignment keeps it (`Memory.assignLocation_agreesAt_of_ne`). -/
theorem MpzGhost.Framed.keepsLetAssign {ghost : MpzGhost} (framed : ghost.Framed)
    (entry : BlockAllocation) : KeepsLetAssign (MpzTied ghost entry) := by
  intro _ _ _ _ _ laterAllocation _ _ _ _ _ identifier block _ localType _ _ _ relation
    laterRelation heap_eq extension preservation lookup assignment tied
  have called := MpzTied.of_preservesExistingBlocks framed relation tied extension preservation
  refine ⟨called.1, fun address _ _ below found payload => ?_⟩
  have different : laterAllocation.embedding address ≠ block := fun equal =>
    laterRelation.heapBlock_not_reserved found
      (by rw [equal]; exact ⟨identifier, localType, lookup⟩)
  rw [framed.agrees (Memory.assignLocation_agreesAt_of_ne different assignment)]
  rw [heap_eq] at found
  exact called.2 below found payload

/-- `WithCounts headroom good` survives a step that keeps the heap and the blocks of its objects
(`KeepsJump`), when `good` does (`CountsReady.keepsJump`). -/
theorem KeepsJump.withCounts
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : KeepsJump good) (headroom : Nat) : KeepsJump (WithCounts headroom good) :=
  fun relation heap_eq extension agrees both =>
    ⟨CountsReady.keepsJump headroom relation heap_eq extension agrees both.1,
      keeps relation heap_eq extension agrees both.2⟩

/-- The tie of a framed ghost survives a step that keeps the heap and the blocks of its objects
(`KeepsJump`): the block of every allocated source address is unchanged in the later world
(`BlockAllocation.Extends.toBlock_eq`) and the later memory agrees with the earlier one there
(`Framed.agrees`). -/
theorem MpzGhost.Framed.keepsJump {ghost : MpzGhost} (framed : ghost.Framed)
    (entry : BlockAllocation) : KeepsJump (MpzTied ghost entry) := by
  intro _ _ _ _ _ _ _ _ relation heap_eq extension agrees tied
  refine ⟨tied.1.trans extension, fun address _ _ _ found payload => ?_⟩
  rw [heap_eq] at found
  have below := relation.heapAddressBelow found
  rw [extension.toBlock_eq below, framed.agrees (agrees address _ found)]
  exact tied.2 below found payload


section ContractShaped

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
  {shapes : ShapeContext}

/--
`ShapedLeavesAt program runtime projectionIds callee claims projected leaf shapes code`: the body
`code` of
the generated function `callee` is made of the object `cases` and the field projections of
`CountedShapedReadyAt` above leaves of `leaf`:

* a body `code` with `leaf shapes code`, at the shape context `shapes` of its position;
* a `cases` on a local of object type, lowered to an `if` or a `switch` on `lean_obj_tag`, whose
  discriminant has in `shapes` a shape that implies a shape `claimed` of which `claims` holds, over
  the object-tag layer `layer` of `program` and `runtime`, with every arm made so at its witness
  `altShapes shapes discriminant alternative`;
* a `let y := x.i` (`oproj`) at an object type, at the projection identifiers of the
  generated-main inline header, whose destination has a shape that the shape of the field `i` of
  `x` implies (`fieldShape`) and of which `projected` holds, followed by a body made so.

A body certified by `CountedShapedReadyAt` is made so above its `body` arms, at every destination
(`CountedShapedReadyAt.leaves`).
-/
inductive ShapedLeavesAt (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (callee : GeneratedCallee program runtime)
    (claims : ObjectShape → Prop) (projected : FVarId → Prop)
    (leaf : ShapeContext → Code .impure → Prop) : ShapeContext → Code .impure → Prop where
  | body {shapes : ShapeContext} {code : Code .impure} (lined : leaf shapes code) :
      ShapedLeavesAt program runtime projectionIds callee claims projected leaf shapes code
  | objectTag {shapes : ShapeContext} {typeName : Name} {resultType : Expr}
      {discriminant : FVarId} {alternatives : List (Alt .impure)} {discriminantType : Expr}
      {claimed : ObjectShape}
      (layer : ObjectTagLayer program runtime)
      (discriminantLookup : callee.directContext.localType discriminant = some discriminantType)
      (objectType : Direct.isObjectType discriminantType = true)
      (claim : claims claimed)
      (shape : ShapeImplies (shapes discriminant) (some claimed) = true)
      (armsReady :
        ∀ alternative ∈ alternatives,
          ShapedLeavesAt program runtime projectionIds callee claims projected leaf
            (altShapes shapes discriminant alternative) alternative.getCode) :
      ShapedLeavesAt program runtime projectionIds callee claims projected leaf shapes
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  | fieldProjection {shapes : ShapeContext} {declaration : LetDecl .impure} {next : Code .impure}
      {index : Nat} {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites)
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (shape :
        ShapeImplies (fieldShape (shapes objectId) index) (shapes declaration.fvarId) = true)
      (allowed : projected declaration.fvarId)
      (nextReady : ShapedLeavesAt program runtime projectionIds callee claims projected leaf shapes next) :
      ShapedLeavesAt program runtime projectionIds callee claims projected leaf shapes
        (.let declaration next)

/--
**The located simulation of the object `cases` and field projections above simulated leaves, on
the states of an invariant family.** Every body `code` made by `ShapedLeavesAt … claims projected
leaf shapes` of object `cases` and field projections above leaves of `leaf` has the framed recursive
simulation `LocatedRecursiveWith` on the source states of `invariant shapes`, under the entry
premise `WithCounts 0 good`, at every execution continuation, when every leaf has it at the shape
context of its position (`leafRuns`) and emits no join point (`leafJoins`), the family narrows to
the witness of a selected alternative (`narrow`, `AltSelected`), the field projections of the
shapes to destinations of `projected` keep it (`projection`, `LetPreserves`) and the `lean_obj_tag`
callee runs on the
discriminant of every object `cases` (`tagRuns`, `ObjectTagCalleeRuns`) for every shape `claimed`
of which `claims` holds and that the shape of the discriminant implies. The `objectTag` case is
`LocatedEntryRelation.framedObjectTagJoinlessRecursive` with `KeepsPreserveTarget.withCounts`, each
arm on the states of the family at its witness, and the `fieldProjection` case
`LocatedEntryRelation.projectionLetSimulation` through `LocatedRecursiveWith.letCall` with
`KeepsLetAssign.withCounts`. It holds for every program, every family of leaves and every family
of invariants with these laws.
-/
theorem ShapedLeavesAt.recursiveAt
    {primitives : CertiLean.Runtime.Primitives}
    {callee : GeneratedCallee program runtime} {claims : ObjectShape → Prop}
    {projected : FVarId → Prop} {leaf : ShapeContext → Code .impure → Prop}
    {invariant : ShapeContext → CertiLean.Runtime.State → Prop}
    (compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keepsPreserve : KeepsPreserveTarget good)
    (keepsLet : KeepsLetAssign good)
    (narrow :
      ∀ {shapes : ShapeContext} {discriminant : FVarId} {alternative : Alt .impure}
        {state : CertiLean.Runtime.State},
        invariant shapes state → AltSelected primitives discriminant alternative state →
          invariant (altShapes shapes discriminant alternative) state)
    (projection :
      ∀ {shapes : ShapeContext} {declaration : LetDecl .impure} {index : Nat}
        {objectId : FVarId},
        declaration.value = .oproj index objectId →
          ShapeImplies (fieldShape (shapes objectId) index) (shapes declaration.fvarId) = true →
            projected declaration.fvarId → LetPreserves (invariant shapes) primitives declaration)
    (tagRuns :
      ∀ {shapes : ShapeContext} {ids : GeneratedMain.InlineHeaderClight.Identifiers}
        {base : Runtime.Interface} {discriminant : FVarId} {claimed : ObjectShape},
        IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids → claims claimed →
          ShapeImplies (shapes discriminant) (some claimed) = true →
            ObjectTagCalleeRuns program base ids projectionIds (invariant shapes)
              [WithCounts 0 good] discriminant)
    {returnType : Expr}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (allocated :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    (leafJoins :
      ∀ {shapes : ShapeContext} {code : Code .impure}, leaf shapes code →
        Direct.emitJoinPoints callee.directContext code = .ok [])
    (leafRuns :
      ∀ {shapes : ShapeContext} {code : Code .impure}
        {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)},
        leaf shapes code → ReturnTypeReadiness.CodeReady callee.directContext returnType code →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some (invariant shapes))
            program runtime primitives projectionIds callee.directContext callee.lowered
            functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
            sourceResult
            (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
              (ResultRelationAt (WithCounts 0 good) program runtime primitives projectionIds
                executionContinuation.callContinuation targetLocals rootAllocation))
            code [] none [WithCounts 0 good])
    {shapes : ShapeContext} {code : Code .impure}
    (ready : ShapedLeavesAt program runtime projectionIds callee claims projected leaf shapes code)
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)} :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some (invariant shapes))
      program runtime primitives projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt (WithCounts 0 good) program runtime primitives projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [WithCounts 0 good] := by
  have joins :
      ∀ {shapes : ShapeContext} {code : Code .impure},
        ShapedLeavesAt program runtime projectionIds callee claims projected leaf shapes code →
          Direct.emitJoinPoints callee.directContext code = .ok [] := by
    intro _ _ ready
    induction ready with
    | body lined => exact leafJoins lined
    | objectTag => simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
    | fieldProjection _ _ _ _ _ _ _ _ nextJoins =>
        simpa only [Direct.emitJoinPoints] using nextJoins
  induction ready generalizing executionContinuation with
  | body lined => exact leafRuns lined returnsReady
  | @objectTag _ _ _ _ alternatives _ _ layer discriminantLookup objectType claim shape
      armsReady armsRecursive =>
      obtain ⟨includes, ids, slice, identifier, leanObjectType⟩ := layer
      obtain ⟨base, runtime_eq⟩ : ∃ base, runtime = IsScalarRuntimeLayer.extend base :=
        ⟨runtime, (IsScalarRuntimeLayer.extend_eq_of_includes includes).symm⟩
      subst runtime_eq
      have keepsTag : ∀ premise ∈ [WithCounts 0 good], KeepsPreserveTarget premise := by
        intro premise member
        rcases List.mem_singleton.mp member with rfl
        exact KeepsPreserveTarget.withCounts keepsPreserve 0
      exact
        LocatedEntryRelation.framedObjectTagJoinlessRecursive slice identifier leanObjectType
          compatibility
          (callee.functionNames.objectTagLocalAbsent allocated
            (GeneratedMain.InlineHeaderClight.objectTagIdentifiers ids) identifier)
          discriminantLookup objectType (tagRuns slice claim shape)
          (fun alternative member => joins (armsReady alternative member))
          (fun alternative member armContinuation armCall => by
            have arm :=
              armsRecursive alternative member (executionContinuation := armContinuation)
                (returnsReady := returnsReady.alternative member)
            rw [armCall] at arm
            exact arm.mono_invariant fun _ held => narrow held.1 held.2)
          keepsTag
  | fieldProjection projectionIds_eq certificate composites_eq valueShape objectType shape allowed
      _ nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedRecursiveWith.letCall (primitives := primitives)
          (List.mem_singleton_self _)
          (fun premise member => by
            rcases List.mem_singleton.mp member with rfl
            exact KeepsLetAssign.withCounts keepsLet 0)
          (projection valueShape shape allowed)
          (fun located _ sourceTyped sourceExecution nextSimulation =>
            LocatedEntryRelation.projectionLetSimulation certificate composites_eq
              callee.functionNames compatibility valueShape objectType located sourceTyped
              sourceExecution
              fun outcome _ _ valueStep preservation childLocated childTyped nextExecution =>
                nextSimulation outcome valueStep preservation childLocated childTyped
                  nextExecution)
          (nextRecursive (returnsReady := returnsReady.letDecl_next))

namespace CountedShapedReadyAt

/-- A body certified by `CountedShapedReadyAt … pointers cells claims shapes tails leaf` is made of
object `cases` and field projections above its `body` arms (`ShapedLeavesAt`), each certified by
`CalleeBodyReadyWith … true pointers cells tails false` with `leaf`. -/
theorem leaves
    {callee : GeneratedCallee program runtime} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {claims : ObjectShape → Prop}
    {tails : Bool} {leaf : Code .impure → Prop} {code : Code .impure}
    (ready :
      CountedShapedReadyAt certified program runtime projectionIds P primitives functions callee
        pointers cells claims shapes tails leaf code) :
    ShapedLeavesAt program runtime projectionIds callee claims (fun _ => True)
      (fun _ code =>
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          true pointers cells tails false code ∧ leaf code)
      shapes code := by
  induction ready with
  | body ready lined => exact .body ⟨ready, lined⟩
  | objectTag layer discriminantLookup objectType claim shape _ armsLeaves =>
      exact .objectTag layer discriminantLookup objectType claim shape armsLeaves
  | fieldProjection projectionIds_eq certificate composites_eq valueShape objectType shape _
      nextLeaves =>
      exact .fieldProjection projectionIds_eq certificate composites_eq valueShape objectType shape
        trivial nextLeaves


/--
**The contract simulation of a certified body with object `cases` at a claim predicate, at ground
statics and once cells, on the states of the heap-shape invariant.**

`CountedShapedReadyWith.countedRecursiveAt` at every claim predicate `claims`, every table of
statics `statics` and every table of once cells `cells`: every body `code` certified by
`CountedShapedReadyAt … statics.pointers cells claims shapes` whose `body` arms pass
`ContractLine.checkCounted excluded checked` has the same framed simulation on the source states
with `HeapInvariant shapes`, at a root frame where the statics are placed (`placed`), every cell
is filled with a value of its type (`filled`, `valueTyped`) and the calls of the names of both
tables return their values (`staticReads`, `onceReads`), when, at every shape context, the
`lean_obj_tag` callee runs on the discriminant of every object `cases` at the entry premise
`WithCounts 0 good` (`tagRuns`, `ObjectTagCalleeRuns`) for every shape `claimed` of which `claims`
holds and that the shape of the discriminant implies. It is `ShapedLeavesAt.recursiveAt` at the
heap-shape invariant (`heapInvariant_altShapes`, so `tagRuns` is used at the shape contexts of the
arms, and `heapInvariant_letPreserves_fieldProjection`) over the `body` arms of `leaves`, each run
by `CalleeBodyReadyWith.countedFramedLocatedRecursiveOn` without invariant at those tables. The calls refine under `WithCounts 0 good` together with a predicate
`within` of the caller worlds that every world of the root frame has (`withinEntry`) and that
later worlds and the assignments of local blocks keep (`withinExisting`, `withinAssign`), such as
the warm caller worlds of the frame (`RootFrame.WarmWithin`); at the trivial predicate it is
`countedRecursiveAt`. It holds for every program, every pair of tables and every such predicate.
-/
theorem countedRecursiveAtWithin
    {statics : StaticValues} {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {callee : GeneratedCallee program runtime} {claims : ObjectShape → Prop} {tails : Bool}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good)
    (keepsPreserve : KeepsPreserveTarget good)
    (keepsLet : KeepsLetAssign good)
    {within : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (refined :
      CallsRefineAt
        (fun allocation state memory =>
          WithCounts 0 good allocation state memory ∧ within allocation state memory)
        program runtime projectionIds P functions R)
    (entries :
      CallsRefineWith
        (fun name =>
          EntriesRun
            (ClightCallRunAt
              (fun allocation state memory =>
                WithCounts 0 good allocation state memory ∧ within allocation state memory)
              program runtime projectionIds) P name)
        P functions R)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext callee.lowered.function R)
    (tagRuns :
      ∀ {shapes : ShapeContext} {ids : GeneratedMain.InlineHeaderClight.Identifiers}
        {base : Runtime.Interface} {discriminant : FVarId} {claimed : ObjectShape},
        IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids → claims claimed →
          ShapeImplies (shapes discriminant) (some claimed) = true →
            ObjectTagCalleeRuns program base ids projectionIds (HeapInvariant shapes)
              [WithCounts 0 good] discriminant)
    {excluded : List Name} {checked : List (Decl .impure)}
    {code : Code .impure}
    (ready :
      CountedShapedReadyAt certified program runtime projectionIds P primitives functions callee
        statics.pointers cells claims shapes tails
        (fun leaf => ContractLine.checkCounted excluded checked leaf = true) code)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (allocated :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })}
    (placed :
      statics.PlacedAt callee.directContext program.input reserved rootAllocation rootMemory)
    (staticReads :
      ∀ entry ∈ statics.pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = statics.value entry.1)
    {value : Name → SourceValue}
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, returnType⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (withinExisting :
      ∀ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state laterState : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
          within allocation state memory → within laterAllocation laterState laterMemory)
    (withinAssign :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state laterState : CertiLean.Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃composites : CompositeEnvironment⦄
        ⦃identifier : Clight.Ident⦄ ⦃block : Block⦄ ⦃localType type : Clight.CType⦄
        ⦃offset : Offset⦄ ⦃bitfield : Bitfield⦄ ⦃value : Value⦄,
        targetLocals identifier = some (block, localType) →
          Memory.assignLocation composites type memory block offset bitfield value =
            some laterMemory →
          within allocation state memory → within allocation laterState laterMemory)
    (withinEntry :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄,
        RootFrame.Premises (some ⟨reserved, rootMemory, returnType⟩) targetLocals
            rootAllocation →
          rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          within allocation state memory)
    (restarts :
      tails = true →
        ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
          argumentArray resultId,
          SelfTailRestartWith (some ⟨reserved, rootMemory, returnType⟩)
            { primitives with call := R } projectionIds targetLocals rootAllocation
            (callee.placement.rebaseContinuation continuation) argumentArray resultId
            [WithCounts 0 good]
            (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
              (ResultRelationAt (WithCounts 0 good) program runtime
                { primitives with call := R } projectionIds continuation.callContinuation
                targetLocals rootAllocation))) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some (HeapInvariant shapes))
      program runtime { primitives with call := R } projectionIds callee.directContext
      callee.lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt (WithCounts 0 good) program runtime { primitives with call := R }
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [WithCounts 0 good] := by
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
  exact ready.leaves.recursiveAt compatibility keepsPreserve keepsLet (invariant := HeapInvariant)
    heapInvariant_altShapes
    (fun value shape _ => heapInvariant_letPreserves_fieldProjection value shape) tagRuns allocated
    (fun lined => BodyReadyWith.emitJoinPoints_eq lined.1)
    (fun {_} {_} {executionContinuation} lined leafReturns => by
      obtain ⟨ready, line⟩ := lined
      have counted :=
        CalleeBodyReadyWith.countedFramedLocatedRecursiveOn checkedProgramInput baseContext_eq
          closed keeps keepsIncrement keepsStore keepsPreserve (invariant := none)
          (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
          (within := within)
          (CallsRefineAt.on (pre := fun _ _ _ => True) refined) arrays ready line
          (entries.imp fun _ _ _ _ _ _ _ run _ => run)
          (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
          (fun dropping => nomatch dropping) leafReturns
          (staticValue := statics.value) placed staticReads (value := value) valueTyped filled
          onceReads withinExisting withinAssign withinEntry restarts
          (functionContinuation := functionContinuation)
          (executionContinuation := executionContinuation) (sourceJoins := sourceJoins)
          (sourceResult := sourceResult)
      intro valid avoids below unreserved _ _ _ _ _ located counts typed _ extension preserved
        execution
      exact counted valid avoids below unreserved located counts typed extension preserved
        execution)
    returnsReady

/-- `countedRecursiveAtWithin` at the trivial predicate of the caller worlds: the calls of the
module refine from every caller world under `WithCounts 0 good`. -/
theorem countedRecursiveAt
    {statics : StaticValues} {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {callee : GeneratedCallee program runtime} {claims : ObjectShape → Prop} {tails : Bool}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good)
    (keepsPreserve : KeepsPreserveTarget good)
    (keepsLet : KeepsLetAssign good)
    (refined : CallsRefineAt (WithCounts 0 good) program runtime projectionIds P functions R)
    (entries :
      CallsRefineWith
        (fun name =>
          EntriesRun (ClightCallRunAt (WithCounts 0 good) program runtime projectionIds) P name)
        P functions R)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext callee.lowered.function R)
    (tagRuns :
      ∀ {shapes : ShapeContext} {ids : GeneratedMain.InlineHeaderClight.Identifiers}
        {base : Runtime.Interface} {discriminant : FVarId} {claimed : ObjectShape},
        IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids → claims claimed →
          ShapeImplies (shapes discriminant) (some claimed) = true →
            ObjectTagCalleeRuns program base ids projectionIds (HeapInvariant shapes)
              [WithCounts 0 good] discriminant)
    {excluded : List Name} {checked : List (Decl .impure)}
    {code : Code .impure}
    (ready :
      CountedShapedReadyAt certified program runtime projectionIds P primitives functions callee
        statics.pointers cells claims shapes tails
        (fun leaf => ContractLine.checkCounted excluded checked leaf = true) code)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (allocated :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })}
    (placed :
      statics.PlacedAt callee.directContext program.input reserved rootAllocation rootMemory)
    (staticReads :
      ∀ entry ∈ statics.pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = statics.value entry.1)
    {value : Name → SourceValue}
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, returnType⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (restarts :
      tails = true →
        ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
          argumentArray resultId,
          SelfTailRestartWith (some ⟨reserved, rootMemory, returnType⟩)
            { primitives with call := R } projectionIds targetLocals rootAllocation
            (callee.placement.rebaseContinuation continuation) argumentArray resultId
            [WithCounts 0 good]
            (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
              (ResultRelationAt (WithCounts 0 good) program runtime
                { primitives with call := R } projectionIds continuation.callContinuation
                targetLocals rootAllocation))) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some (HeapInvariant shapes))
      program runtime { primitives with call := R } projectionIds callee.directContext
      callee.lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt (WithCounts 0 good) program runtime { primitives with call := R }
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [WithCounts 0 good] :=
  countedRecursiveAtWithin checkedProgramInput baseContext_eq closed keeps keepsIncrement keepsStore
    keepsPreserve keepsLet (within := fun _ _ _ => True) refined.and_true
    (entries.imp fun _ _ _ _ _ _ _ run =>
      run.imp fun _ ran =>
        ran.of_good (fun _ _ _ holds => holds.1) fun _ _ _ holds => ⟨holds, trivial⟩)
    arrays tagRuns ready returnsReady allocated placed staticReads valueTyped filled onceReads
    (by intros; trivial) (by intros; trivial) (by intros; trivial) restarts

end CountedShapedReadyAt

namespace CountedShapedReadyOn

/--
**The contract simulation of a certified body with object `cases` at a claim predicate, on the
states of the heap-shape invariant.** `CountedShapedReadyAt.countedRecursiveAt` with no ground
static and no once cell.
-/
theorem countedRecursiveAt
    {callee : GeneratedCallee program runtime} {claims : ObjectShape → Prop} {tails : Bool}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good)
    (keepsPreserve : KeepsPreserveTarget good)
    (keepsLet : KeepsLetAssign good)
    (refined : CallsRefineAt (WithCounts 0 good) program runtime projectionIds P functions R)
    (entries :
      CallsRefineWith
        (fun name =>
          EntriesRun (ClightCallRunAt (WithCounts 0 good) program runtime projectionIds) P name)
        P functions R)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext callee.lowered.function R)
    (tagRuns :
      ∀ {shapes : ShapeContext} {ids : GeneratedMain.InlineHeaderClight.Identifiers}
        {base : Runtime.Interface} {discriminant : FVarId} {claimed : ObjectShape},
        IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids → claims claimed →
          ShapeImplies (shapes discriminant) (some claimed) = true →
            ObjectTagCalleeRuns program base ids projectionIds (HeapInvariant shapes)
              [WithCounts 0 good] discriminant)
    {excluded : List Name} {checked : List (Decl .impure)}
    {code : Code .impure}
    (ready :
      CountedShapedReadyOn certified program runtime projectionIds P primitives functions callee
        claims shapes tails (fun leaf => ContractLine.checkCounted excluded checked leaf = true)
        code)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (allocated :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })}
    (restarts :
      tails = true →
        ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
          argumentArray resultId,
          SelfTailRestartWith (some ⟨reserved, rootMemory, returnType⟩)
            { primitives with call := R } projectionIds targetLocals rootAllocation
            (callee.placement.rebaseContinuation continuation) argumentArray resultId
            [WithCounts 0 good]
            (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
              (ResultRelationAt (WithCounts 0 good) program runtime
                { primitives with call := R } projectionIds continuation.callContinuation
                targetLocals rootAllocation))) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some (HeapInvariant shapes))
      program runtime { primitives with call := R } projectionIds callee.directContext
      callee.lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt (WithCounts 0 good) program runtime { primitives with call := R }
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [WithCounts 0 good] :=
  CountedShapedReadyAt.countedRecursiveAt checkedProgramInput baseContext_eq closed keeps
    keepsIncrement keepsStore keepsPreserve keepsLet refined entries arrays tagRuns ready
    returnsReady allocated (statics := ⟨[], fun _ => .erased⟩) (StaticValues.placed_nil _ _ _ _ _)
    (fun _ member => nomatch member) (value := fun _ => .erased) (fun _ member => nomatch member)
    (fun member => nomatch member) (fun _ member => nomatch member) restarts

end CountedShapedReadyOn

/-- **The callee runs at a constructor claim.** When the shape of `discriminant` implies a
constructor shape, the `lean_obj_tag` callee runs on it at every entry of the heap-shape invariant
under `shapes`, at every list of entry premises (`of_shape`, `HeapInvariant.discriminantShape`). -/
theorem ObjectTagCalleeRuns.of_constructorClaim {base : Runtime.Interface}
    {ids : GeneratedMain.InlineHeaderClight.Identifiers}
    {premises : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    {discriminant : FVarId} {claimed : ObjectShape}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (claim : ∃ layouts, claimed = .constructor layouts)
    (shape : ShapeImplies (shapes discriminant) (some claimed) = true) :
    ObjectTagCalleeRuns program base ids projectionIds (HeapInvariant shapes) premises
      discriminant := by
  obtain ⟨_, rfl⟩ := claim
  exact .of_shape slice (HeapInvariant.discriminantShape shape)

namespace CountedShapedReadyWith

/--
**The contract simulation of a certified body with object `cases`, on the states of the
heap-shape invariant.**

`CountedShapedReadyWith.countedRecursive` under the entry premise `WithCounts 0 good` of the
contract line: every body `code` certified by `CountedShapedReadyWith` at the shapes `shapes`
whose `body` arms pass `ContractLine.checkCounted excluded checked` has a framed simulation (at
the root frame of `reserved`, `rootMemory` and `returnType`) on the source states with
`HeapInvariant shapes`, from every located entry with `WithCounts 0 good`, to every source result,
whose result relation is `ResultRelationAt (WithCounts 0 good)` framed at `returnType`, for every
`good` with the laws of the tie (`TieKeeps`), of an increment (`KeepsIncrementZero`), of a scalar
store (`KeepsReplaceStore`), of target activity that keeps every block (`KeepsPreserveTarget`)
and of a `let` run as a call followed by the assignment of a local block (`KeepsLetAssign`),
whose typed calls refine under `WithCounts 0 good`, also from the arguments that the C functions
take (`entries`), when, if `tails = true`, every self tail call restarts at `_start` at every
continuation under `WithCounts 0 good` (`restarts`, `SelfTailRestartWith`). It is
`CountedShapedReadyOn.countedRecursiveAt` at the constructor claims, where the callee runs on
every discriminant (`ObjectTagCalleeRuns.of_constructorClaim`). It holds for every program.
-/
theorem countedRecursiveAt
    {callee : GeneratedCallee program runtime} {tails : Bool}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good)
    (keepsPreserve : KeepsPreserveTarget good)
    (keepsLet : KeepsLetAssign good)
    (refined : CallsRefineAt (WithCounts 0 good) program runtime projectionIds P functions R)
    (entries :
      CallsRefineWith
        (fun name =>
          EntriesRun (ClightCallRunAt (WithCounts 0 good) program runtime projectionIds) P name)
        P functions R)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext callee.lowered.function R)
    {excluded : List Name} {checked : List (Decl .impure)}
    {code : Code .impure}
    (ready :
      CountedShapedReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails (fun leaf => ContractLine.checkCounted excluded checked leaf = true) code)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (allocated :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })}
    (restarts :
      tails = true →
        ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
          argumentArray resultId,
          SelfTailRestartWith (some ⟨reserved, rootMemory, returnType⟩)
            { primitives with call := R } projectionIds targetLocals rootAllocation
            (callee.placement.rebaseContinuation continuation) argumentArray resultId
            [WithCounts 0 good]
            (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
              (ResultRelationAt (WithCounts 0 good) program runtime
                { primitives with call := R } projectionIds continuation.callContinuation
                targetLocals rootAllocation))) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some (HeapInvariant shapes))
      program runtime { primitives with call := R } projectionIds callee.directContext
      callee.lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt (WithCounts 0 good) program runtime { primitives with call := R }
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [WithCounts 0 good] :=
  CountedShapedReadyOn.countedRecursiveAt checkedProgramInput baseContext_eq closed keeps
    keepsIncrement keepsStore keepsPreserve keepsLet refined entries arrays
    (fun slice claim shape => .of_constructorClaim slice claim shape) ready returnsReady allocated
    restarts

end CountedShapedReadyWith

open CertiLean.CompCert.V318.Concrete.Laws

/-- A returned source result is related by `ResultRelationAt good` to a Clight state exactly when
the state is `returning` at the return continuation, in a final world that extends the root world,
relates the returned state, has `good` there and relates the returned value. -/
theorem ResultRelationAt.returned_iff
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {returnContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {value : CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State}
    {targetState : ClightSemantics.State (clightModel program runtime)} :
    ResultRelationAt good program runtime primitives projectionIds returnContinuation targetLocals
        rootAllocation (.returned value state) targetState ↔
      ∃ targetValue finalMemory,
        targetState = .returning targetValue returnContinuation finalMemory ∧
          ∃ finalAllocation, rootAllocation.Extends finalAllocation ∧
            AllocationStateRelation projectionIds (LocalBlock targetLocals) finalAllocation state
              finalMemory ∧
            good finalAllocation state finalMemory ∧
            finalAllocation.ValueRelation value targetValue := by
  constructor
  · rintro ⟨related, returned⟩
    obtain ⟨targetValue, finalMemory, rfl, -⟩ := ResultRelation.exists_returning related
    obtain ⟨finalAllocation, extension, finalRelation, valueRelated, holds⟩ :=
      returned _ _ _ _ _ rfl rfl
    exact ⟨targetValue, finalMemory, rfl, finalAllocation, extension, finalRelation, holds,
      valueRelated⟩
  · rintro ⟨targetValue, finalMemory, rfl, finalAllocation, extension, finalRelation, holds,
      valueRelated⟩
    exact ⟨ResultRelation.returned extension finalRelation valueRelated,
      fun _ _ _ _ _ returned returning => by
        cases returned
        cases returning
        exact ⟨finalAllocation, extension, finalRelation, valueRelated, holds⟩⟩

/--
`ShapedCallRefinesAt good program runtime projectionIds primitives shapes function declaration
code`: for every list of arguments `arguments` with the generated types of the parameters of
`declaration` and the parameter shapes `shapes` claims, in the heap of a source state `state`,
every binding `entryState` of the parameters to `arguments` in the
frame `Source.Model.enter state` and every run of `code` from `entryState` to `result` in
`bodyState`, both in the model of the closed calls of `[declaration]` over `primitives`, give a
`ClightCallRunAt good` of `function` from `state` to `Source.Model.leave state bodyState` with
`result`, which has the generated type of `declaration.type`: from every caller world and memory
with `good`, to a final world and memory with `good`.
-/
def ShapedCallRefinesAt
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : CertiLean.Runtime.Primitives) (shapes : ShapeContext)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (arguments : List CertiLean.Runtime.Value)
    (state entryState bodyState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value),
    ParametersTyped declaration.params.toList arguments →
    ParametersShaped shapes state.heap declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model (primitives.closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (primitives.closeCalls [declaration])) JoinEnv.empty
        entryState code (.returned result bodyState) →
    ClightCallRunAt good program runtime projectionIds function
      (GeneratedValueType · declaration.type) arguments state (Source.Model.leave state bodyState)
      result

/--
**The contract claim of a counted self tail recursive body with object `cases` at a claim
predicate, at a call table (compiler IR → C refinement).** `SelfTailCallee.countedShapedCallRefinesAt` at
every claim predicate `claims`: a body certified by `CountedShapedReadyOn … claims true` has the
same contract claim when the `lean_obj_tag` callee runs on the discriminant of every object
`cases` at the entry premise `WithCounts 0 good` (`tagRuns`, `ObjectTagCalleeRuns`) for every
shape `claimed` of which `claims` holds and that the shape of the discriminant implies, at every
shape context (the arms of an object `cases` run at the witnesses of their alternatives).

Every closed call is in `f.StartRunsAt … (WithCounts 0 good)` at every root frame of the
declaration's type (`startRunsAt_of_closedCall` at `KeepsJump.withCounts` and `ResultRelationAt`,
by `ResultRelationAt.returned_iff`): the body is `CountedShapedReadyOn.countedRecursiveAt` at
`tagRuns`, whose self tail calls restart by `restartAt_of_shapedCalls` at the calls of the
induction. The top call is `ClightCallRunAt.of_locatedRecursiveOn_warm` at the same body under
the shaped closed calls, whose entry premise holds after the binding of the parameters
(`KeepsJump.withCounts`). It holds for every program.
-/
theorem SelfTailCallee.countedShapedOnCallRefinesAt (f : SelfTailCallee program runtime)
    {claims : ObjectShape → Prop}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : f.callee.baseContext = resolved.context runtimeBoundary)
    {signature : ShapeSignature}
    (literal : CertiLean.Runtime.LiteralRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))
      RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
    (primitiveShaped : CallsShaped [f.callee.declaration] signature
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call)
    (primitiveCalls : ∀ arguments state finalState result,
      ¬ (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
        f.callee.declaration.name arguments state finalState result)
    (module : ModuleShaped [f.callee.declaration] signature)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good) (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good) (keepsPreserve : KeepsPreserveTarget good)
    (keepsLet : KeepsLetAssign good) (jumps : KeepsJump good)
    (leaves :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄ (outer : CertiLean.Runtime.State),
        good allocation state memory → good allocation (Source.Model.leave outer state) memory)
    (refined :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
            [f.callee.declaration]
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
          CallsRefineAt (WithCounts 0 good) program runtime projectionIds [f.callee.declaration]
            functions R)
    (unmapped : functions f.callee.declaration.name = none)
    (tagRuns :
      ∀ {shapes : ShapeContext} {ids : GeneratedMain.InlineHeaderClight.Identifiers}
        {base : Runtime.Interface} {discriminant : FVarId} {claimed : ObjectShape},
        IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids → claims claimed →
          ShapeImplies (shapes discriminant) (some claimed) = true →
            ObjectTagCalleeRuns program base ids projectionIds (HeapInvariant shapes)
              [WithCounts 0 good] discriminant)
    {excluded : List Name} {checked : List (Decl .impure)}
    (ready :
      CountedShapedReadyOn certified program runtime projectionIds [f.callee.declaration]
        (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])) functions
        f.callee claims (signature.locals f.callee.declaration.name) true
        (fun leaf => ContractLine.checkCounted excluded checked leaf = true) f.callee.code) :
    ShapedCallRefinesAt (WithCounts 0 good) program runtime projectionIds primitives
      (signature.locals f.callee.declaration.name) f.callee.lowered.function f.callee.declaration
      f.callee.code := by
  have knot :=
    f.startRunsAt_of_closedCall literal boxing primitiveShaped primitiveCalls module
      (KeepsJump.up (KeepsJump.withCounts jumps 0)) (frameType := f.callee.declaration.type)
      (relation := fun R continuation targetLocals rootAllocation =>
        ResultRelationAt (WithCounts 0 good) program runtime
          { primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]) with
            call := shapedCalls [f.callee.declaration] signature R }
          projectionIds continuation targetLocals rootAllocation)
      (fun related => ResultRelationAt.returned_iff.mp related)
      fun R closedR reserved rootMemory runs _ _ _ _ _ allocated =>
        ready.countedRecursiveAt checkedProgramInput baseContext_eq
          (fun _ _ _ _ _ call => Source.Model.closedCall_withArrayCalls (closedR _ _ _ _ _ call.1))
          keeps keepsIncrement keepsStore keepsPreserve keepsLet
          (refined _ fun _ _ _ _ _ call => closedR _ _ _ _ _ call.1)
          (CallsRefineWith.entries_of_unmapped
            (run := ClightCallRunAt (WithCounts 0 good) program runtime projectionIds)
            (fun _ member => by rw [List.mem_singleton.1 member]; exact unmapped)
            (refined _ fun _ _ _ _ _ call => closedR _ _ _ _ _ call.1))
          (TableCallsRefineAt.of_closedCall (fun _ _ _ _ _ => id)
            fun _ _ _ _ _ call => closedR _ _ _ _ _ call.1)
          tagRuns f.callee.returnTypesReady allocated
          (fun _ _ argumentArray resultId =>
            f.restartAt_of_shapedCalls (KeepsJump.up (KeepsJump.withCounts jumps 0))
              (fun _ _ _ held => held _ List.mem_cons_self) runs
              (fun extension related holds valueRelated =>
                ResultRelationAt.returned_iff.mpr
                  ⟨_, _, rfl, _, extension, related, holds, valueRelated⟩)
              argumentArray resultId)
  intro arguments state entryState bodyState result typedArguments shaped bound execution
  refine ClightCallRunAt.of_heapBelowNext fun below => ?_
  have restricted :=
    HeapInvariant.exec_shapedCalls
      (primitives := primitives.closeCalls [f.callee.declaration])
      (result := signature.result f.callee.declaration.name) literal ⟨boxing.box, boxing.unbox⟩
      (closedCall_callsShaped literal boxing primitiveShaped module) execution
      (module _ (List.mem_singleton.mpr rfl) _ f.callee.value)
      (HeapInvariant.bindParams_enter shaped below bound)
  have boundHeap := (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds reservedValid related casted
  exact ClightCallRunAt.of_locatedRecursiveOn_warm f.callee
    (primitives :=
      { primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]) with
        call := shapedCalls [f.callee.declaration] signature
          (primitives.closeCalls [f.callee.declaration]).call })
    (good := WithCounts 0 good) (pre := WithCounts 0 good) (premise := WithCounts 0 good)
    (warm := fun _ _ _ => True)
    (invariant := some (HeapInvariant (signature.locals f.callee.declaration.name)))
    (fun reserved _ rootMemory _ _ _ allocated _ _ =>
      ready.countedRecursiveAt checkedProgramInput baseContext_eq
        (fun _ _ _ _ _ call => Source.Model.closedCall_withArrayCalls call.1)
        keeps keepsIncrement keepsStore keepsPreserve keepsLet
        (refined _ fun _ _ _ _ _ call => call.1)
        (CallsRefineWith.entries_of_unmapped
          (run := ClightCallRunAt (WithCounts 0 good) program runtime projectionIds)
          (fun _ member => by rw [List.mem_singleton.1 member]; exact unmapped)
          (refined _ fun _ _ _ _ _ call => call.1))
        (TableCallsRefineAt.of_closedCall (fun _ _ _ _ _ => id) fun _ _ _ _ _ call => call.1)
        tagRuns f.callee.returnTypesReady allocated
        (fun _ _ argumentArray resultId =>
          f.restartAt_of_shapedCalls (KeepsJump.up (KeepsJump.withCounts jumps 0))
            (fun _ _ _ held => held _ List.mem_cons_self)
            (fun _ _ _ _ _ call => knot _ _ _ _ _ call reserved rootMemory)
            (fun extension related holds valueRelated =>
              ResultRelationAt.returned_iff.mpr
                ⟨_, _, rfl, _, extension, related, holds, valueRelated⟩)
            argumentArray resultId))
    ((Source.bindParams_withCall
        (rt := CertiLean.Runtime.model
          (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
        (shapedCalls [f.callee.declaration] signature
          (primitives.closeCalls [f.callee.declaration]).call) _ _ _).trans
      ((Source.bindParams_withCall
        (rt := CertiLean.Runtime.model
          (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
        (primitives.closeCalls [f.callee.declaration]).call _ _ _).symm.trans bound))
    (SourceStateTyped.of_bindParams f.callee.parameterTypes typedArguments
      (SourceStateTyped.enter _ _) bound)
    (fun _ _ _ _ _ => HeapInvariant.bindParams_enter shaped below bound)
    (fun _ _ _ _ _ entryRelation both extension preserved =>
      KeepsJump.withCounts jumps 0 entryRelation boundHeap extension
        (fun _ _ found => preserved.agrees _ (entryRelation.heapBlockValid found)) both)
    restricted (fun _ _ both => ⟨both.1, leaves state both.2⟩) reserved allocation memory
    argumentValues caller callerLocals callerTemps continuation temporary relation holds
    reservedValid trivial
    (related.nonvoid (bindParams_length_eq_of_some bound) f.callee.parameters_length casted) casted

/--
**The contract claim of a counted self tail recursive body with object `cases`, at a call table
(compiler IR → C refinement).** A body of the generated function of `f` certified by
`CountedShapedReadyWith … true` (its `body` arms may make self tail calls) for the module
`[f.callee.declaration]` over `primitives` with the partial applications at its arity and the
function map `functions` of its call table, whose `body` arms pass
`ContractLine.checkCounted excluded checked`, at the parameter shapes of the declaration under
`signature` (`ready`), in a module whose bodies pass the shape check (`module`), whose primitives
preserve the shapes (`primitiveShaped`, `literal`, `boxing`) and do not call the declaration's name
(`primitiveCalls`), refines in the model of its closed calls from every caller world and memory
with `WithCounts 0 good` (`ShapedCallRefinesAt`), for every `good` with the laws of the contract
line (`keeps`, `keepsIncrement`, `keepsStore`, `keepsPreserve`, `keepsLet`), that survives the
assignments of a self tail call (`jumps`, `KeepsJump`) and does not read the frame's locals
(`leaves`), when the closed calls of every call relation refine under `WithCounts 0 good`
(`refined`) and the map does not map the declaration (`unmapped`).

It is `SelfTailCallee.countedShapedOnCallRefinesAt` at the constructor claims, where the callee
runs on every discriminant (`ObjectTagCalleeRuns.of_constructorClaim`). It holds for every program.
-/
theorem SelfTailCallee.countedShapedCallRefinesAt (f : SelfTailCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : f.callee.baseContext = resolved.context runtimeBoundary)
    {signature : ShapeSignature}
    (literal : CertiLean.Runtime.LiteralRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))
      RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
    (primitiveShaped : CallsShaped [f.callee.declaration] signature
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call)
    (primitiveCalls : ∀ arguments state finalState result,
      ¬ (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
        f.callee.declaration.name arguments state finalState result)
    (module : ModuleShaped [f.callee.declaration] signature)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good) (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good) (keepsPreserve : KeepsPreserveTarget good)
    (keepsLet : KeepsLetAssign good) (jumps : KeepsJump good)
    (leaves :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄ (outer : CertiLean.Runtime.State),
        good allocation state memory → good allocation (Source.Model.leave outer state) memory)
    (refined :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
            [f.callee.declaration]
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
          CallsRefineAt (WithCounts 0 good) program runtime projectionIds [f.callee.declaration]
            functions R)
    (unmapped : functions f.callee.declaration.name = none)
    {excluded : List Name} {checked : List (Decl .impure)}
    (ready :
      CountedShapedReadyWith certified program runtime projectionIds [f.callee.declaration]
        (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])) functions
        f.callee (signature.locals f.callee.declaration.name) true
        (fun leaf => ContractLine.checkCounted excluded checked leaf = true) f.callee.code) :
    ShapedCallRefinesAt (WithCounts 0 good) program runtime projectionIds primitives
      (signature.locals f.callee.declaration.name) f.callee.lowered.function f.callee.declaration
      f.callee.code :=
  f.countedShapedOnCallRefinesAt checkedProgramInput baseContext_eq literal boxing primitiveShaped
    primitiveCalls module keeps keepsIncrement keepsStore keepsPreserve keepsLet jumps leaves
    refined unmapped (fun slice claim shape => .of_constructorClaim slice claim shape) ready

/--
**The contract claim of a counted self tail recursive body with object `cases`, at the tie of a
framed ghost (compiler IR → C refinement).** `SelfTailCallee.countedShapedCallRefinesAt` at
`good := MpzTied ghost entry` for a framed ghost `ghost` and every entry world `entry`, with the
laws of the tie (`MpzGhost.Framed.keeps`, `keepsIncrementZero`, `keepsReplaceStore`,
`keepsPreserveTarget`, `keepsLetAssign`, `keepsJump`), which reads only the heap, and the empty
call table, whose function map maps no name (`CallsRefineAt.of_eq_none`).
-/
theorem SelfTailCallee.countedShapedCallRefinesAt_mpzTied (f : SelfTailCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : f.callee.baseContext = resolved.context runtimeBoundary)
    {signature : ShapeSignature}
    (literal : CertiLean.Runtime.LiteralRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))
      RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
    (primitiveShaped : CallsShaped [f.callee.declaration] signature
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call)
    (primitiveCalls : ∀ arguments state finalState result,
      ¬ (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
        f.callee.declaration.name arguments state finalState result)
    (module : ModuleShaped [f.callee.declaration] signature)
    {ghost : MpzGhost} (framed : ghost.Framed) (entry : BlockAllocation)
    {excluded : List Name} {checked : List (Decl .impure)}
    (ready :
      CountedShapedReadyWith certified program runtime projectionIds [f.callee.declaration]
        (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])) (fun _ => none)
        f.callee (signature.locals f.callee.declaration.name) true
        (fun leaf => ContractLine.checkCounted excluded checked leaf = true) f.callee.code) :
    ShapedCallRefinesAt (WithCounts 0 (MpzTied ghost entry)) program runtime projectionIds
      primitives (signature.locals f.callee.declaration.name) f.callee.lowered.function
      f.callee.declaration f.callee.code :=
  f.countedShapedCallRefinesAt checkedProgramInput baseContext_eq literal boxing primitiveShaped
    primitiveCalls module (framed.keeps projectionIds entry) (framed.keepsIncrementZero entry)
    (framed.keepsReplaceStore entry) (framed.keepsPreserveTarget entry)
    (framed.keepsLetAssign entry) (framed.keepsJump entry) (fun _ _ _ _ tied => tied)
    (fun _ _ => CallsRefineAt.of_eq_none fun _ _ _ _ _ _ => rfl) rfl ready

end ContractShaped

end CertiLean.CompCert.V318.Concrete.Runtime
