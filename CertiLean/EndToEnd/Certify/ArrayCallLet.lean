/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Certify.ArrayCall
public import CertiLean.Simulation.Concrete.Call.Let
public import CertiLean.Simulation.Contract.Route

/-!
# The `let` of an `Array` extern call

`LocatedRecursiveWith.arrayCallLet` is `presentCallLetAt_of_lowering` at the operations of the
`Array` table, whose callees run on the arguments after the erased ones (`callee_calls`).
`ArrayTieAt.keeps`: the array tie at every count has the laws of `TieKeeps`, so the framed
simulation of a certified body holds at it (`CalleeBodyReadyWith.framedLocatedRecursive_at`), alone
or beside another tie (`TieKeeps.and`), or under a premise (`TieKeeps.imp`); `RouteTieAt.keeps`: so
has the tie of the array route at every count, the array tie beside the string and thunk ties
under their premise, and `RouteTie.keeps` is it at the count of each header.
`RouteTie.arrayCallsRefineAt`: in every program whose definitions at the identifier of the C name
of each operation are its callee, the calls of the table refine under the tie of the array route
at `StringsDefined program` (`TableCallsRefineAt`), the premise of the framed simulation on the
`arrayCall` lines of a certified body: a call of an operation on strings has a definition at its
C name, so the string tie holds where a call reads it, and a program that defines no operation on
strings needs the array tie alone (`RouteTie.of_not`); `CountedTie.arrayCallsRefineAt`: so do they
under the tie beside the counts under a premise `counts` (`CountedTie`), and
`RouteTie.arrayCallsRefineAt` is its instance at `counts := False`. `TableCallsRefineAt.of_runs`
at the callees of the table (`callee`, whose types are `callee_typed`): the calls of the table
refine at every invariant at which the callee of each operation that the program defines runs;
`CountedTie.arrayCallsRefineAt` is its instance at `callee_callRunAt`, and
`TableCallsRefineAt.of_kept` its instance at `keptCallee_callRunAt`: in a program that defines only
the reads of the table (`keptOp`), the calls refine at every invariant that gives the array tie
and, under `StringsDefined`, the string tie. `GatedRouteTie.bodiesRefineAt`: in
such a program the bodies of a module of ready callees refine under that tie at the primitives with
the `Array` calls (`ReadyCallee.bodiesRefineAt_withArrayCalls`).

The thunk tie has a premise of its own: `GatedRouteTieAt.keeps`, `GatedRouteTie.keeps`,
`GatedCountedTie.arrayCallsRefineAt`, `GatedRouteTie.arrayCallsRefineAt` and
`GatedRouteTie.bodiesRefineAt` hold at every premise `thunks` that holds in a program that defines
`lean_thunk_get_own` (`ThunksDefined`). At `thunks := ThunksDefined program` a program that defines
operations on strings but not `lean_thunk_get_own` needs no thunk tie of its callers. The ties
with the thunk tie under `strings` (`RouteTie`, `CountedTie`) are the instances at `thunks := True`
(`RouteTie.eq_gated`, `CountedTie.eq_gated`), and the bodies refine under `RouteTie (StringsDefined
program)` by `GatedRouteTie.bodiesRefineAt` at `thunks := StringsDefined program`
(`GatedRouteTie.self_eq`, `ThunksDefined.strings`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The array tie at every count (`ArrayTieAt count`, the array tie `ArrayTie` at the count of
each header) has the laws of `TieKeeps`: `ArrayTieAt.preserveTarget`, `ArrayTieAt.write`,
`ArrayTieAt.freeList`, `ArrayTieAt.heap` and `ArrayTieAt.allocateConstructor`. -/
theorem _root_.CertiLean.Tactic.Certify.ArrayCall.ArrayTieAt.keeps [ObjectReading]
    {count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount}
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    TieKeeps projectionIds (CertiLean.Tactic.Certify.ArrayCall.ArrayTieAt count) where
  preserve := fun _ _ _ _ _ _ tie relation extension preserved =>
    tie.preserveTarget relation preserved extension
  write := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tie laterRelation lookup assignment =>
    tie.write laterRelation lookup assignment
  freeList := fun _ _ _ _ _ _ tie relation freedReserved freedEquation =>
    tie.freeList relation freedReserved freedEquation
  heap := fun _ _ _ _ tie same => tie.heap same
  allocateConstructor := fun _ _ _ _ _ _ _ _ _ _ tie relation extension agrees =>
    tie.allocateConstructor relation extension fun _ _ found => (agrees found).agrees _ rfl

/-- A predicate with the laws of `TieKeeps` keeps them under every premise `premise`. -/
theorem TieKeeps.imp {projectionIds : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop} (premise : Prop)
    (keeps : TieKeeps projectionIds good) :
    TieKeeps projectionIds fun allocation state memory =>
      premise → good allocation state memory where
  preserve := fun _ _ _ _ _ _ tie relation extension preserved holds =>
    keeps.preserve (tie holds) relation extension preserved
  write := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tie laterRelation lookup assignment holds =>
    keeps.write (tie holds) laterRelation lookup assignment
  freeList := fun _ _ _ _ _ _ tie relation freedReserved freedEquation holds =>
    keeps.freeList (tie holds) relation freedReserved freedEquation
  heap := fun _ _ _ _ tie same holds => keeps.heap (tie holds) same
  allocateConstructor := fun _ _ _ _ _ _ _ _ _ _ tie relation extension agrees holds =>
    keeps.allocateConstructor (tie holds) relation extension agrees

/-- The tie of the array route at every count (`GatedRouteTieAt count`) has the laws of `TieKeeps`
at every premises `strings` and `thunks`: those of the array tie at `count`, of the string tie
under `strings` and of the thunk tie under `strings` and `thunks` together (`TieKeeps.and`,
`TieKeeps.imp`). -/
theorem _root_.CertiLean.Tactic.Certify.ArrayCall.GatedRouteTieAt.keeps [ObjectReading]
    {count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount} (strings thunks : Prop)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    TieKeeps projectionIds
      (CertiLean.Tactic.Certify.ArrayCall.GatedRouteTieAt count strings thunks) :=
  (CertiLean.Tactic.Certify.ArrayCall.ArrayTieAt.keeps projectionIds).and
    (((CertiLean.Tactic.Certify.StringCall.StringTie.keeps projectionIds).and
      ((CertiLean.Tactic.Certify.ThunkCall.ThunkTie.keeps projectionIds).imp thunks)).imp strings)

/-- The tie of the array route has the laws of `TieKeeps` at every premises `strings` and `thunks`
(`GatedRouteTieAt.keeps` at the count of each header). -/
theorem _root_.CertiLean.Tactic.Certify.ArrayCall.GatedRouteTie.keeps [ObjectReading]
    (strings thunks : Prop)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    TieKeeps projectionIds (CertiLean.Tactic.Certify.ArrayCall.GatedRouteTie strings thunks) :=
  CertiLean.Tactic.Certify.ArrayCall.GatedRouteTieAt.keeps strings thunks projectionIds

/-- The tie of the array route at every count (`RouteTieAt count`) has the laws of `TieKeeps` at
every premise `strings`: `GatedRouteTieAt.keeps` at `thunks := True` (`RouteTieAt.eq_gated`). -/
theorem _root_.CertiLean.Tactic.Certify.ArrayCall.RouteTieAt.keeps [ObjectReading]
    {count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount} (strings : Prop)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    TieKeeps projectionIds (CertiLean.Tactic.Certify.ArrayCall.RouteTieAt count strings) := by
  rw [CertiLean.Tactic.Certify.ArrayCall.RouteTieAt.eq_gated]
  exact CertiLean.Tactic.Certify.ArrayCall.GatedRouteTieAt.keeps strings True projectionIds

/-- The tie of the array route has the laws of `TieKeeps` at every premise `strings`
(`RouteTieAt.keeps` at the count of each header). -/
theorem _root_.CertiLean.Tactic.Certify.ArrayCall.RouteTie.keeps [ObjectReading] (strings : Prop)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    TieKeeps projectionIds (CertiLean.Tactic.Certify.ArrayCall.RouteTie strings) :=
  CertiLean.Tactic.Certify.ArrayCall.RouteTieAt.keeps strings projectionIds

open CertiLean.Tactic.Certify.ArrayCall in
/-- **The `let` of an operation of the `Array`
table at the source model with the `Array` calls, under the tie of the array route** at every
premise `strings` that holds at the operations on strings (`used`), for an operation that is no
owned read (`notOwned`). -/
theorem LocatedRecursiveWith.arrayCallLet [ObjectReading]
    {frame : Option RootFrame} {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model CertiLean.Source.Model.prims.withArrayCalls)}
    {resultRelation :
      ExecResult (Runtime.model CertiLean.Source.Model.prims.withArrayCalls) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot} {P : List (Decl .impure)}
    {strings : Prop} (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    {declaration : LetDecl .impure} {next : Code .impure} (op : CertiLean.Source.Model.ArrayOp)
    (used : stringOp op = true → strings) (notOwned : ownedOp op = false)
    (call : ErasedExternCallLet program directContext lowered.function declaration)
    (named : call.name = op.name) (fundef_eq : call.fundef = callee op)
    (types_eq : call.parameterTypes = calleeParameters op)
    (present : ∀ ⦃values state finalState result⦄,
      CertiLean.Source.Model.prims.withArrayCalls.call call.name values state finalState result →
        presentEntries DroppedParameter call.parameters values = presentBy op.dropped values)
    (outside : ∀ d ∈ P, d.name ≠ op.name)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    (argumentsSetup :
      CallArgumentsSetups CertiLean.Source.Model.prims.withArrayCalls program runtime
        projectionIds directContext targetLocals
        (presentEntries DroppedParameter call.parameters call.arguments.toList)
        call.parameterTypes)
    (resultTyped :
      ∀ arguments state finalState result,
        CertiLean.Source.Model.prims.withArrayCalls.call call.name arguments state finalState
          result → GeneratedValueType result declaration.type)
    (preserves : LetPreservesWith invariant CertiLean.Source.Model.prims.withArrayCalls
      declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime
        CertiLean.Source.Model.prims.withArrayCalls projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next clightTail root [RouteTie strings]) :
    LocatedRecursiveWith frame invariant program runtime
      CertiLean.Source.Model.prims.withArrayCalls projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.let declaration next) clightTail root [RouteTie strings] := by
  refine LocatedRecursiveWith.presentCallLetAt_of_lowering (pre := RouteTie strings)
    (post := RouteTie strings)
    (fun _ _ _ _ _ relation _ _ extension _ preserved tie =>
      (RouteTie.keeps strings projectionIds).preserve tie relation.runtime extension preserved)
    (fun _ _ _ _ _ _ _ outcome _ _ tie => RouteTie.write_of_assign outcome tie)
    call.toPresentLetTarget ?_ notTail
    (fun d member same => absurd (same.trans named) (outside d member)) argumentsSetup
    (fun destination _ _ _ emission _ lowering fresh =>
      call.callLowering destination emission lowering fresh)
    (fun arguments state finalState result step _ =>
      resultTyped arguments state finalState result step)
    preserves nextRecursive
  intro values state finalState result _ typed
  obtain ⟨-, step⟩ := typed
  have run := callee_calls (counts := False) (thunks := True) includes op used (fun _ => trivial)
    (fun owned => absurd (notOwned.symm.trans owned) Bool.false_ne_true)
    (program := program) (projectionIds := projectionIds)
    (resultTyped := ModuleResultTyped P call.name)
    (named ▸ step)
    (fun ⟨d, member, same⟩ => absurd (same.trans named) (outside d member))
  rw [present step]
  rw [← fundef_eq, ← types_eq, GatedCountedTie.of_false, ← RouteTie.eq_gated] at run
  exact run

open CertiLean.Tactic.Certify.ArrayCall in
/-- The type of the callee of every operation of the `Array` table (`callee op`) is a function of
the parameter types `calleeParameters op`. -/
theorem _root_.CertiLean.Tactic.Certify.ArrayCall.callee_typed
    (op : CertiLean.Source.Model.ArrayOp) :
    ∃ result convention, ClightSemantics.fundefType (callee op) =
      .function (calleeParameters op) result convention := by
  cases op <;> exact ⟨_, _, rfl⟩

open CertiLean.Tactic.Certify.ArrayCall in
/-- **The calls of the `Array` table refine under the tie of the array route and the counts.** In
every program whose definitions at the identifier of the C name of an operation `op` of the table
are `callee op` (`defines`), at every runtime that includes the contracts of `arrayEntries`, the
calls of the table refine under `GatedCountedTie counts (StringsDefined program) thunks` at every
premises `counts` and `thunks` (`TableCallsRefineAt`) at every primitives `primitives` and every
call relation within the closed calls of `P` over `primitives` with the `Array` calls
(`TableCallsRefineAt.of_runs` at `callee_callRunAt`): the premise of the string tie holds at the
call of an operation on strings, whose definition is in the program (`StringsDefined`), the premise
`thunks` at the call of `Thunk.get`, whose definition is in the program (`ThunksDefined`,
`thunked`), and the premise `counts` at the call of an owned read, whose definition is in the
program (`OwnedDefined`, `owned`). At `thunks := ThunksDefined program` the thunk tie is a premise
only in a program that defines `lean_thunk_get_own`. -/
theorem _root_.CertiLean.Tactic.Certify.ArrayCall.GatedCountedTie.arrayCallsRefineAt
    [ObjectReading]
    {counts thunks : Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {directContext : Direct.Context} {caller : Clight.Function} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {R : Source.CallRel (Runtime.model primitives)}
    (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (defines :
      ∀ (op : CertiLean.Source.Model.ArrayOp) (identifier : Clight.Ident)
        (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions → fundef = callee op)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.withArrayCalls.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    (owned : OwnedDefined program → counts) (thunked : ThunksDefined program → thunks) :
    TableCallsRefineAt Source.Model.ArrayOp.table
      (GatedCountedTie counts (StringsDefined program) thunks)
      program runtime projectionIds P primitives directContext caller R :=
  TableCallsRefineAt.of_runs (q := primitives) callee calleeParameters callee_typed
    (fun _ _ _ _ _ step => Source.Model.ArrayOp.Step.reads step) (fun _ _ _ _ _ => id) defines
    closed fun op identifier fundef named member =>
      callee_callRunAt (counts := counts) (strings := StringsDefined program) includes op
        (fun string => ⟨op, string, identifier, fundef, named, member⟩)
        (fun same => thunked (by subst same; exact ⟨identifier, fundef, named, member⟩))
        (fun isOwned => owned ⟨op, isOwned, identifier, fundef, named, member⟩)

open CertiLean.Tactic.Certify.ArrayCall in
/-- **The calls of the `Array` table refine under the tie of the array route and the counts**,
with the thunk tie under `StringsDefined program`: `GatedCountedTie.arrayCallsRefineAt` at
`thunks := True` (`CountedTie.eq_gated`). -/
theorem _root_.CertiLean.Tactic.Certify.ArrayCall.CountedTie.arrayCallsRefineAt [ObjectReading]
    {counts : Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {directContext : Direct.Context} {caller : Clight.Function} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {R : Source.CallRel (Runtime.model primitives)}
    (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (defines :
      ∀ (op : CertiLean.Source.Model.ArrayOp) (identifier : Clight.Ident)
        (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions → fundef = callee op)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.withArrayCalls.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    (owned : OwnedDefined program → counts) :
    TableCallsRefineAt Source.Model.ArrayOp.table (CountedTie counts (StringsDefined program))
      program runtime projectionIds P primitives directContext caller R := by
  rw [CountedTie.eq_gated]
  exact GatedCountedTie.arrayCallsRefineAt includes defines closed owned fun _ => trivial

open CertiLean.Tactic.Certify.ArrayCall in
/-- **The calls of the `Array` table refine under the tie of the array route**
(`GatedCountedTie.arrayCallsRefineAt` at `counts := False`, `GatedCountedTie.of_false`) in a
program that defines no owned read (`notOwned`), at every premise `thunks` that holds in a program
that defines `lean_thunk_get_own` (`thunked`). -/
theorem _root_.CertiLean.Tactic.Certify.ArrayCall.GatedRouteTie.arrayCallsRefineAt [ObjectReading]
    {thunks : Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {directContext : Direct.Context} {caller : Clight.Function} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {R : Source.CallRel (Runtime.model primitives)}
    (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (defines :
      ∀ (op : CertiLean.Source.Model.ArrayOp) (identifier : Clight.Ident)
        (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions → fundef = callee op)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.withArrayCalls.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    (notOwned : ¬ OwnedDefined program) (thunked : ThunksDefined program → thunks) :
    TableCallsRefineAt Source.Model.ArrayOp.table (GatedRouteTie (StringsDefined program) thunks)
      program runtime projectionIds P primitives directContext caller R := by
  rw [← GatedCountedTie.of_false]
  exact GatedCountedTie.arrayCallsRefineAt includes defines closed notOwned.elim thunked

open CertiLean.Tactic.Certify.ArrayCall in
/-- **The calls of the `Array` table refine under the tie of the array route**, with the thunk tie
under `StringsDefined program` (`GatedRouteTie.arrayCallsRefineAt` at `thunks := True`,
`RouteTie.eq_gated`), in a program that defines no owned read (`notOwned`). -/
theorem _root_.CertiLean.Tactic.Certify.ArrayCall.RouteTie.arrayCallsRefineAt [ObjectReading]
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {directContext : Direct.Context} {caller : Clight.Function} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {R : Source.CallRel (Runtime.model primitives)}
    (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (defines :
      ∀ (op : CertiLean.Source.Model.ArrayOp) (identifier : Clight.Ident)
        (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions → fundef = callee op)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.withArrayCalls.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    (notOwned : ¬ OwnedDefined program) :
    TableCallsRefineAt Source.Model.ArrayOp.table (RouteTie (StringsDefined program)) program
      runtime projectionIds P primitives directContext caller R := by
  rw [RouteTie.eq_gated]
  exact GatedRouteTie.arrayCallsRefineAt includes defines closed notOwned fun _ => trivial

open CertiLean.Tactic.Certify.ArrayCall in
/-- **The reads of the `Array` table refine at every invariant that gives the array tie** at some
count: the reads ask nothing of the counts. In every program whose definitions at the identifier of the C name of an operation `op` of the table are
`callee op` (`defines`) and that defines no operation of the table other than the reads
(`changes`: `definesOps` finds none outside `keptOp`), at every runtime that includes the contracts
of `arrayEntries`, the calls of the table refine (`TableCallsRefineAt`) under every invariant
`good` of the world that gives the array tie at some count (`arrays`) and, in a program that
defines an operation on strings, the string tie (`strings`), at every primitives `primitives` and every call
relation within the closed calls of `P` over `primitives` with the `Array` calls
(`TableCallsRefineAt.of_runs` at `keptCallee_callRunAt`). -/
theorem TableCallsRefineAt.of_kept [ObjectReading]
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {count : CertiLean.Runtime.HeapObject → CertiLean.Runtime.RefCount}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {directContext : Direct.Context} {caller : Clight.Function} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {R : Source.CallRel (Runtime.model primitives)}
    (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (defines :
      ∀ (op : CertiLean.Source.Model.ArrayOp) (identifier : Clight.Ident)
        (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions → fundef = callee op)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.withArrayCalls.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    (changes : definesOps (fun op => !keptOp op) program = false)
    (arrays : ∀ {allocation state memory}, good allocation state memory →
      ArrayTieAt count allocation state memory)
    (strings : StringsDefined program → ∀ {allocation state memory},
      good allocation state memory →
        CertiLean.Tactic.Certify.StringCall.StringTie allocation state memory) :
    TableCallsRefineAt Source.Model.ArrayOp.table good program runtime projectionIds P primitives
      directContext caller R :=
  TableCallsRefineAt.of_runs (q := primitives) callee calleeParameters callee_typed
    (fun _ _ _ _ _ step => Source.Model.ArrayOp.Step.reads step) (fun _ _ _ _ _ => id) defines
    closed fun op identifier fundef named member =>
      keptCallee_callRunAt includes op (by
          cases same : keptOp op
          · exact absurd (changes.symm.trans ((definesOps_iff (ops := fun op => !keptOp op)).mp
              ⟨op, by simp [same], identifier, fundef, named, member⟩)) Bool.false_ne_true
          · rfl)
        arrays (fun string => strings ⟨op, string, identifier, fundef, named, member⟩)


open CertiLean.Tactic.Certify.ArrayCall in
/-- **The bodies of a module refine under the tie of the array route with the `Array` calls.** For a
checked program assembled from `certified` that meets the premises of
`GatedRouteTie.arrayCallsRefineAt` (the definitions at the identifiers of the C names of the
operations of the table are their callees, a runtime that includes the contracts of
`arrayEntries`) and a module `P` of ready callees whose bodies pass
`ContractLine.check excluded checked`, the bodies of `P` refine under
`GatedRouteTie (StringsDefined program) thunks` at the primitives `primitives` with the `Array`
calls, in both argument forms (`BodiesRefineAtEntries`), at every premise `thunks` that holds in a
program that defines `lean_thunk_get_own` (`thunked`):
`ReadyCallee.bodiesRefineAt_withArrayCalls` at `GatedRouteTie.keeps` and
`GatedRouteTie.arrayCallsRefineAt`. At `thunks := ThunksDefined program` a program that defines
operations on strings but not `lean_thunk_get_own` has the array and string ties alone as its
invariant (`GatedRouteTieAt.of_not_thunk`): no forced thunk of the caller's heap is constrained.
-/
theorem _root_.CertiLean.Tactic.Certify.ArrayCall.GatedRouteTie.bodiesRefineAt [ObjectReading]
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost}
    {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        Nonempty (ReadyCallee certified program runtime projectionIds P primitives functions d))
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
    (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (defines :
      ∀ (op : CertiLean.Source.Model.ArrayOp) (identifier : Clight.Ident)
        (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions → fundef = callee op)
    (notOwned : ¬ OwnedDefined program) {thunks : Prop}
    (thunked : ThunksDefined program → thunks) :
    BodiesRefineAtEntries (GatedRouteTie (StringsDefined program) thunks) program runtime
      projectionIds P primitives.withArrayCalls functions :=
  ReadyCallee.bodiesRefineAt_withArrayCalls checkedProgramInput callees lines
    (GatedRouteTie.keeps _ _ projectionIds) fun _ closed _ _ =>
      GatedRouteTie.arrayCallsRefineAt includes defines closed notOwned thunked

end CertiLean.CompCert.V318.Concrete.Runtime
