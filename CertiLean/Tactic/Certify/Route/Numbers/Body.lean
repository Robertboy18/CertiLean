/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Route.Nodes
public import CertiLean.Simulation.Concrete.Body.Once.ReadLet
public import CertiLean.Simulation.Concrete.Body.Validate
public import CertiLean.Simulation.Concrete.Heap.Call.Let
public import CertiLean.Tactic.Certify.Route.Numbers.Cast

/-! # The call and return of a signed word initializer

The ordinary call validator establishes that the actual conversion in C
has the expected argument and return types. Its semantic rule is supplied
by `Cast.run` for either representation of the argument.
-/

@[expose] public section

namespace CertiLean.EndToEnd.NumberInit.Cast

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.SemanticBridge CertiLean.EmitC.RuntimeRefinement

variable {q : Cast} {program : CheckedProgram} {runtime : Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost} {entry : BlockAllocation}
  {need : RouteConfig} {codes : Name → Value} {strings : Prop}

/-- Result type of the conversion. -/
def type (q : Cast) : Expr := (q.kind.scalar (q.kind.ofIntWord 0)).impureType

/-- The result type is independent of the converted integer. -/
theorem typed (q : Cast) (i : Int) : GeneratedValueType (q.result i) q.type := by
  have same : q.type = (q.kind.scalar (q.kind.ofIntWord i)).impureType := by
    unfold type
    cases q.kind <;> rfl
  rw [same]
  exact .scalar _

/-- The validator checks the standard extern ABI. We use only its lowering
facts, since the semantic rule for the conversion also admits large integers. -/
def profile (program : CheckedProgram) (runtime : Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (header : Program.HeaderBoundary) :
    BodyProfile program runtime ids header Source.Model.prims where
  externCalls := some ⟨fun _ _ _ _ _ h => h⟩

variable {stored : Name → Option SourceValue}
  {functions : Name → Option Clight.Function}
  {table : BodyModule program functions} {callee : JoinedCallee program runtime}
  {reserved : Block → Prop} {memory : Memory.State} {root : BlockAllocation}
  {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {v : SourceValue} {last : CertiLean.Runtime.State}

/-- If the read table does not shadow the extern then its call has exactly
the result checked by the big and small branches of the inline helper. -/
private theorem convert {args : List SourceValue}
    {s t : CertiLean.Runtime.State} {name : Name} {fn : Clight.Function}
    (header : q.Header program) (layer : IsScalarRuntimeLayer.Includes runtime)
    (contracts : ContractLayer.Includes runtime ghost.headed)
    (big : ContractLayer.IncludesOf [Contract.BigWord.bigIntTo q.kind] runtime ghost.headed)
    (framed : ghost.Framed) (fresh : stored q.name = none)
    (mapped : functions q.name = some q.function)
    (named : name = q.name) (lookup : functions name = some fn)
    (called : (q.prims stored).call name args s t v) :
    (∀ id, t.read id = s.read id) ∧
      CountedClightCallRunAboveTo (fun _ _ _ => True)
        (RouteTie need codes strings ghost.headed entry) (RouteTie need codes strings ghost.headed entry)
        program runtime ids fn (GeneratedValueType · q.type) 0 0 args s t v := by
  subst name
  cases Option.some.inj (lookup.symm.trans mapped)
  rw [prims, CertiLean.Runtime.Primitives.withWarmCells_call_other fresh] at called
  obtain ⟨_, x, i, rfl, reads, rfl, rfl⟩ := called
  refine ⟨fun _ => rfl, ?_⟩
  intro reserved a m argv caller l ts k tmp _ rel counts good valid related casted
  obtain ⟨target, mem, w, traces, steps, ext, frame, fin, ⟨count, tie⟩, value, typed⟩ :=
    run (typed := (GeneratedValueType · q.type)) header layer contracts big
      (RouteTie.tableKeeps framed) framed.headed reads (typed q i)
      reserved a m argv caller l ts k tmp rel ⟨counts, good⟩ valid related casted
  exact ⟨target, mem, w, traces, steps, ext, frame, fin, count, tie, value, typed⟩

/-- The second let calls the conversion checked in the program and returns
its word. Both ordinary and standard-extern lowerings use the same call rule. -/
theorem convertReturn {a : FVarId} {b : LetDecl .impure} {h : Program.HeaderBoundary}
    (header : q.Header program) (layer : IsScalarRuntimeLayer.Includes runtime)
    (contracts : ContractLayer.Includes runtime ghost.headed)
    (big : ContractLayer.IncludesOf [Contract.BigWord.bigIntTo q.kind] runtime ghost.headed)
    (framed : ghost.Framed) (fresh : stored q.name = none)
    (mapped : functions q.name = some q.function)
    (shape : b.value = .fap q.name #[.fvar a]) (typeEq : b.type = q.type)
    (check : table.checkCall (profile program runtime ids h) [] callee 0 b (.return b.fvarId) = true)
    (returns : ReturnTypeReadiness.ReturnReady callee.directContext callee.declaration.type b.fvarId) :
    LocatedRecursiveWith (some ⟨reserved, memory, callee.declaration.type⟩) none program runtime
      (q.prims stored) ids callee.directContext callee.lowered .stop .stop locals root .empty
      (.returned v last)
      (RootFrame.resultRelation (some ⟨reserved, memory, callee.declaration.type⟩)
        (ResultRelationAt (WithCounts 0 (RouteTie need codes strings ghost.headed entry))
          program runtime (q.prims stored) ids .stop locals root))
      (.let b (.return b.fvarId)) [] none
      [WithCounts 0 (RouteTie need codes strings ghost.headed entry)] := by
  let tie := RouteTie need codes strings ghost.headed entry
  have keeps : KeepsRouteStep need.scalars ids codes tie := RouteTie.step framed.headed
  have ret : LocatedRecursiveWith (some ⟨reserved, memory, callee.declaration.type⟩) none
      program runtime (q.prims stored) ids callee.directContext callee.lowered .stop .stop
      locals root .empty (.returned v last)
      (RootFrame.resultRelation (some ⟨reserved, memory, callee.declaration.type⟩)
        (ResultRelationAt (WithCounts 0 tie) program runtime (q.prims stored) ids .stop locals root))
      (.return b.fvarId) [] none [WithCounts 0 tie] :=
    LocatedRecursiveWith.returnLocal_at (fvarId := b.fvarId)
      (fun _ _ _ _ rel freed count => keeps.tieSteps.freeListCounts count rel
        (fun _ inside => localBlock_of_mem_blocksOfLocals inside) freed) returns
  have notTail := BodyModule.checkCall_isTailCall_eq_false check
  apply LocatedRecursiveWith.withCounts_of_counted (otherType := default)
  apply BodyModule.checkCall_elim check
  case' ordinary => intro call _ variables _
  case' extern => intro call _ variables _ _
  all_goals
    refine LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering
      (fact := InvariantHolds none) (headroom := 0)
      (nextFact := InvariantHolds none) (nextExtra := tie) (nextHeadroom := 0)
      keeps.preserveTarget
      (by
        intro _ _ _ _ _ _ _ outcome kept
        exact keeps.tieSteps.write kept outcome.finalRelation outcome.destinationLookup
          outcome.assignment)
      (above := fun _ _ _ => True) (fun _ _ => trivial) call.toCallLetTarget notTail
      (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes variables)
      ?_ ?_ (fun _ _ _ => trivial) (LocatedRecursiveWith.counted_of_withCounts ret)
    · intro _ _ destination surface _ _ emitted length lowered freshTemp
      first
      | exact ⟨_, _, call.lowering_setup destination emitted length lowered freshTemp⟩
      | obtain rfl : surface = call.surfaceArguments := Except.ok.inj
          (emitted.symm.trans call.argumentsEmission)
        exact ⟨_, _, call.lowering_setup destination length lowered freshTemp⟩
    · intro _ _ _ _ _ _ _ called
      rw [typeEq]
      exact convert header layer contracts big framed fresh mapped
        (LetValue.fap.inj (call.value_eq.symm.trans shape)).1 call.functionLookup called

end CertiLean.EndToEnd.NumberInit.Cast
