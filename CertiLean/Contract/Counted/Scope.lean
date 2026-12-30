/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Counted.Control
import all Lean.Compiler.LCNF.Basic

/-!
# Checked calls and ordinary suffixes under nested joins
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation

namespace BodyFrame

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified : Program.Certificate moduleName declarationNames output resolved runtimeBoundary
    LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : JoinedCallee program runtime} {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
  {tails joins drops tags scalars closures : Bool} {excluded : List Name}
  {checked : List (Decl .impure)} {gives : Source.Model.ForeignAnswers}
  {codes : Name → Value}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {fieldReads : CertiLean.Runtime.DeleteReads} {ambient : JoinEnv}
  {profile : RouteProfile program runtime ids runtimeHeader primitives}
  {module : BodyModule program functions} {d : LetDecl .impure} {next : Code .impure}

variable {frame : BodyFrame certified program runtime ids P primitives functions callee
  pointers cells tails joins drops tags scalars closures excluded checked gives codes good}
  {object : FVarId} {test : Bool}

/-- The ordinary counted specifications of every join already in scope.
These specifications hold for each caller and final result. -/
def Scope (frame : BodyFrame certified program runtime ids P primitives functions callee
    pointers cells tails joins drops tags scalars closures excluded checked gives codes good)
    (fieldReads : CertiLean.Runtime.DeleteReads) (env : JoinEnv) : Prop :=
  ∀ result bodyState callContinuation,
    JoinBodies program runtime { primitives with call := frame.R } ids callee.directContext
      callee.lowered frame.continuation callContinuation frame.targetLocals frame.rootAllocation
      frame.reserved frame.rootMemory
      (fun sourceJoins decl => [CountsReady 0, fun _ state _ =>
        CertiLean.Runtime.InPlaceAtWith fieldReads sourceJoins state decl.value, good])
      (RootFrame.resultRelation (some ⟨frame.reserved, frame.rootMemory, callee.declaration.type⟩)
        (ResultRelationAt (WithCounts 0 good) program runtime { primitives with call := frame.R }
          ids callContinuation frame.targetLocals frame.rootAllocation))
      (.returned result bodyState) env frame.root

variable {env : JoinEnv}

/-- No join needs a proof at the root of the body. -/
theorem Scope.empty : frame.Scope fieldReads JoinEnv.empty :=
  fun _ _ _ => JoinBodies.empty

/-- Run an ordinary suffix in the same ambient environment as the
checked prefix. Its jumps can target any certified outer join. -/
theorem Scope.ordinary (scope : frame.Scope fieldReads env) (growth : JoinEnv.Extends ambient env)
    {code : Code .impure}
    (ready : RouteBodyReady certified program runtime ids P primitives functions callee
      pointers cells tails joins drops tags scalars closures excluded checked env code) :
    frame.Runs fieldReads code ambient := by
  intro _ _ typed _ _ same _
  exact RouteBodyReady.recursiveWith frame.run frame.keeps frame.safe frame.released
    frame.bigHeaders frame.others frame.scalarHeap frame.closureNodes frame.allocated
    frame.structural frame.restarts ready typed same (scope _ _ _) growth

/-- A local join can itself have a checked continuation, with distinct
evidence for the lexical environment and the actual jump environment. -/
theorem Scope.join (scope : frame.Scope fieldReads env) (growth : JoinEnv.Extends ambient env)
    {decl : FunDecl .impure} (fresh : env decl.fvarId = none)
    (body : ∀ source, JoinEnv.Extends source env → frame.Runs fieldReads decl.value source)
    (cont : frame.Scope fieldReads (env.insert decl) →
      JoinEnv.Extends (ambient.insert decl) (env.insert decl) →
      frame.Runs fieldReads next (ambient.insert decl)) :
    frame.Runs fieldReads (.jp decl next) ambient := by
  intro _ _ ready _ _ same _
  refine LocatedRecursiveWith.joinPoint (LocatedRecursiveWith.mono_holds
    (invariant := some fun s => CertiLean.Runtime.InPlaceAtWith fieldReads
      (ambient.insert decl) s next) ?_
    fun _ (guarded : CertiLean.Runtime.InPlaceAtWith fieldReads ambient _ _) =>
      guarded.joinPoint)
  refine cont ?_ (growth.insert decl) ready.joinPoint_next same
  intro result bodyState k
  refine (scope result bodyState k).insert fresh ?_
  intro _ bodySame _ _ _ _ _ source extends_
  exact LocatedRecursiveWith.counted_of_withCounts (otherType := default)
    (body source extends_ ready.joinPoint_body bodySame)

/-- On the reuse path the object already has readable fields. The checked
prefix preserves that relation at each write, unbox and release. -/
private theorem runsOfFill {x info suffix mask code}
    (includes : ScalarSetRuntimeLayer.Includes runtime program)
    (setters : ScalarSetters program runtimeHeader) (little : primitives.byteOrder = .little)
    (chain : FillPath (RouteWitness.joinLoads profile drops) x info suffix mask code
      (scalars && profile.objectUnboxes.isSome))
    (done : frame.Runs fieldReads suffix ambient) :
    frame.Runs fieldReads code ambient := by
  have e : ErasedLetProgramEnvironment certified program runtime callee.declaration
      callee.directContext callee.lowered.function :=
    ⟨frame.run.programInput, frame.run.directContext_eq, callee.functionNames⟩
  induction chain with
  | done => exact done
  | scalar fit aligned _ ih =>
    intro _ _ ready _ _ same _
    exact RouteStep.scalarSetWith (primitives := { primitives with call := frame.R })
      e includes frame.keeps setters little fit aligned (ih (by cases ready; assumption) same)
  | usize fit _ ih =>
    intro _ _ ready _ _ same _
    exact RouteStep.usizeSetWith (primitives := { primitives with call := frame.R })
      e includes frame.keeps setters fit (ih (by cases ready; assumption) same)
  | unbox on shape typed _ _ drop _ ih =>
    exact BodyFrame.unbox shape (RouteWitness.joinUnbox on typed shape) (by
      rcases drop with rfl | ⟨check, rfl⟩
      · exact ih
      · exact BodyFrame.decrement (RouteWitness.joinDrops on) (RouteWitness.joinDec rfl on) ih)

/-- Reuse and fresh allocation can share one suffix containing table calls.
Only the fresh arm crosses the jump with an incomplete object. Its setter
mask must cover every slot before control reaches the common suffix. -/
theorem Scope.joinFill (scope : frame.Scope fieldReads env) (growth : JoinEnv.Extends ambient env)
    {decl : FunDecl .impure} {name : Name} {ty : Expr} {discr : FVarId}
    {reuse fresh : Alt .impure} {tail : Code .impure}
    (test : RouteWitness.joinCheck profile callee joins env decl discr reuse fresh = true)
    (fill : JoinFill decl tail (RouteWitness.joinLoads profile drops)
      (scalars && profile.objectUnboxes.isSome) fresh.getCode)
    (again : frame.Scope fieldReads (env.insert decl) →
      JoinEnv.Extends (ambient.insert decl) (env.insert decl) →
      frame.Runs fieldReads reuse.getCode (ambient.insert decl))
    (final : ∀ source, JoinEnv.Extends source env → frame.Runs fieldReads tail source) :
    frame.Runs fieldReads (.jp decl (.cases (.mk name ty discr ⟨[reuse, fresh]⟩))) ambient := by
  refine RouteWitness.joinCheck_elim test fun on free typed route box ctor header inc setters little => ?_
  have e : ErasedLetProgramEnvironment certified program runtime callee.declaration
      callee.directContext callee.lowered.function :=
    ⟨frame.run.programInput, frame.run.directContext_eq, callee.functionNames⟩
  have joined : ∀ source, JoinEnv.Extends source env → frame.Runs fieldReads decl.value source := by
    intro source more
    generalize fresh.getCode = code at fill
    obtain ⟨_, _, _, _, chain⟩ := fill
    exact runsOfFill inc setters little chain (final source more)
  intro ready k c same rest
  refine scope.join (next := .cases (.mk name ty discr ⟨[reuse, fresh]⟩)) growth free
    joined (fun entered grows => ?_) ready same
  intro _ _ casesReady exec _ callSame clightTail
  refine LocatedRecursiveWith.scalarIfJoinsSelected
    (armInvariant := fun alt =>
      some fun s => CertiLean.Runtime.InPlaceAtWith fieldReads (ambient.insert decl) s alt.getCode)
    frame.run.compatibility typed route
    (fun _ _ _ _ guarded read chosen =>
      CertiLean.Runtime.InPlaceAtWith.scalarCases guarded read rfl chosen) ?_
  intro arm member _ _ _ _ _
  have armSame := (ClightSemantics.Continuation.callContinuation_afterSourceSeq
    clightTail exec).trans callSame
  rcases List.mem_cons.mp member with rfl | last
  · exact again entered grows (casesReady.alternative member) armSame
  obtain rfl := List.mem_singleton.mp last
  have found : (ambient.insert decl) decl.fvarId = some decl := by simp [JoinEnv.insert]
  refine RouteStep.joinFillWith (primitives := { primitives with call := frame.R })
    e (frame.structural on) box ctor header inc setters little frame.keeps frame.safe
    (RouteWitness.joinSupport rfl) (RouteWitness.boxSupport profile scalars)
    (fun _ => frame.scalarHeap) found fill ?_
  intro _ bodySame _
  exact final _ (grows.trans (.insert_of_fresh free)) (fill.returns ready.joinPoint_body)
    (bodySame.trans armSame)

end BodyFrame

end CertiLean.CompCert.V318.Concrete.Runtime
