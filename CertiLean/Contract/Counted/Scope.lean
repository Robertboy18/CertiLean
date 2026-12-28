/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Counted.Control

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
  {fieldReads : Bool} {ambient : JoinEnv}
  {profile : RouteProfile program runtime ids runtimeHeader primitives}
  {module : BodyModule program functions} {d : LetDecl .impure} {next : Code .impure}

variable {frame : BodyFrame certified program runtime ids P primitives functions callee
  pointers cells tails joins drops tags scalars closures excluded checked gives codes good}
  {object : FVarId} {test : Bool}

/-- The ordinary counted specifications of every join already in scope.
These specifications hold for each caller and final result. -/
def Scope (frame : BodyFrame certified program runtime ids P primitives functions callee
    pointers cells tails joins drops tags scalars closures excluded checked gives codes good)
    (fieldReads : Bool) (env : JoinEnv) : Prop :=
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

end BodyFrame

end CertiLean.CompCert.V318.Concrete.Runtime
