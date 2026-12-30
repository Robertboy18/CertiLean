/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Route.Body

/-!
# A counted body's execution context

A `BodyFrame` collects the assumptions the module recursion gives its body
checker. `BodyFrame.Runs` states the simulation of a piece of code under an
arbitrary source join environment. It includes every result, execution continuation and Clight tail,
so a checker can prove it for an ordinary suffix or for each arm of a branch.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation

/-- The counted route's assumptions at one lexical root of a callee. -/
structure BodyFrame
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified : Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : CertiLean.Runtime.Primitives) (functions : Name → Option Clight.Function)
    (callee : JoinedCallee program runtime) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (tails joins drops tags scalars closures : Bool) (excluded : List Name)
    (checked : List (Decl .impure)) (gives : Source.Model.ForeignAnswers)
    (codes : Name → Value)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) where
  R : Source.CallRel (CertiLean.Runtime.model primitives)
  within : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop
  reserved : Block → Prop
  rootMemory : Memory.State
  targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)
  rootAllocation : BlockAllocation
  staticValue : Name → SourceValue
  cellValue : Name → SourceValue
  continuation : ClightSemantics.Continuation (clightModel program runtime)
  root : Option LexicalRoot
  run : CountedRun gives certified program runtime ids P primitives functions callee R good
    (fun _ _ _ => True) within pointers cells checked reserved rootMemory callee.declaration.type
    targetLocals rootAllocation staticValue cellValue excluded
  keeps : KeepsRouteStep scalars ids codes good
  safe : CertiLean.Runtime.Primitives.KeepsInPlace { primitives with call := R }
  released : drops = true → ∀ {a s m}, good a s m → ReleasedTie a s m
  bigHeaders : drops = true → ∀ {a s m}, good a s m → MpzHeaders a s m
  others : tags = true → ∀ {a s m}, good a s m → OtherHeaders a.embedding s.heap m
  scalarHeap : scalars = true → ∀ ⦃a s m⦄, good a s m → ScalarHeapReady a s m
  closureNodes : closures = true →
    ClosureNodes program runtime ids callee.directContext codes primitives.applyClosure 0 good within
  allocated : tags = true →
    ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
      callee.lowered.function targetLocals
  structural : joins = true →
    JumpStructuralEnvironment program runtime ids callee.directContext callee.lowered continuation root
  restarts : tails = true →
    ∀ (k : ClightSemantics.Continuation (clightModel program runtime))
      (args : Array (Arg .impure)) (resultId : FVarId),
      SelfTailRestartWith (some ⟨reserved, rootMemory, callee.declaration.type⟩)
        { primitives with call := R } ids targetLocals rootAllocation
        (callee.placement.rebaseContinuation k) args resultId [WithCounts 0 good]
        (RootFrame.resultRelation (some ⟨reserved, rootMemory, callee.declaration.type⟩)
          (ResultRelationAt (WithCounts 0 good) program runtime { primitives with call := R }
            ids k.callContinuation targetLocals rootAllocation))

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
  {fieldReads : CertiLean.Runtime.DeleteReads}

variable (frame : BodyFrame certified program runtime ids P primitives functions callee
    pointers cells tails joins drops tags scalars closures excluded checked gives codes good)

/-- Simulation from the current execution point up to the ordinary counted
return relation. Inner joins can be introduced by a checked suffix. -/
def Runs (fieldReads : CertiLean.Runtime.DeleteReads) (code : Code .impure) (ambient : JoinEnv := JoinEnv.empty) : Prop :=
  ∀ {result : CertiLean.Runtime.Value} {bodyState : CertiLean.Runtime.State},
    ReturnTypeReadiness.CodeReady callee.directContext callee.declaration.type code →
      ∀ {k callContinuation : ClightSemantics.Continuation (clightModel program runtime)},
        k.callContinuation = callContinuation →
          ∀ {tail : List Clight.Statement},
            LocatedRecursiveWith (some ⟨frame.reserved, frame.rootMemory, callee.declaration.type⟩)
              (some fun state => CertiLean.Runtime.InPlaceAtWith fieldReads ambient state code)
              program runtime { primitives with call := frame.R } ids callee.directContext
              callee.lowered frame.continuation k frame.targetLocals frame.rootAllocation
              ambient (.returned result bodyState)
              (RootFrame.resultRelation (some ⟨frame.reserved, frame.rootMemory, callee.declaration.type⟩)
                (ResultRelationAt (WithCounts 0 good) program runtime
                  { primitives with call := frame.R } ids callContinuation
                  frame.targetLocals frame.rootAllocation))
              code tail frame.root [WithCounts 0 good]

/-- Reuse the ordinary route's proof at any suffix accepted by its checker. -/
theorem ordinary {ambient : JoinEnv} {code : Code .impure}
    (ready : RouteBodyReady certified program runtime ids P primitives functions callee
      pointers cells tails joins drops tags scalars closures excluded checked JoinEnv.empty code) :
    frame.Runs fieldReads code ambient := by
  intro _ _ typed _ _ same _
  exact RouteBodyReady.recursiveWith frame.run frame.keeps frame.safe frame.released
    frame.bigHeaders frame.others frame.scalarHeap frame.closureNodes frame.allocated
    frame.structural frame.restarts ready typed same JoinBodies.empty (JoinEnv.Extends.empty _)

end BodyFrame

end CertiLean.CompCert.V318.Concrete.Runtime
