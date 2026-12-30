/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Counted.Prefix

/-!
# Count operations and joins before an additional table call

The prefix retains the ordinary reference-count checks. A join body must
run at every source join environment, and its continuation is checked
against the extended list of declarations used by the counted route.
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

/-- An isolated increment keeps the in-place facts of the remaining code. -/
theorem increment {count : Nat}
    (node : CalleeBodyReadyWith certified program runtime ids P primitives functions callee
      true pointers cells tails drops (.inc object count test false RouteWitness.stop))
    (run : frame.Runs fieldReads next ambient) :
    frame.Runs fieldReads (.inc object count test false next) ambient := by
  intro _ _ ready _ _ same _
  refine frame.run.incStep node ?_ (run ready.increment_next same)
  exact fun _ _ _ guarded _ step => CertiLean.Runtime.InPlaceAtWith.increment guarded step

/-- A count decrement can release objects only under the counted drop rules. -/
theorem decrement (allowed : drops = true)
    (node : CalleeBodyReadyWith certified program runtime ids P primitives functions callee
      true pointers cells tails drops (.dec object 1 test false none RouteWitness.stop))
    (run : frame.Runs fieldReads next ambient) :
    frame.Runs fieldReads (.dec object 1 test false none next) ambient := by
  intro _ _ ready _ _ same _
  refine frame.run.decStep node
    (CountedDropFrees.of_released frame.keeps.decrement frame.keeps.release
      (frame.released allowed) (frame.bigHeaders allowed) ?_ _)
    (fun _ => fun held => (frame.released allowed held).2.1)
    (run ready.decrement_next same)
  exact fun guarded step => CertiLean.Runtime.InPlaceAtWith.decrement
    (primitives := Source.Model.prims) guarded Source.Model.prims_keepsInPlace step

/-- Deletion checks the runtime's delete header and count layer. -/
theorem delete (valid : RouteWitness.plainCheck profile callee drops scalars closures
      (.del object next) = true)
    (run : frame.Runs fieldReads next ambient) :
    frame.Runs fieldReads (.del object next) ambient := by
  simp only [RouteWitness.plainCheck, Bool.and_eq_true] at valid
  obtain ⟨⟨includes, _⟩, _⟩ := Option.isSome_iff_exists.mp valid.1.1
  obtain ⟨⟨⟨header⟩⟩, _⟩ := Option.isSome_iff_exists.mp valid.1.2
  obtain ⟨⟨refinement⟩, _⟩ := Option.isSome_iff_exists.mp valid.2
  intro _ _ ready _ _ same _
  exact RouteStep.deleteWith (primitives := { primitives with call := frame.R })
    includes ⟨refinement.decrement, refinement.delete⟩ frame.run.programInput callee.functionNames
    header frame.keeps (run (by cases ready; assumption) same)

/-- A certified join body can be entered from any arm of the checked
continuation. Only the new binding is in scope in that continuation. -/
theorem joinBody {decl : FunDecl .impure}
    (body : ∀ env : JoinEnv, frame.Runs fieldReads decl.value env)
    (cont : RouteBodyReady certified program runtime ids P primitives functions callee
      pointers cells tails joins drops tags scalars closures excluded checked
      (JoinEnv.empty.insert decl) next) :
    frame.Runs fieldReads (.jp decl next) ambient := by
  intro _ _ ready _ _ same _
  refine LocatedRecursiveWith.joinPoint (LocatedRecursiveWith.mono_holds
    (invariant := some fun s => CertiLean.Runtime.InPlaceAtWith fieldReads
      (ambient.insert decl) s next) ?_
    fun _ (guarded : CertiLean.Runtime.InPlaceAtWith fieldReads ambient _ _) =>
      guarded.joinPoint)
  refine RouteBodyReady.recursiveWith frame.run frame.keeps frame.safe frame.released
    frame.bigHeaders frame.others frame.scalarHeap frame.closureNodes frame.allocated
    frame.structural frame.restarts cont ready.joinPoint_next same ?_
    ((JoinEnv.Extends.empty ambient).insert decl)
  refine JoinBodies.insert rfl JoinBodies.empty ?_
  intro _ bodySame _ _ _ _ _ source _
  exact LocatedRecursiveWith.counted_of_withCounts (otherType := default)
    (body source ready.joinPoint_body bodySame)

end BodyFrame

end CertiLean.CompCert.V318.Concrete.Runtime
