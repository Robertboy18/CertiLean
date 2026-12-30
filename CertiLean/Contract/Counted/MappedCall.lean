/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Counted.Prefix

/-!
# Checked calls at a larger source relation

The old profile verifies the declaration, identifier and arguments. The
new primitive relation only needs to agree with modeled primitive steps
at names that have a function in the map. This condition is local to a
mapped name. Additional tables can provide calls at other names.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified : Program.Certificate moduleName declarationNames output resolved runtimeBoundary
    LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {p q : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : JoinedCallee program runtime} {tails drops : Bool}
  {module : BodyModule program functions} {d : LetDecl .impure}
  {profile : RouteProfile program runtime ids runtimeHeader p}
  {index : Nat} {next : BodyWitness}

/-- Keep the checked target and signature for an ordinary or extern call.
Only an extern uses the source call law, at its verified function lookup. -/
theorem CheckedTable.node_call
    (mapped : ∀ name fn, functions name = some fn →
      ∀ args s t v, q.call name args s t v → Source.Model.Prim name args s t v)
    (valid : module.validateAtWith profile.toBodyProfile P callee true drops
      (.call index next) (.let d RouteWitness.stop) = true) :
    CalleeBodyReadyWith certified program runtime ids P q functions callee true
      module.statics module.cells tails drops (.let d RouteWitness.stop) := by
  simp only [BodyModule.validateAtWith, BodyModule.checkAtWith, BodyModule.checkBody,
    Bool.and_eq_true, Bool.or_eq_true] at valid
  rcases valid.1.1 with ordinary | member
  · exact BodyModule.checkCall_elim ordinary
      (fun call parameters variables result =>
        .call call (BodyModule.checkCall_isTailCall_eq_false ordinary) parameters variables
          result (.return _))
      (fun call parameters variables _ result =>
        .externCall call (BodyModule.checkCall_isTailCall_eq_false ordinary) parameters
          variables (mapped _ _ call.functionLookup) result (.return _))
  · exact BodyModule.checkMemberCall_sound member (.return _)

namespace BodyFrame

variable {joins tags scalars closures : Bool} {suffix : Code .impure}
  {excluded : List Name} {checked : List (Decl .impure)}
  {gives : Source.Model.ForeignAnswers} {codes : Name → Value}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop} {fieldReads : CertiLean.Runtime.DeleteReads} {ambient : JoinEnv}

/-- A validated prefix can run at a different primitive relation whenever
each checked isolated node is ready for that relation. -/
theorem letStep_for {witness : BodyWitness}
    {frame : BodyFrame certified program runtime ids P q functions callee
      module.statics module.cells tails joins drops tags scalars closures excluded checked gives codes good}
    (validates : ∀ ⦃node code⦄, RouteWitness.rest? code = some RouteWitness.stop →
      RouteWitness.nodeCheck profile module P callee drops node code = true →
        CalleeBodyReadyWith certified program runtime ids P q functions callee
          true module.statics module.cells tails drops code)
    (valid : letCheck profile module P callee drops scalars excluded checked witness d suffix = true)
    (rest : frame.Runs fieldReads suffix ambient) :
    frame.Runs fieldReads (.let d suffix) ambient := by
  simp only [letCheck, Bool.and_eq_true, Bool.not_eq_true'] at valid
  obtain ⟨⟨⟨⟨node, isolated⟩, actual⟩, value⟩, small⟩ := valid
  intro _ _ ready _ _ same _
  refine frame.run.letStep (validates rfl node) isolated actual value ?_
    (fun _ _ guarded => frame.keeps.keepsConstructor fun on =>
      RouteWitness.smallCheck_sound (by simpa [on] using small) guarded)
    (rest ready.letDecl_next same)
  exact ⟨fun _ _ _ guarded evaluation =>
    CertiLean.Runtime.InPlaceAtWith.letStep guarded frame.safe evaluation,
    fun _ _ _ _ _ _ _ => trivial⟩

end BodyFrame

end CertiLean.CompCert.V318.Concrete.Runtime
