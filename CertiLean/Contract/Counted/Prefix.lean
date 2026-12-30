/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Counted.BodyFrame
public import CertiLean.Contract.Route.Check

import all Lean.Compiler.LCNF.Basic

/-!
# Straight-line steps and branches before a checked suffix

These steps expose the counted route's ordinary rules with an arbitrary
simulation after the current node. Each check uses the same program, body
profile, callee and heap invariant as the suffix.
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

/-- A let accepted by the body validator on its own. Check against both its
isolated and actual successors, including the direct emitter's tail test. -/
def letCheck (profile : RouteProfile program runtime ids runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : JoinedCallee program runtime) (drops scalars : Bool)
    (excluded : List Name) (checked : List (Decl .impure)) (witness : BodyWitness)
    (d : LetDecl .impure) (next : Code .impure) : Bool :=
  RouteWitness.nodeCheck profile module P callee drops witness (.let d RouteWitness.stop) &&
    !Direct.isTailCall callee.directContext (.let d RouteWitness.stop) &&
    !Direct.isTailCall callee.directContext (.let d next) &&
    ContractLine.checkValue excluded checked d.value && (!scalars || RouteWitness.smallCheck d.value)

/-- The standard assignment rule also accepts a continuation containing
calls from a separate table. -/
theorem letStep {witness : BodyWitness}
    {frame : BodyFrame certified program runtime ids P primitives functions callee
    module.statics module.cells tails joins drops tags scalars closures excluded checked gives codes good}
    (valid : letCheck profile module P callee drops scalars excluded checked witness d next = true)
    (rest : frame.Runs fieldReads next ambient) :
    frame.Runs fieldReads (.let d next) ambient := by
  simp only [letCheck, Bool.and_eq_true, Bool.not_eq_true'] at valid
  obtain ⟨⟨⟨⟨node, isolated⟩, actual⟩, value⟩, small⟩ := valid
  intro _ _ ready _ _ same _
  refine frame.run.letStep
    (BodyModule.validateAtWith_sound (certified := certified) (tails := tails) node)
    isolated actual value ?_
    (fun _ _ shape => frame.keeps.keepsConstructor fun on =>
      RouteWitness.smallCheck_sound (by simpa [on] using small) shape)
    (rest ready.letDecl_next same)
  exact ⟨fun _ _ _ guarded evaluation =>
    CertiLean.Runtime.InPlaceAtWith.letStep guarded frame.safe evaluation,
    fun _ _ _ _ _ _ _ => trivial⟩

variable {frame : BodyFrame certified program runtime ids P primitives functions callee
    pointers cells tails joins drops tags scalars closures excluded checked gives codes good}

/-- At an unbox, the ordinary route checks the inline read or the external
helper, including the scalar tie for a heap box. -/
theorem unbox {value : FVarId} (shape : d.value = .unbox value)
    (valid : RouteWitness.plainCheck profile callee drops scalars closures (.let d next) = true)
    (rest : frame.Runs fieldReads next ambient) :
    frame.Runs fieldReads (.let d next) ambient := by
  simp only [RouteWitness.plainCheck, shape, Bool.and_eq_true] at valid
  obtain ⟨⟨⟨projection, emitted⟩, boxing⟩, scalar⟩ := valid
  obtain ⟨⟨projection⟩, _⟩ := Option.isSome_iff_exists.mp projection
  obtain ⟨⟨emitted⟩, _⟩ := Option.isSome_iff_exists.mp emitted
  obtain ⟨⟨boxing⟩, _⟩ := Option.isSome_iff_exists.mp boxing
  intro _ _ ready _ _ same _
  rcases Bool.or_eq_true_iff.mp scalar with tagged | heap
  · obtain ⟨_, _, ⟨scalar⟩⟩ := ScalarUnbox.nonempty_of_check tagged
    exact RouteStep.unboxWith (primitives := { primitives with call := frame.R })
      projection emitted callee.functionNames frame.safe frame.keeps
      ⟨boxing.box, boxing.unbox⟩ scalar shape (rest ready.letDecl_next same)
  · simp only [objectUnboxType, Bool.and_eq_true, Bool.not_eq_true'] at heap
    obtain ⟨⟨⟨⟨supported, object⟩, on⟩, order⟩, helpers⟩ := heap
    obtain ⟨type, typed⟩ := Correspondence.ScalarBoxingType.of_boxingScalarType supported
    obtain ⟨⟨little⟩, _⟩ := Option.isSome_iff_exists.mp order
    obtain ⟨⟨members, _, includes⟩, _⟩ := Option.isSome_iff_exists.mp helpers
    exact RouteStep.unboxObjectWith (primitives := { primitives with call := frame.R })
      projection emitted callee.functionNames frame.safe frame.keeps members includes
      ⟨boxing.box, boxing.unbox⟩ little (frame.scalarHeap on) (typed.symm ▸ object) shape
      typed.symm (rest ready.letDecl_next same)

/-- A checked split composes the simulations of all arms, including scalar
tests and the header read for an object case. -/
theorem casesStep {typeName : Name} {type : Expr} {discr : FVarId}
    {arms : List (Alt .impure)}
    (valid : RouteWitness.casesCheck profile.objectTags callee tags profile.smallTags.isSome
      discr arms = true)
    (run : ∀ arm ∈ arms, frame.Runs fieldReads arm.getCode ambient) :
    frame.Runs fieldReads (.cases (.mk typeName type discr ⟨arms⟩)) ambient := by
  intro _ _ ready _ _ same _
  unfold RouteWitness.casesCheck at valid
  split at valid
  · rename_i ty lookup
    simp only [Bool.or_eq_true, Bool.and_eq_true] at valid
    rcases valid with byte | ⟨⟨⟨on, has⟩, object⟩, bound⟩
    · obtain rfl := eq_of_isConstType byte
      by_cases switch : caseAlternativesUseSwitch arms = true
      · exact RouteStep.scalarSwitchWith (primitives := { primitives with call := frame.R })
          lookup rfl switch fun arm member _ _ armSame =>
            run arm member (ready.alternative member) (armSame.trans same)
      · exact LocatedRecursiveWith.scalarIfJoinsSelected
          (armInvariant := fun arm =>
            some fun state => CertiLean.Runtime.InPlaceAtWith fieldReads ambient state arm.getCode)
          frame.run.compatibility lookup (by simpa using switch)
          (fun _ _ _ _ guarded read selection =>
            CertiLean.Runtime.InPlaceAtWith.scalarCases guarded read rfl selection)
          (fun arm member _ _ _ _ _ => run arm member (ready.alternative member)
            ((ClightSemantics.Continuation.callContinuation_afterSourceSeq _ _).trans same))
    · have bounded : constructorArms arms = true ∨ primitives.smallTags = true := by
        refine bound.imp_right fun small => ?_
        obtain ⟨⟨small⟩, _⟩ := Option.isSome_iff_exists.mp small
        exact small
      subst same
      obtain ⟨⟨includes, objectIds, slice, identifier, leanObject⟩, _⟩ :=
        Option.isSome_iff_exists.mp has
      obtain ⟨base, eq⟩ : ∃ base, runtime = IsScalarRuntimeLayer.extend base :=
        ⟨runtime, (IsScalarRuntimeLayer.extend_eq_of_includes includes).symm⟩
      subst eq
      exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
        (LocatedRecursiveWith.of_run
          (LocatedEntryRelation.countedObjectTagJoinsRecursive
            (primitives := { primitives with call := frame.R })
            slice identifier leanObject frame.run.compatibility
            (callee.functionNames.objectTagLocalAbsent (frame.allocated on)
              (GeneratedMain.InlineHeaderClight.objectTagIdentifiers objectIds) identifier)
            lookup object
            (ObjectTagCalleeRuns.of_others (premise := good) slice
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
              (fun _ _ _ held => frame.others on held) fun _ _ held read =>
                ObjectHeaderDiscriminant.of_cases (primitives := { primitives with call := frame.R })
                  lookup object bounded held.2.1 held.2.2 read)
            (fun arm member _ _ _ _ _ _ armSame _ =>
              (LocatedRecursiveWith.counted_of_withCounts (otherType := default)
                (run arm member (ready.alternative member) armSame)).of_fact_imp fun _ wf held =>
                  CertiLean.Runtime.InPlaceAtWith.armValid held.1.1 wf member fun _ _ equal => by
                    subst equal
                    obtain ⟨value, read, tagged⟩ := held.2
                    exact ⟨value, read, CertiLean.Runtime.Value.caseTag?_of_readTag? tagged⟩)
            (by
              intro premise listed
              rcases List.mem_singleton.mp listed with rfl
              exact frame.keeps.preserveTarget)))
  · cases valid

end BodyFrame

end CertiLean.CompCert.V318.Concrete.Runtime
