/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Counted.Control

/-!
# Checked call arguments from ordinary scalar and ownership operations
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

/-- A persistent increment emits no memory operation. -/
theorem persistentIncrement {count : Nat} (rest : frame.Runs fieldReads next ambient) :
    frame.Runs fieldReads (.inc object count test true next) ambient := by
  intro _ _ ready _ _ same _
  exact LocatedRecursiveWith.persistentInc_entryPremise
    ((rest ready.increment_next same).mono_holds
      fun state (guarded : CertiLean.Runtime.InPlaceAtWith fieldReads ambient state _) =>
        guarded.increment (.persistent (.tagged 0) _ _ state))

/-- Check the scalar type, width, alignment and getter of the projection
before handing the resulting variable to the continuation. -/
theorem projection {word offset : Nat} (shape : d.value = .sproj word offset object)
    (valid : RouteWitness.plainCheck profile callee drops scalars closures (.let d next) = true)
    (rest : frame.Runs fieldReads next ambient) :
    frame.Runs fieldReads (.let d next) ambient := by
  simp only [RouteWitness.plainCheck, shape, RouteWitness.readCheck, Bool.and_eq_true,
    decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨on, ⟨⟨projection, emitted⟩, composites⟩, getters⟩, order⟩, fit⟩, typed⟩ := valid
  obtain ⟨⟨projectionIds_eq⟩, _⟩ := Option.isSome_iff_exists.mp projection
  obtain ⟨⟨certificate⟩, _⟩ := Option.isSome_iff_exists.mp emitted
  obtain ⟨⟨composites_eq⟩, _⟩ := Option.isSome_iff_exists.mp composites
  obtain ⟨⟨getters⟩, _⟩ := Option.isSome_iff_exists.mp getters
  obtain ⟨⟨little⟩, _⟩ := Option.isSome_iff_exists.mp order
  obtain ⟨_, found, aligned⟩ := (Option.any_eq_true _ _).mp typed
  intro _ _ ready _ _ same _
  exact RouteStep.scalarProjectionWith (primitives := { primitives with call := frame.R })
    projectionIds_eq certificate callee.functionNames frame.safe frame.keeps composites_eq getters
    frame.run.compatibility (frame.scalarHeap on) little shape (scalarFieldTypeOf?_sound found)
    (of_decide_eq_true aligned) fit (rest ready.letDecl_next same)

/-- Release a known-layout object with the same worklist and count
conditions as on the ordinary counted route. -/
theorem decrementKnown {objects : Nat}
    (valid : RouteWitness.plainCheck profile callee drops scalars closures
      (.dec object 1 test false (some objects) next) = true)
    (rest : frame.Runs fieldReads next ambient) :
    frame.Runs fieldReads (.dec object 1 test false (some objects) next) ambient := by
  simp only [RouteWitness.plainCheck, Bool.and_eq_true, RouteWitness.knownCheck,
    decide_eq_true_eq] at valid
  obtain ⟨on, ⟨⟨counts, header⟩, decrement⟩, fit⟩ := valid
  obtain ⟨⟨includes, _⟩, _⟩ := Option.isSome_iff_exists.mp counts
  obtain ⟨⟨⟨header⟩⟩, _⟩ := Option.isSome_iff_exists.mp header
  obtain ⟨⟨refinement⟩, _⟩ := Option.isSome_iff_exists.mp decrement
  have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
    rw [callee.context_eq, frame.run.baseContext_eq]
    exact certified.clight.source.envelope.functionSection.directTarget_eq
  intro _ _ ready _ _ same _
  exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
    (LocatedEntryRelation.countedDecKnownCallFreeingRecursiveWith (certified := certified)
      (primitives := { primitives with call := frame.R }) (closures := true) (bigs := true)
      (scalars := true) (extra := good)
      (fact := InvariantHolds
        (some fun state => CertiLean.Runtime.InPlaceAtWith fieldReads ambient state _))
      (nextFact := InvariantHolds
        (some fun state => CertiLean.Runtime.InPlaceAtWith fieldReads ambient state _))
      includes ⟨refinement.decrement, refinement.delete⟩ frame.run.programInput
      header directTarget callee.functionNames fit
      (fun _ held _ => (frame.released on held).1.kinds _)
      (fun guarded _ step => CertiLean.Runtime.InPlaceAtWith.decrement
        (primitives := Source.Model.prims) guarded Source.Model.prims_keepsInPlace step)
      frame.keeps.decrement frame.keeps.release frame.keeps.erase frame.keeps.free
      frame.keeps.preserveTarget
      (fun _ => fun held => (frame.released on held).2.2)
      (fun _ => fun held => frame.bigHeaders on held)
      (fun _ => fun held => (frame.released on held).2.1)
      (LocatedRecursiveWith.counted_of_withCounts (rest ready.decrement_next same)))

/-- A member invocation keeps the exact list of erased arguments. If
the emitter uses lean_box(0), its inline header has to be available. -/
theorem member {original : CertiLean.Runtime.Primitives} {node : BodyWitness}
    {base : RouteProfile program runtime ids runtimeHeader original}
    (valid : RouteWitness.memberCheck base module P callee node d next = true)
    (value : ContractLine.checkValue excluded checked d.value = true)
    (rest : frame.Runs fieldReads next ambient) :
    frame.Runs fieldReads (.let d next) ambient := by
  intro _ _ ready _ _ same _
  unfold RouteWitness.memberCheck at valid
  split at valid
  · refine BodyModule.checkPresentCallUsing_elim valid fun call _ found internal notTail
      params accepted declared mask result => ?_
    refine frame.run.memberStep call found internal notTail params (fun erased => ?_)
      declared mask result value ?_ (rest ready.letDecl_next same)
    · rcases Bool.or_eq_true_iff.mp accepted with boxed | variables
      · obtain ⟨⟨header⟩, _⟩ := Option.isSome_iff_exists.mp boxed
        exact header
      · exact absurd (List.all_eq_true.mp variables _ erased) Bool.false_ne_true
    · exact ⟨fun _ _ _ guarded evaluation =>
        CertiLean.Runtime.InPlaceAtWith.letStep guarded frame.safe evaluation,
          fun _ _ _ _ _ _ _ => trivial⟩
  · cases valid

end BodyFrame

end CertiLean.CompCert.V318.Concrete.Runtime
