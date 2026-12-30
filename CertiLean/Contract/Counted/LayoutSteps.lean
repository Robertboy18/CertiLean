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
  {fieldReads : CertiLean.Runtime.DeleteReads} {ambient : JoinEnv}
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

/-- Scalar and machine-word projections use the same certified getter layout. -/
private theorem projectionFacts (ok : RouteWitness.readCheck profile = true) :
    ids = Program.GeneratedMainInlineHeader.identifiers.projection ∧
    GeneratedMain.Clight1Execution.EmittedProgram.Certificate program ∧
    program.composites = GeneratedMain.Clight1Execution.Layout.composites ∧ GetterMembers program := by
  simp only [RouteWitness.readCheck, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨projection, emitted⟩, composites⟩, getters⟩ := ok
  obtain ⟨⟨ids_eq⟩, _⟩ := Option.isSome_iff_exists.mp projection
  obtain ⟨⟨certificate⟩, _⟩ := Option.isSome_iff_exists.mp emitted
  obtain ⟨⟨same⟩, _⟩ := Option.isSome_iff_exists.mp composites
  obtain ⟨⟨members⟩, _⟩ := Option.isSome_iff_exists.mp getters
  exact ⟨ids_eq, certificate, same, members⟩

/-- Check the scalar type, width, alignment and getter of the projection
before handing the resulting variable to the continuation. -/
theorem projection {word offset : Nat} (shape : d.value = .sproj word offset object)
    (valid : RouteWitness.plainCheck profile callee drops scalars closures (.let d next) = true)
    (rest : frame.Runs fieldReads next ambient) :
    frame.Runs fieldReads (.let d next) ambient := by
  simp only [RouteWitness.plainCheck, shape, Bool.and_eq_true,
    decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨on, reads⟩, order⟩, fit⟩, typed⟩ := valid
  obtain ⟨projectionIds_eq, certificate, composites_eq, getters⟩ := projectionFacts reads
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

/-- A sharing test is checked as a single instruction, with a successor
that may call through the table. The read uses the same header as a suffix. -/
theorem sharedStep
    (ready : CalleeBodyReadyWith certified program runtime ids P primitives functions callee
      true pointers cells tails drops (.let d RouteWitness.stop))
    (shape : d.value = .isShared object)
    (rest : frame.Runs fieldReads next ambient) :
    frame.Runs fieldReads (.let d next) ambient := by
  obtain ⟨_, projection, ⟨exclusive⟩, layout, typed⟩ := ready.isShared_inv shape
  intro _ _ returns _ _ same _
  exact RouteStep.sharedWith (primitives := { primitives with call := frame.R })
    ⟨frame.run.programInput, frame.run.directContext_eq, callee.functionNames⟩
    projection exclusive layout frame.run.namesNodup frame.safe frame.keeps shape typed
    (rest returns.letDecl_next same)

/-- Some word-sized values need the inline header even in a prefix whose
continuation includes table calls. Reuse the ordinary check on that instruction. -/
def wordCheck (profile : RouteProfile program runtime ids runtimeHeader primitives)
    (callee : JoinedCallee program runtime) (drops scalars closures : Bool)
    (d : LetDecl .impure) (next : Code .impure) : Bool :=
  match d.value with
  | .lit (.nat _) | .uproj .. | .box .. =>
      RouteWitness.plainCheck profile callee drops scalars closures (.let d next)
  | _ => false

/-- A tagged literal, machine-word projection or scalar box binds
one word without changing the continuation's table or join environment. -/
theorem wordStep (valid : wordCheck profile callee drops scalars closures d next = true)
    (rest : frame.Runs fieldReads next ambient) :
    frame.Runs fieldReads (.let d next) ambient := by
  intro _ _ ready _ _ same _
  unfold wordCheck at valid
  split at valid
  · rename_i _ shape
    simp only [RouteWitness.plainCheck, shape, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq] at valid
    obtain ⟨⟨⟨⟨words, literals⟩, notSmall⟩, small⟩, object⟩ := valid
    obtain ⟨boundary, _⟩ := Option.isSome_iff_exists.mp words
    obtain ⟨⟨literals⟩, _⟩ := Option.isSome_iff_exists.mp literals
    have target : callee.directContext.target = LP64ClightContext.context.target := by
      rw [callee.context_eq, frame.run.baseContext_eq]
      exact certified.clight.source.envelope.functionSection.directTarget_eq
    exact RouteStep.wordLiteralWith (primitives := { primitives with call := frame.R })
      ⟨frame.run.programInput, frame.run.directContext_eq, callee.functionNames⟩ boundary
      literals target frame.safe frame.keeps shape notSmall small object
      (rest ready.letDecl_next same)
  · rename_i _ _ shape
    simp only [RouteWitness.plainCheck, shape, Bool.and_eq_true,
      decide_eq_true_eq] at valid
    obtain ⟨⟨⟨on, reads⟩, bound⟩, typed⟩ := valid
    obtain ⟨ids_eq, certificate, sameComposites, members⟩ := projectionFacts reads
    exact RouteStep.usizeProjectionWith (primitives := { primitives with call := frame.R })
      ids_eq certificate callee.functionNames frame.safe frame.keeps sameComposites members
      frame.run.compatibility (frame.scalarHeap on) shape (isUSizeType_sound typed) bound
      (rest ready.letDecl_next same)
  · rename_i _ _ shape
    simp only [RouteWitness.plainCheck, shape, Bool.and_eq_true] at valid
    obtain ⟨⟨⟨layer, header⟩, boxing⟩, order⟩ := valid
    obtain ⟨⟨includes⟩, _⟩ := Option.isSome_iff_exists.mp layer
    obtain ⟨⟨header⟩, _⟩ := Option.isSome_iff_exists.mp header
    obtain ⟨⟨boxing⟩, _⟩ := Option.isSome_iff_exists.mp boxing
    obtain ⟨⟨little⟩, _⟩ := Option.isSome_iff_exists.mp order
    exact RouteStep.boxWith (primitives := { primitives with call := frame.R })
      ⟨frame.run.programInput, frame.run.directContext_eq, callee.functionNames⟩
      includes (fun type => Classical.choice (header type)) ⟨boxing.box, boxing.unbox⟩
      little frame.safe frame.keeps (by decide) shape (rest ready.letDecl_next same)
  · cases valid

/-- A write changes the object in place and binds no new variable. -/
def storeNext? : Code .impure → Option (Code .impure)
  | .setTag _ _ k | .sset _ _ _ _ _ k | .uset _ _ _ k => some k
  | _ => none

/-- Run a tag, scalar or machine-word update before a table call. The ordinary
route checks the setter, layout and alignment. The continuation uses the same
table and join environment, with the updated memory. -/
theorem store {code : Code .impure}
    (valid : RouteWitness.plainCheck profile callee drops scalars closures code = true)
    (after : storeNext? code = some next) (rest : frame.Runs fieldReads next ambient) :
    frame.Runs fieldReads code ambient := by
  have environment : ErasedLetProgramEnvironment certified program runtime callee.declaration
      callee.directContext callee.lowered.function :=
    ⟨frame.run.programInput, frame.run.directContext_eq, callee.functionNames⟩
  intro _ _ ready _ _ same _
  cases code with
  | setTag =>
    obtain rfl := Option.some.inj after
    simp only [RouteWitness.plainCheck, Bool.and_eq_true] at valid
    obtain ⟨⟨includes⟩, _⟩ := Option.isSome_iff_exists.mp valid.1
    obtain ⟨⟨⟨header⟩⟩, _⟩ := Option.isSome_iff_exists.mp valid.2
    exact RouteStep.setTagWith (primitives := { primitives with call := frame.R })
      environment includes frame.keeps header (rest (by cases ready; assumption) same)
  | sset =>
    obtain rfl := Option.some.inj after
    simp only [RouteWitness.plainCheck, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨⟨⟨layer, setters⟩, order⟩, fit⟩, aligned⟩ := valid
    obtain ⟨⟨includes⟩, _⟩ := Option.isSome_iff_exists.mp layer
    obtain ⟨setters, _⟩ := Option.isSome_iff_exists.mp setters
    obtain ⟨⟨littleEndian⟩, _⟩ := Option.isSome_iff_exists.mp order
    exact RouteStep.scalarSetWith (primitives := { primitives with call := frame.R })
      environment includes frame.keeps setters littleEndian fit aligned
      (rest (by cases ready; assumption) same)
  | uset =>
    obtain rfl := Option.some.inj after
    simp only [RouteWitness.plainCheck, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨includes⟩, _⟩ := Option.isSome_iff_exists.mp valid.1.1
    obtain ⟨setters, _⟩ := Option.isSome_iff_exists.mp valid.1.2
    exact RouteStep.usizeSetWith (primitives := { primitives with call := frame.R })
      environment includes frame.keeps setters valid.2 (rest (by cases ready; assumption) same)
  | _ => cases after

/-- Keep a fresh constructor private until the whole checked prefix has
initialized its scalar fields. The ordinary and table routes use the same
mask and the same test for any intervening heap unboxes. -/
theorem fill {suffix : Code .impure}
    (found : RouteWitness.fillNext? profile scalars d next = some suffix)
    (rest : frame.Runs fieldReads suffix ambient) :
    frame.Runs fieldReads (.let d next) ambient := by
  have environment : ErasedLetProgramEnvironment certified program runtime callee.declaration
      callee.directContext callee.lowered.function :=
    ⟨frame.run.programInput, frame.run.directContext_eq, callee.functionNames⟩
  intro _ _ ready _ _ same _
  refine RouteWitness.fillNext?_elim (other := { primitives with call := frame.R })
    rfl found fun ctor header layer setters little shape reference path => ?_
  rcases path with chain | ⟨_, support, helpers, chain⟩
  · exact RouteStep.filledWith (primitives := { primitives with call := frame.R })
      environment layer frame.keeps ctor header setters little shape reference chain frame.safe
      (by decide) (rest (chain.returns ready.letDecl_next) same)
  · exact RouteStep.beginFillWith (primitives := { primitives with call := frame.R })
      environment ctor header shape reference frame.safe (by decide)
      (RouteStep.fillPathWith environment frame.safe (fun _ => support) layer frame.keeps setters
        little helpers (fun _ => frame.scalarHeap) chain (rest (chain.returns ready.letDecl_next) same))

end BodyFrame

end CertiLean.CompCert.V318.Concrete.Runtime
