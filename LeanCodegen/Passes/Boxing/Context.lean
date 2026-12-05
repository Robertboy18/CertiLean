/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Passes.Boxing.Relation

/-!
# Local contexts for the explicit-boxing simulation

How source locals and their target representatives are tracked while generated casts
run. An `ExplicitValueBinding` pairs a source local with the target local that
represents it and records the source and target types separately. `ExplicitValueContext`
is a list of such bindings, and `State.RelatedValues` requires each binding to hold
related values. Lemmas cover target-only allocation, paired and target-only writes, and
freshness (`ExplicitValueContext.FreshFor`).

Single casts and ordered argument-cast plans preserve target well-formedness, existing
heap cells, the heap correspondences and related values. They also have executions for
ready inputs: `ExplicitArgsPlan.ConstructorReady`
(every constructor field cast to `tobject`, with the paired constructor-let simulation)
and `ExplicitArgsPlan.CallReady` (arguments related at callee representations by
`ExplicitCallValuesRelation`). The last part tracks source-side case typing through
these contexts (`ExplicitValueContext.SourceCaseTyped`,
`ExplicitCastPlan.CaseCompatible`) and proves that related values give the same case-tag
observation.
-/

namespace LeanCodegen

open Lean

open Lean.Compiler.LCNF

namespace Runtime

/--
One source local and the target local that represents it.

`sourceType` records the logical source value's impure type independently of
`targetType`. The distinction matters for generated cast aliases: the source
local remains a scalar while the target local may carry its boxed object
representation. Bindings that do not change representation inherit the target
type by default.
-/
structure ExplicitValueBinding where
  sourceId : FVarId
  targetId : FVarId
  targetType : Expr
  sourceType : Expr := targetType

/-- A context of the explicit-boxing simulation: a list of `ExplicitValueBinding`s, each pairing a source local with
its target representative. -/
abbrev ExplicitValueContext := List ExplicitValueBinding

/--
Every source local in the context has a related value in the corresponding
target local.
-/
def State.RelatedValues
    (byteOrder : ByteOrder)
    (source target : State)
    (embedding : AddressEmbedding sourceNext targetNext)
    (context : ExplicitValueContext) : Prop :=
  ∀ binding ∈ context,
    ∃ sourceValue targetValue,
      source.read binding.sourceId = some sourceValue ∧
      target.read binding.targetId = some targetValue ∧
      ExplicitValueRelation byteOrder target embedding
        binding.targetType sourceValue targetValue

/-- The empty context has related values in every pair of states. -/
theorem State.RelatedValues.nil
    (byteOrder : ByteOrder)
    (source target : State)
    (embedding : AddressEmbedding sourceNext targetNext) :
    source.RelatedValues byteOrder target embedding [] := by
  intro binding hmem
  nomatch hmem

/-- If the source local of `binding` reads a value related by `ExplicitValueRelation` at `binding.targetType` to the
value its target local reads, and `context` has related values, then `binding :: context` has related values. -/
theorem State.RelatedValues.cons
    {byteOrder : ByteOrder}
    {source target : State}
    {sourceNext targetNext : Address}
    {embedding : AddressEmbedding sourceNext targetNext}
    {binding : ExplicitValueBinding}
    {sourceValue targetValue : Value}
    {context : ExplicitValueContext}
    (hhead :
      source.read binding.sourceId = some sourceValue)
    (htarget :
      target.read binding.targetId = some targetValue)
    (hrelation :
      ExplicitValueRelation byteOrder target embedding
        binding.targetType sourceValue targetValue)
    (htail :
      source.RelatedValues byteOrder target embedding context) :
    source.RelatedValues byteOrder target embedding
      (binding :: context) := by
  intro candidate hmem
  rcases List.mem_cons.mp hmem with hcandidate | hcandidate
  · subst candidate
    exact
      ⟨sourceValue, targetValue, hhead, htarget, hrelation⟩
  · exact htail candidate hcandidate

/-- Existing bindings are fresh for a paired source and target local write. -/
def ExplicitValueContext.FreshFor
    (context : ExplicitValueContext)
    (sourceId targetId : FVarId) : Prop :=
  ∀ binding ∈ context,
    binding.sourceId.name ≠ sourceId.name ∧
      binding.targetId.name ≠ targetId.name

/--
Paired local writes preserve every fresh binding and install one new related
binding.
-/
theorem State.RelatedValues.writePair
    {byteOrder : ByteOrder}
    {source target : State}
    {sourceNext targetNext : Address}
    {embedding : AddressEmbedding sourceNext targetNext}
    {context : ExplicitValueContext}
    {sourceId targetId : FVarId}
    {sourceType targetType : Expr}
    {sourceValue targetValue : Value}
    (hrelated :
      source.RelatedValues byteOrder target embedding context)
    (hfresh :
      ExplicitValueContext.FreshFor context sourceId targetId)
    (hvalue :
      ExplicitValueRelation byteOrder target embedding
        targetType sourceValue targetValue) :
    (source.write sourceId sourceValue).RelatedValues byteOrder
      (target.write targetId targetValue) embedding
      ({
        sourceId := sourceId
        targetId := targetId
        targetType := targetType
        sourceType := sourceType
      } :: context) := by
  apply State.RelatedValues.cons
    (sourceValue := sourceValue)
    (targetValue := targetValue)
  · simp [State.write, State.read]
  · simp [State.write, State.read]
  · exact hvalue.writeTarget targetId targetValue
  · intro binding hmem
    obtain
        ⟨oldSourceValue, oldTargetValue, hsourceRead,
          htargetRead, hold⟩ :=
      hrelated binding hmem
    obtain ⟨hsourceFresh, htargetFresh⟩ :=
      hfresh binding hmem
    exact
      ⟨oldSourceValue, oldTargetValue,
        (State.read_write_of_name_ne source sourceId
          binding.sourceId sourceValue hsourceFresh).trans hsourceRead,
        (State.read_write_of_name_ne target targetId
          binding.targetId targetValue htargetFresh).trans htargetRead,
        hold.writeTarget targetId targetValue⟩

/-- A fresh target-only local write preserves every existing binding. -/
theorem State.RelatedValues.writeTarget
    {byteOrder : ByteOrder}
    {source target : State}
    {sourceNext targetNext : Address}
    {embedding : AddressEmbedding sourceNext targetNext}
    {context : ExplicitValueContext}
    {targetId : FVarId}
    {targetValue : Value}
    (hrelated :
      source.RelatedValues byteOrder target embedding context)
    (hfresh :
      ∀ binding ∈ context,
        binding.targetId.name ≠ targetId.name) :
    source.RelatedValues byteOrder
      (target.write targetId targetValue) embedding context := by
  intro binding hmem
  obtain
      ⟨sourceValue, oldTargetValue, hsourceRead,
        htargetRead, hvalue⟩ :=
    hrelated binding hmem
  exact
    ⟨sourceValue, oldTargetValue, hsourceRead,
      (State.read_write_of_name_ne target targetId
        binding.targetId targetValue (hfresh binding hmem)).trans
          htargetRead,
      hvalue.writeTarget targetId targetValue⟩

/-- A `BoxEvaluation` never decreases the next free address of the state. -/
theorem BoxEvaluation.next_mono
    (hbox :
      BoxEvaluation byteOrder type input state state' result) :
    state.next ≤ state'.next := by
  cases hbox <;> simp [State.allocate]

/-- An evaluation of an `ExplicitCastPlan` never decreases the next free address of the state. -/
theorem ExplicitCastPlan.Evaluation.next_mono
    (hevaluation :
      ExplicitCastPlan.Evaluation byteOrder plan
        state finalState output) :
    state.next ≤ finalState.next := by
  cases hevaluation with
  | identity =>
      exact Nat.le_refl _
  | box _ hbox =>
      exact hbox.next_mono
  | unbox =>
      exact Nat.le_refl _

/-- A generated cast preserves every target heap cell that existed before it. -/
theorem ExplicitCastPlan.Evaluation.preserves_heap
    (hevaluation :
      ExplicitCastPlan.Evaluation byteOrder plan
        state finalState output)
    (hstate :
      state.WellFormed RuntimeLimits.lean64) :
    ∀ address object,
      state.heap address = some object →
        finalState.heap address = some object := by
  intro address object hlookup
  cases hevaluation with
  | identity =>
      exact hlookup
  | box _ hbox =>
      simpa [State.write] using
        hbox.preserves_heap hstate address object hlookup
  | unbox =>
      simpa [State.write] using hlookup

/--
A generated cast preserves the exhaustive mapped source heap while extending
only the target bound of the address embedding.
-/
theorem ExplicitCastPlan.Evaluation.preserves_explicitHeapCorrespondence
    {byteOrder : ByteOrder}
    {source target finalTarget : State}
    {earlier : AddressEmbedding source.next target.next}
    {later : AddressEmbedding source.next finalTarget.next}
    {sourceId castId : FVarId}
    {sourceType expectedType : Expr}
    {plan :
      ExplicitCastPlan sourceId castId sourceType expectedType}
    {output : Value}
    (hevaluation :
      ExplicitCastPlan.Evaluation byteOrder plan
        target finalTarget output)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (hextends : earlier.Extends later)
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target earlier) :
    ExplicitHeapCorrespondence byteOrder source finalTarget later :=
  hcorrespondence.transportTarget hextends
    (hevaluation.preserves_heap htarget)

/--
One fixed cast simulates the same logical source scalar.

The target may allocate a boxing object, so the result includes an embedding
with a larger target bound. The address map itself is unchanged.
-/
theorem ExplicitCastPlan.scalar_simulation_exists
    {byteOrder : ByteOrder}
    {sourceNext : Address}
    {target : State}
    {embedding : AddressEmbedding sourceNext target.next}
    {sourceId castId : FVarId}
    {sourceType expectedType : Expr}
    {plan :
      ExplicitCastPlan sourceId castId sourceType expectedType}
    {scalar : Scalar}
    {input : Value}
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (hread :
      target.read sourceId = some input)
    (hsource :
      ExplicitValueRelation byteOrder target embedding
        sourceType (.scalar scalar) input)
    (hcompatible :
      plan.ScalarCompatible scalar) :
    ∃ finalState output,
      ∃ finalEmbedding :
          AddressEmbedding sourceNext finalState.next,
      ExplicitCastPlan.Evaluation byteOrder plan
        target finalState output ∧
      embedding.Extends finalEmbedding ∧
      finalState.WellFormed RuntimeLimits.lean64 ∧
      ExplicitValueRelation byteOrder finalState finalEmbedding
        expectedType (.scalar scalar) output := by
  cases hsource with
  | scalar hrepresentation =>
      obtain
          ⟨finalState, output, hevaluation,
            hrepresentation'⟩ :=
        plan.scalar_evaluation_exists
          hread hrepresentation hcompatible
      let finalEmbedding :=
        embedding.weakenTarget hevaluation.next_mono
      exact
        ⟨finalState, output, finalEmbedding,
          hevaluation,
          embedding.weakenTarget_extends
            hevaluation.next_mono,
          hevaluation.preserves_wellFormed htarget,
          .scalar hrepresentation'⟩

/--
Executing a generated cast transports any existing related value through the
target state change and the enlarged address embedding.
-/
theorem ExplicitCastPlan.Evaluation.preserves_explicitValueRelation
    {byteOrder : ByteOrder}
    {sourceNext : Address}
    {state finalState : State}
    {earlier : AddressEmbedding sourceNext state.next}
    {later : AddressEmbedding sourceNext finalState.next}
    {sourceId castId : FVarId}
    {sourceType expectedType : Expr}
    {plan :
      ExplicitCastPlan sourceId castId sourceType expectedType}
    {output sourceValue targetValue : Value}
    {targetType : Expr}
    (hevaluation :
      ExplicitCastPlan.Evaluation byteOrder plan
        state finalState output)
    (hstate :
      state.WellFormed RuntimeLimits.lean64)
    (hextends : earlier.Extends later)
    (hrelation :
      ExplicitValueRelation byteOrder state earlier
        targetType sourceValue targetValue) :
    ExplicitValueRelation byteOrder finalState later
      targetType sourceValue targetValue := by
  cases hrelation with
  | tagged =>
      exact .tagged _
  | heap address =>
      simpa [hextends.toTarget_eq address] using
        (ExplicitValueRelation.heap
          (byteOrder := byteOrder)
          (target := finalState)
          (embedding := later)
          (targetType := targetType)
          address)
  | scalar hrepresentation =>
      exact .scalar
        (hevaluation.preserves_scalarRepresentation
          hstate hrepresentation)

/--
No destination written by a target cast aliases a target local already
tracked by the source-to-target context.
-/
def ExplicitCastPlan.FreshForValueContext
    {sourceId castId : FVarId}
    {sourceType expectedType : Expr}
    (plan :
      ExplicitCastPlan sourceId castId sourceType expectedType)
    (context : ExplicitValueContext) : Prop :=
  ∀ binding ∈ context,
    ∀ writeId,
      plan.writeId? = some writeId →
        binding.targetId.name ≠ writeId.name

/--
A generated cast preserves every fresh source-to-target local binding.
-/
theorem ExplicitCastPlan.Evaluation.preserves_relatedValues
    {byteOrder : ByteOrder}
    {source target finalTarget : State}
    {sourceNext : Address}
    {earlier : AddressEmbedding sourceNext target.next}
    {later : AddressEmbedding sourceNext finalTarget.next}
    {sourceId castId : FVarId}
    {sourceType expectedType : Expr}
    {plan :
      ExplicitCastPlan sourceId castId sourceType expectedType}
    {output : Value}
    {context : ExplicitValueContext}
    (hevaluation :
      ExplicitCastPlan.Evaluation byteOrder plan
        target finalTarget output)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (hextends : earlier.Extends later)
    (hrelated :
      source.RelatedValues byteOrder target earlier context)
    (hfresh :
      plan.FreshForValueContext context) :
    source.RelatedValues byteOrder finalTarget later context := by
  intro binding hmem
  obtain
      ⟨sourceValue, targetValue, hsourceRead,
        htargetRead, hrelation⟩ :=
    hrelated binding hmem
  have htargetRead' :
      finalTarget.read binding.targetId = some targetValue :=
    (hevaluation.preserves_read fun writeId hwrite =>
      hfresh binding hmem writeId hwrite).trans htargetRead
  exact
    ⟨sourceValue, targetValue, hsourceRead, htargetRead',
      hevaluation.preserves_explicitValueRelation
        htarget hextends hrelation⟩

/--
Executing one scalar cast extends a related-local context with the generated
target representation of the unchanged source scalar.
-/
theorem ExplicitCastPlan.relatedValues_evaluation_exists
    {byteOrder : ByteOrder}
    {source target : State}
    {sourceNext : Address}
    {embedding : AddressEmbedding sourceNext target.next}
    {logicalSourceId sourceId castId : FVarId}
    {sourceType expectedType : Expr}
    {plan :
      ExplicitCastPlan sourceId castId sourceType expectedType}
    {scalar : Scalar}
    {input : Value}
    {context : ExplicitValueContext}
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (hrelated :
      source.RelatedValues byteOrder target embedding context)
    (hsourceRead :
      source.read logicalSourceId = some (.scalar scalar))
    (htargetRead :
      target.read sourceId = some input)
    (hsourceRelation :
      ExplicitValueRelation byteOrder target embedding
        sourceType (.scalar scalar) input)
    (hcompatible :
      plan.ScalarCompatible scalar)
    (hfresh :
      plan.FreshForValueContext context) :
    ∃ finalTarget output,
      ∃ finalEmbedding :
          AddressEmbedding sourceNext finalTarget.next,
        ExplicitCastPlan.Evaluation byteOrder plan
          target finalTarget output ∧
        embedding.Extends finalEmbedding ∧
        finalTarget.WellFormed RuntimeLimits.lean64 ∧
        source.RelatedValues byteOrder finalTarget finalEmbedding
          ({
            sourceId := logicalSourceId
            targetId := plan.outputId
            targetType := expectedType
            sourceType := sourceType
          } :: context) := by
  obtain
      ⟨finalTarget, output, finalEmbedding, hevaluation,
        hextends, hfinal, houtput⟩ :=
    plan.scalar_simulation_exists
      htarget htargetRead hsourceRelation hcompatible
  have htail :=
    hevaluation.preserves_relatedValues
      htarget hextends hrelated hfresh
  exact
    ⟨finalTarget, output, finalEmbedding, hevaluation,
      hextends, hfinal,
      htail.cons hsourceRead hevaluation.output_read houtput⟩

/-- One argument cast preserves target well-formedness. -/
theorem ExplicitArgCast.Evaluation.preserves_wellFormed
    {cast : ExplicitArgCast}
    (hevaluation :
      ExplicitArgCast.Evaluation byteOrder cast
        state finalState)
    (hstate :
      state.WellFormed RuntimeLimits.lean64) :
    finalState.WellFormed RuntimeLimits.lean64 := by
  cases cast with
  | erased =>
      simp only [ExplicitArgCast.Evaluation] at hevaluation
      subst finalState
      exact hstate
  | fvar =>
      simp only [ExplicitArgCast.Evaluation] at hevaluation
      obtain ⟨output, hevaluation⟩ := hevaluation
      exact hevaluation.preserves_wellFormed hstate

/-- One argument cast preserves every pre-existing target heap cell. -/
theorem ExplicitArgCast.Evaluation.preserves_heap
    {cast : ExplicitArgCast}
    (hevaluation :
      ExplicitArgCast.Evaluation byteOrder cast
        state finalState)
    (hstate :
      state.WellFormed RuntimeLimits.lean64) :
    ∀ address object,
      state.heap address = some object →
        finalState.heap address = some object := by
  cases cast with
  | erased =>
      simp only [ExplicitArgCast.Evaluation] at hevaluation
      subst finalState
      intro address object hlookup
      exact hlookup
  | fvar =>
      simp only [ExplicitArgCast.Evaluation] at hevaluation
      obtain ⟨output, hevaluation⟩ := hevaluation
      exact hevaluation.preserves_heap hstate

/-- Ordered argument casts preserve every pre-existing target heap cell. -/
theorem ExplicitArgsPlan.Evaluation.preserves_heap
    (hevaluation :
      ExplicitArgsPlan.Evaluation byteOrder plan
        state finalState)
    (hstate :
      state.WellFormed RuntimeLimits.lean64) :
    ∀ address object,
      state.heap address = some object →
        finalState.heap address = some object := by
  induction hevaluation with
  | nil =>
      intro address object hlookup
      exact hlookup
  | cons _ hhead htail ih =>
      intro address object hlookup
      have hmiddle :=
        hhead.preserves_heap hstate address object hlookup
      exact ih (hhead.preserves_wellFormed hstate)
        address object hmiddle

/--
Constructor arguments ready for source-to-target execution.

Every target field is explicitly cast to `tobject`. Identity casts cover
already-object values, while the scalar constructor covers the concrete
boxing path. The resulting context is threaded into later arguments so their
generated locals can be checked for freshness.
-/
inductive ExplicitArgsPlan.ConstructorReady (source : State) :
    ExplicitArgsPlan →
      ExplicitValueContext → ExplicitValueContext → Prop where
  | nil :
      ConstructorReady source [] context context
  | erased
      (htail :
        ConstructorReady source casts context finalContext) :
      ConstructorReady source
        (.erased ImpureType.tobject :: casts)
        context finalContext
  | identity
      (hsourceRead :
        source.read sourceId = some sourceValue)
      (hsourceBelow :
        sourceValue.ReferencesBelow source.next)
      (hbinding :
        ({
          sourceId := sourceId
          targetId := sourceId
          targetType := sourceType
        } : ExplicitValueBinding) ∈ context)
      (htail :
        ConstructorReady source casts
          ({
            sourceId := sourceId
            targetId := sourceId
            targetType := ImpureType.tobject
            sourceType := sourceType
          } :: context)
          finalContext) :
      ConstructorReady source
        (.fvar sourceId castId sourceType ImpureType.tobject
          (.identity hequivalent) :: casts)
        context finalContext
  | scalar
      (hsourceRead :
        source.read sourceId = some (.scalar scalar))
      (hbinding :
        ({
          sourceId := sourceId
          targetId := sourceId
          targetType := sourceType
        } : ExplicitValueBinding) ∈ context)
      (hcompatible :
        castPlan.ScalarCompatible scalar)
      (hfresh :
        castPlan.FreshForValueContext context)
      (htail :
        ConstructorReady source casts
          ({
            sourceId := sourceId
            targetId := castPlan.outputId
            targetType := ImpureType.tobject
            sourceType := sourceType
          } :: context)
          finalContext) :
      ConstructorReady source
        (.fvar sourceId castId sourceType ImpureType.tobject
          castPlan :: casts)
        context finalContext

/-- Ordered argument casts transport an existing related value to the end. -/
theorem ExplicitArgsPlan.Evaluation.preserves_explicitValueRelation
    {byteOrder : ByteOrder}
    {sourceNext : Address}
    {target finalTarget : State}
    {earlier : AddressEmbedding sourceNext target.next}
    {later : AddressEmbedding sourceNext finalTarget.next}
    {plan : ExplicitArgsPlan}
    {sourceValue targetValue : Value}
    {targetType : Expr}
    (hevaluation :
      ExplicitArgsPlan.Evaluation byteOrder plan
        target finalTarget)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (hextends :
      earlier.Extends later)
    (hrelation :
      ExplicitValueRelation byteOrder target earlier
        targetType sourceValue targetValue) :
    ExplicitValueRelation byteOrder finalTarget later
      targetType sourceValue targetValue :=
  hrelation.transport hextends
    (hevaluation.preserves_heap htarget)

/--
Constructor-ready arguments execute left to right and produce related source
and target field lists over the real argument semantics.
-/
theorem ExplicitArgsPlan.ConstructorReady.evaluation_exists
    {primitives : Primitives}
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    {plan : ExplicitArgsPlan}
    {context finalContext : ExplicitValueContext}
    (hready :
      ExplicitArgsPlan.ConstructorReady source plan
        context finalContext)
    (hfresh :
      ExplicitArgsPlan.FreshOutputs plan)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (hrelated :
      source.RelatedValues primitives.byteOrder target embedding context)
    (hcorrespondence :
      ExplicitHeapCorrespondence primitives.byteOrder source target embedding) :
    ∃ finalTarget,
      ∃ finalEmbedding :
          AddressEmbedding source.next finalTarget.next,
      ∃ sourceFields targetFields,
        ExplicitArgsPlan.Evaluation primitives.byteOrder plan
          target finalTarget ∧
        embedding.Extends finalEmbedding ∧
        finalTarget.WellFormed RuntimeLimits.lean64 ∧
        source.RelatedValues primitives.byteOrder finalTarget finalEmbedding
          finalContext ∧
        ExplicitHeapCorrespondence primitives.byteOrder source
          finalTarget finalEmbedding ∧
        EvalArgs (model primitives.withConcreteBoxing)
          source plan.sourceArgs sourceFields ∧
        EvalArgs (model primitives.withConcreteBoxing)
          finalTarget plan.outputArgs targetFields ∧
        ValuesReferenceBelow source.next sourceFields ∧
        ExplicitObjectValuesRelation primitives.byteOrder finalTarget
          finalEmbedding sourceFields targetFields := by
  induction hready generalizing target embedding with
  | nil =>
      refine ⟨target, embedding, [], [], ?_⟩
      constructor
      · exact .nil
      constructor
      · exact .refl embedding
      constructor
      · exact htarget
      constructor
      · exact hrelated
      constructor
      · exact hcorrespondence
      constructor
      · exact .nil
      constructor
      · exact .nil
      constructor
      · intro value hmem
        nomatch hmem
      · exact ExplicitObjectValuesRelation.nil
  | erased htail ih =>
      rcases hfresh with ⟨htailFresh, _⟩
      obtain
          ⟨finalTarget, finalEmbedding, sourceFields,
            targetFields, hevaluation, hextends, hfinal,
            hfinalRelated, hfinalHeap, hsourceArgs,
            htargetArgs, hsourceFields, hfields⟩ :=
        ih htailFresh htarget hrelated hcorrespondence
      exact
        ⟨finalTarget, finalEmbedding,
          Value.erased :: sourceFields,
          Value.erased :: targetFields,
          .cons (.erased _) rfl hevaluation,
          hextends, hfinal, hfinalRelated, hfinalHeap,
          .cons .erased hsourceArgs,
          .cons .erased htargetArgs,
          by
            intro value hmem
            rcases List.mem_cons.mp hmem with hvalue | hvalue
            · subst value
              trivial
            · exact hsourceFields value hvalue,
          .cons (.tagged 0) hfields⟩
  | @identity sourceId sourceValue context sourceType casts
      finalContext castId hequivalent hsourceRead hsourceBelow
      hbinding htail ih =>
      rcases hfresh with ⟨htailFresh, hheadFresh⟩
      obtain
          ⟨sourceValue, targetValue, hsourceRead',
            htargetRead, hinputRelation⟩ :=
        hrelated _ hbinding
      have hsourceValue : sourceValue = _ :=
        Option.some.inj (hsourceRead'.symm.trans hsourceRead)
      subst sourceValue
      have houtputRelation :=
        hinputRelation.of_typesEquivalent hequivalent
      have hmiddleRelated :
          source.RelatedValues primitives.byteOrder target embedding
            ({
              sourceId := sourceId
              targetId := sourceId
              targetType := ImpureType.tobject
              sourceType := sourceType
            } :: context) :=
        hrelated.cons hsourceRead htargetRead houtputRelation
      obtain
          ⟨finalTarget, finalEmbedding, sourceFields,
            targetFields, htailEvaluation, hextends, hfinal,
            hfinalRelated, hfinalHeap, hsourceArgs,
            htargetArgs, hsourceFields, hfields⟩ :=
        ih htailFresh htarget hmiddleRelated hcorrespondence
      have htargetRead' :
          finalTarget.read sourceId = some targetValue :=
        (htailEvaluation.preserves_read
          (hheadFresh sourceId rfl)).trans htargetRead
      have houtputRelation' :=
        htailEvaluation.preserves_explicitValueRelation
          htarget hextends houtputRelation
      exact
        ⟨finalTarget, finalEmbedding,
          _ :: sourceFields, targetValue :: targetFields,
          .cons
            (.fvar _ _ _ _ (.identity hequivalent))
            ⟨targetValue, .identity htargetRead⟩
            htailEvaluation,
          hextends, hfinal, hfinalRelated, hfinalHeap,
          .cons (.fvar hsourceRead) hsourceArgs,
          .cons (.fvar htargetRead') htargetArgs,
          by
            intro value hmem
            rcases List.mem_cons.mp hmem with hvalue | hvalue
            · subst value
              exact hsourceBelow
            · exact hsourceFields value hvalue,
          .cons houtputRelation' hfields⟩
  | @scalar sourceId scalar context sourceType casts finalContext
      castId castPlan hsourceRead hbinding hcompatible
      hcontextFresh htail ih =>
      rcases hfresh with ⟨htailFresh, hheadFresh⟩
      obtain
          ⟨sourceValue, input, hsourceRead',
            htargetRead, hinputRelation⟩ :=
        hrelated _ hbinding
      cases Option.some.inj
        (hsourceRead'.symm.trans hsourceRead)
      obtain
          ⟨middleTarget, output, middleEmbedding,
            hheadEvaluation, hheadExtends, hmiddle,
            hmiddleRelated⟩ :=
        ExplicitCastPlan.relatedValues_evaluation_exists
          htarget hrelated hsourceRead htargetRead
            hinputRelation hcompatible hcontextFresh
      have hmiddleHeap :=
        hheadEvaluation.preserves_explicitHeapCorrespondence
          htarget hheadExtends hcorrespondence
      obtain
          ⟨finalTarget, finalEmbedding, sourceFields,
            targetFields, htailEvaluation, htailExtends,
            hfinal, hfinalRelated, hfinalHeap, hsourceArgs,
            htargetArgs, hsourceFields, hfields⟩ :=
        ih htailFresh hmiddle hmiddleRelated hmiddleHeap
      obtain
          ⟨headSource, headTarget, hheadSourceRead,
            hheadTargetRead, hheadRelation⟩ :=
        hmiddleRelated _
          (List.mem_cons_self)
      have hheadSource : headSource = .scalar scalar :=
        Option.some.inj
          (hheadSourceRead.symm.trans hsourceRead)
      subst headSource
      have hheadTarget : headTarget = output :=
        Option.some.inj
          (hheadTargetRead.symm.trans hheadEvaluation.output_read)
      subst headTarget
      have htargetRead' :
          finalTarget.read castPlan.outputId = some output :=
        (htailEvaluation.preserves_read
          (hheadFresh castPlan.outputId rfl)).trans
            hheadEvaluation.output_read
      have hheadRelation' :=
        htailEvaluation.preserves_explicitValueRelation
          hmiddle htailExtends hheadRelation
      exact
        ⟨finalTarget, finalEmbedding,
          .scalar scalar :: sourceFields,
          output :: targetFields,
          .cons
            (.fvar _ _ _ _ castPlan)
            ⟨output, hheadEvaluation⟩
            htailEvaluation,
          hheadExtends.trans htailExtends,
          hfinal, hfinalRelated, hfinalHeap,
          .cons (.fvar hsourceRead) hsourceArgs,
          .cons (.fvar htargetRead') htargetArgs,
          by
            intro value hmem
            rcases List.mem_cons.mp hmem with hvalue | hvalue
            · subst value
              trivial
            · exact hsourceFields value hvalue,
          .cons hheadRelation' hfields⟩

/--
Constructor-ready arguments of a constructor with no runtime field (`info.isScalar = true`)
simulate the real source and transformed declarations: after the argument evaluation, both `let`s
keep their states and yield the boxed scalar `.tagged info.cidx`, related to itself.
-/
theorem ExplicitArgsPlan.ConstructorReady.scalarConstructorLetSimulation_exists
    {primitives : Primitives}
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    {plan : ExplicitArgsPlan}
    {context finalContext : ExplicitValueContext}
    {info : CtorInfo}
    {sourceType targetType : Expr}
    (hargumentsReady :
      ExplicitArgsPlan.ConstructorReady source plan
        context finalContext)
    (hfresh :
      ExplicitArgsPlan.FreshOutputs plan)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (hrelated :
      source.RelatedValues primitives.byteOrder target embedding context)
    (hcorrespondence :
      ExplicitHeapCorrespondence primitives.byteOrder
        source target embedding)
    (scalar : info.isScalar = true) :
    ∃ finalTarget,
      ∃ finalEmbedding :
          AddressEmbedding source.next finalTarget.next,
        ExplicitArgsPlan.Evaluation primitives.byteOrder plan
          target finalTarget ∧
        embedding.Extends finalEmbedding ∧
        source.RelatedValues primitives.byteOrder
          finalTarget finalEmbedding finalContext ∧
        EvalLet (model primitives.withConcreteBoxing) source sourceType
          (.ctor info plan.sourceArgs.toArray) source (.tagged info.cidx) ∧
        EvalLet (model primitives.withConcreteBoxing) finalTarget targetType
          (.ctor info plan.outputArgs.toArray) finalTarget (.tagged info.cidx) ∧
        ExplicitValueRelation primitives.byteOrder finalTarget finalEmbedding
          ImpureType.tobject (.tagged info.cidx) (.tagged info.cidx) := by
  obtain
      ⟨finalTarget, finalEmbedding, _, _,
        hevaluation, hextends, _, hfinalRelated,
        _, hsourceArgs, htargetArgs, _, _⟩ :=
    hargumentsReady.evaluation_exists hfresh htarget
      hrelated hcorrespondence
  obtain ⟨sourceStep, targetStep, resultRelation⟩ :=
    ExplicitArgsPlan.scalarConstructorLetSimulation
      (embedding := finalEmbedding) (sourceType := sourceType) (targetType := targetType)
      hsourceArgs htargetArgs scalar
  exact
    ⟨finalTarget, finalEmbedding, hevaluation, hextends, hfinalRelated,
      sourceStep, targetStep, resultRelation⟩

/--
Pointwise source-to-target relation for an argument list.

The type list is the callee-side representation selected by
`castArgsIfNeededAux`.
-/
inductive ExplicitCallValuesRelation
    (byteOrder : ByteOrder)
    (target : State)
    (embedding : AddressEmbedding sourceNext targetNext) :
    List Expr → List Value → List Value → Prop where
  | nil :
      ExplicitCallValuesRelation byteOrder target embedding [] [] []
  | cons
      (hhead :
        ExplicitValueRelation byteOrder target embedding
          targetType sourceHead targetHead)
      (htail :
        ExplicitCallValuesRelation byteOrder target embedding
          targetTypes sourceTail targetTail) :
      ExplicitCallValuesRelation byteOrder target embedding
        (targetType :: targetTypes)
        (sourceHead :: sourceTail)
        (targetHead :: targetTail)

/--
Source-side readiness for the argument casts of a call.

Every source argument is read from the unchanged source state. Scalar
arguments carry the exact cast compatibility proof; identity arguments carry
the source-address bound needed by the external call contract.
-/
inductive ExplicitArgsPlan.CallReady (source : State) :
    ExplicitArgsPlan →
      ExplicitValueContext → ExplicitValueContext → Prop where
  | nil :
      CallReady source [] context context
  | erased
      (htail :
        CallReady source casts context finalContext) :
      CallReady source
        (.erased expectedType :: casts)
        context finalContext
  | identity
      (hsourceRead :
        source.read sourceId = some sourceValue)
      (hsourceBelow :
        sourceValue.ReferencesBelow source.next)
      (hbinding :
        ({
          sourceId := sourceId
          targetId := sourceId
          targetType := sourceType
        } : ExplicitValueBinding) ∈ context)
      (htail :
        CallReady source casts
          ({
            sourceId := sourceId
            targetId := sourceId
            targetType := expectedType
            sourceType := sourceType
          } :: context)
          finalContext) :
      CallReady source
        (.fvar sourceId castId sourceType expectedType
          (.identity hequivalent) :: casts)
        context finalContext
  | scalar
      (hsourceRead :
        source.read sourceId = some (.scalar scalar))
      (hbinding :
        ({
          sourceId := sourceId
          targetId := sourceId
          targetType := sourceType
        } : ExplicitValueBinding) ∈ context)
      (hcompatible :
        castPlan.ScalarCompatible scalar)
      (hfresh :
        castPlan.FreshForValueContext context)
      (htail :
        CallReady source casts
          ({
            sourceId := sourceId
            targetId := castPlan.outputId
            targetType := expectedType
            sourceType := sourceType
          } :: context)
          finalContext) :
      CallReady source
        (.fvar sourceId castId sourceType expectedType
          castPlan :: casts)
        context finalContext

/--
Call-ready arguments execute left to right and produce real source and target
argument evaluations related at every callee-side representation.
-/
theorem ExplicitArgsPlan.CallReady.evaluation_exists
    {primitives : Primitives}
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    {plan : ExplicitArgsPlan}
    {context finalContext : ExplicitValueContext}
    (hready :
      ExplicitArgsPlan.CallReady source plan context finalContext)
    (hfresh :
      ExplicitArgsPlan.FreshOutputs plan)
    (htarget :
      target.WellFormed RuntimeLimits.lean64)
    (hrelated :
      source.RelatedValues primitives.byteOrder target embedding context)
    (hcorrespondence :
      ExplicitHeapCorrespondence primitives.byteOrder source target embedding) :
    ∃ finalTarget,
      ∃ finalEmbedding :
          AddressEmbedding source.next finalTarget.next,
      ∃ sourceValues targetValues,
        ExplicitArgsPlan.Evaluation primitives.byteOrder plan
          target finalTarget ∧
        embedding.Extends finalEmbedding ∧
        finalTarget.WellFormed RuntimeLimits.lean64 ∧
        source.RelatedValues primitives.byteOrder
          finalTarget finalEmbedding finalContext ∧
        ExplicitHeapCorrespondence primitives.byteOrder source
          finalTarget finalEmbedding ∧
        EvalArgs (model primitives.withConcreteBoxing)
          source plan.sourceArgs sourceValues ∧
        EvalArgs (model primitives.withConcreteBoxing)
          finalTarget plan.outputArgs targetValues ∧
        ValuesReferenceBelow source.next sourceValues ∧
        ExplicitCallValuesRelation primitives.byteOrder finalTarget
          finalEmbedding plan.expectedTypes sourceValues targetValues := by
  induction hready generalizing target embedding with
  | nil =>
      refine
        ⟨target, embedding, [], [],
          .nil, .refl embedding, htarget, hrelated,
          hcorrespondence, .nil, .nil, ?_, ?_⟩
      · intro value hmem
        nomatch hmem
      · exact ExplicitCallValuesRelation.nil
  | erased htail ih =>
      rcases hfresh with ⟨htailFresh, _⟩
      obtain
          ⟨finalTarget, finalEmbedding, sourceValues,
            targetValues, hevaluation, hextends, hfinal,
            hfinalRelated, hfinalHeap, hsourceArgs,
            htargetArgs, hsourceValues, hvalues⟩ :=
        ih htailFresh htarget hrelated hcorrespondence
      exact
        ⟨finalTarget, finalEmbedding,
          Value.erased :: sourceValues,
          Value.erased :: targetValues,
          .cons (.erased _) rfl hevaluation,
          hextends, hfinal, hfinalRelated, hfinalHeap,
          .cons .erased hsourceArgs,
          .cons .erased htargetArgs,
          by
            intro value hmem
            rcases List.mem_cons.mp hmem with hvalue | hvalue
            · subst value
              trivial
            · exact hsourceValues value hvalue,
          .cons (.tagged 0) hvalues⟩
  | @identity sourceId sourceValue context sourceType casts
      expectedType finalContext castId hequivalent hsourceRead
      hsourceBelow hbinding htail ih =>
      rcases hfresh with ⟨htailFresh, hheadFresh⟩
      obtain
          ⟨sourceValue', targetValue, hsourceRead',
            htargetRead, hinputRelation⟩ :=
        hrelated _ hbinding
      have hsourceValueEq : sourceValue' = sourceValue :=
        Option.some.inj (hsourceRead'.symm.trans hsourceRead)
      subst sourceValue'
      have houtputRelation :=
        hinputRelation.of_typesEquivalent hequivalent
      have hmiddleRelated :
          source.RelatedValues primitives.byteOrder target embedding
            ({
              sourceId := sourceId
              targetId := sourceId
              targetType := expectedType
              sourceType := sourceType
            } :: context) :=
        hrelated.cons hsourceRead htargetRead houtputRelation
      obtain
          ⟨finalTarget, finalEmbedding, sourceValues,
            targetValues, htailEvaluation, hextends, hfinal,
            hfinalRelated, hfinalHeap, hsourceArgs,
            htargetArgs, hsourceValues, hvalues⟩ :=
        ih htailFresh htarget hmiddleRelated hcorrespondence
      have htargetRead' :
          finalTarget.read sourceId = some targetValue :=
        (htailEvaluation.preserves_read
          (hheadFresh sourceId rfl)).trans htargetRead
      have houtputRelation' :=
        htailEvaluation.preserves_explicitValueRelation
          htarget hextends houtputRelation
      exact
        ⟨finalTarget, finalEmbedding,
          sourceValue :: sourceValues,
          targetValue :: targetValues,
          .cons
            (.fvar _ _ _ _ (.identity hequivalent))
            ⟨targetValue, .identity htargetRead⟩
            htailEvaluation,
          hextends, hfinal, hfinalRelated, hfinalHeap,
          .cons (.fvar hsourceRead) hsourceArgs,
          .cons (.fvar htargetRead') htargetArgs,
          by
            intro value hmem
            rcases List.mem_cons.mp hmem with hvalue | hvalue
            · subst value
              exact hsourceBelow
            · exact hsourceValues value hvalue,
          .cons houtputRelation' hvalues⟩
  | @scalar sourceId scalar context sourceType casts expectedType
      finalContext castId castPlan hsourceRead hbinding
      hcompatible hcontextFresh htail ih =>
      rcases hfresh with ⟨htailFresh, hheadFresh⟩
      obtain
          ⟨sourceValue, input, hsourceRead',
            htargetRead, hinputRelation⟩ :=
        hrelated _ hbinding
      cases Option.some.inj
        (hsourceRead'.symm.trans hsourceRead)
      obtain
          ⟨middleTarget, output, middleEmbedding,
            hheadEvaluation, hheadExtends, hmiddle,
            hmiddleRelated⟩ :=
        ExplicitCastPlan.relatedValues_evaluation_exists
          htarget hrelated hsourceRead htargetRead
            hinputRelation hcompatible hcontextFresh
      have hmiddleHeap :=
        hheadEvaluation.preserves_explicitHeapCorrespondence
          htarget hheadExtends hcorrespondence
      obtain
          ⟨finalTarget, finalEmbedding, sourceValues,
            targetValues, htailEvaluation, htailExtends,
            hfinal, hfinalRelated, hfinalHeap, hsourceArgs,
            htargetArgs, hsourceValues, hvalues⟩ :=
        ih htailFresh hmiddle hmiddleRelated hmiddleHeap
      obtain
          ⟨headSource, headTarget, hheadSourceRead,
            hheadTargetRead, hheadRelation⟩ :=
        hmiddleRelated _ List.mem_cons_self
      have hheadSource : headSource = .scalar scalar :=
        Option.some.inj
          (hheadSourceRead.symm.trans hsourceRead)
      subst headSource
      have hheadTarget : headTarget = output :=
        Option.some.inj
          (hheadTargetRead.symm.trans hheadEvaluation.output_read)
      subst headTarget
      have htargetRead' :
          finalTarget.read castPlan.outputId = some output :=
        (htailEvaluation.preserves_read
          (hheadFresh castPlan.outputId rfl)).trans
            hheadEvaluation.output_read
      have hheadRelation' :=
        htailEvaluation.preserves_explicitValueRelation
          hmiddle htailExtends hheadRelation
      exact
        ⟨finalTarget, finalEmbedding,
          .scalar scalar :: sourceValues,
          output :: targetValues,
          .cons
            (.fvar _ _ _ _ castPlan)
            ⟨output, hheadEvaluation⟩
            htailEvaluation,
          hheadExtends.trans htailExtends,
          hfinal, hfinalRelated, hfinalHeap,
          .cons (.fvar hsourceRead) hsourceArgs,
          .cons (.fvar htargetRead') htargetArgs,
          by
            intro value hmem
            rcases List.mem_cons.mp hmem with hvalue | hvalue
            · subst value
              trivial
            · exact hsourceValues value hvalue,
          .cons hheadRelation' hvalues⟩

end Runtime

end LeanCodegen

namespace LeanCodegen

open Lean

open Lean.Compiler.LCNF

namespace Runtime

/--
Every logical source binding carries enough type information for a later case
observation. The target representation type is intentionally separate: a
generated cast alias can change only the target representation.
-/
def ExplicitValueContext.SourceCaseTyped
    (source : State) (context : ExplicitValueContext) : Prop :=
  ∀ binding ∈ context,
    ∃ sourceValue,
      source.read binding.sourceId = some sourceValue ∧
        sourceValue.CaseTypeCompatible binding.sourceType

/--
The context contains a logical source local at the indicated source type.

Target identifiers and target representation types are deliberately ignored:
generated aliases may change both while retaining the same logical source.
-/
def ExplicitValueContext.TracksSourceType
    (context : ExplicitValueContext)
    (sourceId : FVarId) (sourceType : Expr) : Prop :=
  ∃ binding ∈ context,
    binding.sourceId = sourceId ∧
      binding.sourceType = sourceType

/-- The empty context is `SourceCaseTyped` in every source state. -/
theorem ExplicitValueContext.SourceCaseTyped.nil
    (source : State) :
    ExplicitValueContext.SourceCaseTyped source [] := by
  intro binding hmem
  nomatch hmem

/-- If the source local of `binding` reads a value case-type compatible with `binding.sourceType` and `context` is
`SourceCaseTyped`, then so is `binding :: context`. -/
theorem ExplicitValueContext.SourceCaseTyped.cons
    (hread :
      source.read binding.sourceId = some sourceValue)
    (htyped :
      sourceValue.CaseTypeCompatible binding.sourceType)
    (htail :
      ExplicitValueContext.SourceCaseTyped source context) :
    ExplicitValueContext.SourceCaseTyped source
      (binding :: context) := by
  intro candidate hmem
  rcases List.mem_cons.mp hmem with hcandidate | hcandidate
  · subst candidate
    exact ⟨sourceValue, hread, htyped⟩
  · exact htail candidate hcandidate

/--
A fresh source-local write installs one case-typed value and preserves every
older binding.
-/
theorem ExplicitValueContext.SourceCaseTyped.write
    {source : State}
    {context : ExplicitValueContext}
    {sourceId targetId : FVarId}
    {sourceType targetType : Expr}
    {sourceValue : Value}
    (htyped :
      ExplicitValueContext.SourceCaseTyped source context)
    (hfresh :
      ExplicitValueContext.FreshFor context sourceId targetId)
    (hvalue :
      sourceValue.CaseTypeCompatible sourceType) :
    ExplicitValueContext.SourceCaseTyped
      (source.write sourceId sourceValue)
      ({
        sourceId := sourceId
        targetId := targetId
        targetType := targetType
        sourceType := sourceType
      } :: context) := by
  apply ExplicitValueContext.SourceCaseTyped.cons
    (sourceValue := sourceValue)
  · simp [State.write, State.read]
  · exact hvalue
  · intro binding hmem
    obtain ⟨oldValue, holdRead, holdTyped⟩ :=
      htyped binding hmem
    obtain ⟨hsourceFresh, _⟩ :=
      hfresh binding hmem
    exact
      ⟨oldValue,
        (State.read_write_of_name_ne source sourceId
          binding.sourceId sourceValue hsourceFresh).trans holdRead,
        holdTyped⟩

/-- Any state transition preserving tracked local reads preserves case typing. -/
theorem ExplicitValueContext.SourceCaseTyped.of_reads_eq
    {source finalSource : State}
    {context : ExplicitValueContext}
    (htyped :
      ExplicitValueContext.SourceCaseTyped source context)
    (hreads :
      ∀ binding ∈ context,
        finalSource.read binding.sourceId =
          source.read binding.sourceId) :
    ExplicitValueContext.SourceCaseTyped finalSource context := by
  intro binding hmem
  obtain ⟨sourceValue, hread, hvalue⟩ :=
    htyped binding hmem
  exact
    ⟨sourceValue, (hreads binding hmem).trans hread, hvalue⟩

/--
Recover the case typing of one concrete source read from a tracked logical
source/type pair.
-/
theorem ExplicitValueContext.SourceCaseTyped.of_tracksSourceType
    {source : State}
    {context : ExplicitValueContext}
    {sourceId : FVarId}
    {sourceType : Expr}
    {sourceValue : Value}
    (htyped :
      ExplicitValueContext.SourceCaseTyped source context)
    (htracks :
      context.TracksSourceType sourceId sourceType)
    (hread :
      source.read sourceId = some sourceValue) :
    sourceValue.CaseTypeCompatible sourceType := by
  obtain
      ⟨binding, hbinding, hsourceId, hsourceType⟩ :=
    htracks
  obtain ⟨trackedValue, htrackedRead, htrackedType⟩ :=
    htyped binding hbinding
  have hread' :
      source.read sourceId = some trackedValue := by
    simpa [hsourceId] using htrackedRead
  have hvalue : trackedValue = sourceValue :=
    Option.some.inj (hread'.symm.trans hread)
  subst trackedValue
  simpa [hsourceType] using htrackedType

/--
Static cast classification sufficient for generated case-tag observation.

Identity casts preserve the source type classification. Unboxing targets a
direct scalar case representation. A general boxing cast is excluded because
its allocated object header does not, without a stronger source-language
theorem, preserve an arbitrary source case tag.
-/
def ExplicitCastPlan.CaseCompatible
    {sourceId castId : FVarId}
    {sourceType targetType : Expr}
    (plan :
      ExplicitCastPlan sourceId castId sourceType targetType) : Prop :=
  match plan with
  | .identity _ => True
  | .box _ _ => False
  | .unbox _ _ => True

/--
Source case typing and a case-compatible cast entail the representation
condition used by the target case-tag theorem.
-/
theorem ExplicitCastPlan.CaseCompatible.caseRepresentation
    {sourceId castId : FVarId}
    {sourceType targetType : Expr}
    {plan :
      ExplicitCastPlan sourceId castId sourceType targetType}
    {sourceValue : Value}
    (hcompatible : plan.CaseCompatible)
    (htyped :
      sourceValue.CaseTypeCompatible sourceType) :
    sourceValue.CaseRepresentation targetType := by
  cases plan with
  | identity hequivalent =>
      exact
        (htyped.of_typesEquivalent hequivalent).caseRepresentation
  | box =>
      simp [ExplicitCastPlan.CaseCompatible] at hcompatible
  | unbox _ hexpected =>
      exact Or.inr hexpected

/--
Case-tag observation is preserved for related object values.

The source object-value premise excludes direct scalars, whose case-tag
observation is not represented by a constructor header after boxing.
-/
theorem ExplicitValueRelation.caseTag?_some_of_isObject
    {byteOrder : ByteOrder}
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    {targetType : Expr}
    {sourceValue targetValue : Value}
    {tag : Nat}
    (hrelation :
      ExplicitValueRelation byteOrder target embedding
        targetType sourceValue targetValue)
    (hsourceObject : sourceValue.IsObject)
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hsourceTag :
      sourceValue.caseTag? source = some tag) :
    targetValue.caseTag? target = some tag := by
  cases hrelation with
  | tagged =>
      exact hsourceTag
  | heap address =>
      cases hlookup : source.heap address with
      | none =>
          simp [Value.caseTag?, hlookup] at hsourceTag
      | some sourceObject =>
          obtain ⟨targetObject, htarget, hobjects⟩ :=
            hcorrespondence.relates address sourceObject hlookup
          have hsourceHeaderTag :
              sourceObject.header.tag = tag := by
            simpa [Value.caseTag?, hlookup] using hsourceTag
          have htargetHeaderTag :
              targetObject.header.tag = tag := by
            rw [hobjects.header_eq]
            exact hsourceHeaderTag
          simpa [Value.caseTag?, htarget] using htargetHeaderTag
  | scalar =>
      simp [Value.IsObject] at hsourceObject

/--
Case-tag observation is preserved for every representation used by
case lowering.

For object discriminators this is the mapped-header theorem above. For scalar
case types, `ScalarRepresentation.boxed` is impossible, and the direct branch
contains the identical scalar on both sides.
-/
theorem ExplicitValueRelation.caseTag?_some_of_caseRepresentation
    {byteOrder : ByteOrder}
    {source target : State}
    {embedding : AddressEmbedding source.next target.next}
    {targetType : Expr}
    {sourceValue targetValue : Value}
    {tag : Nat}
    (hrelation :
      ExplicitValueRelation byteOrder target embedding
        targetType sourceValue targetValue)
    (hrepresentation :
      sourceValue.CaseRepresentation targetType)
    (hcorrespondence :
      ExplicitHeapCorrespondence byteOrder source target embedding)
    (hsourceTag :
      sourceValue.caseTag? source = some tag) :
    targetValue.caseTag? target = some tag := by
  rcases hrepresentation with hsourceObject | htargetScalar
  · exact
      hrelation.caseTag?_some_of_isObject
        hsourceObject hcorrespondence hsourceTag
  · cases hrelation with
    | tagged =>
        exact hsourceTag
    | heap address =>
        apply
          (ExplicitValueRelation.heap
            (byteOrder := byteOrder)
            (target := target)
            (embedding := embedding)
            (targetType := targetType)
            address).caseTag?_some_of_isObject
            (by trivial) hcorrespondence
        exact hsourceTag
    | scalar hscalarRepresentation =>
        cases hscalarRepresentation with
        | direct =>
            simpa [Value.caseTag?] using hsourceTag
        | boxed htargetObject _ =>
            rw [htargetScalar] at htargetObject
            contradiction

end Runtime

end LeanCodegen
