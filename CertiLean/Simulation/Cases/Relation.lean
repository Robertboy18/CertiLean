/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Value

/-!
# Runtime refinement for case dispatch

The obligations that connect source LCNF case tags to the values consumed by generated
Clight `switch` and equality tests. `CaseRuntimeRefinement` bundles the state and object
relations with the case-value and operator obligations, and
`ExternalCaseRuntimeRefinement` adds the law needed only when `lean_obj_tag` resolves to
an external function. The representation part, `CaseValueRefinement`, is instantiated
concretely for tagged words and heap pointers through `ConcreteObjectCaseRelations`.

The remaining boundary obligations follow: the external contract and memory laws of
`lean_obj_tag`, and the CompCert operator contract for `sem_switch_arg`, `Cop.sem_cmp`
and `bool_val`, stated as unsigned laws and as LP64 laws in the exact case analysis of
CompCert 3.18, with the bridge from the LP64 form to the unsigned form. The
`ofComponents` constructors assemble both refinements from these parts, with round-trip
theorems and concrete instances.
-/

@[expose] public section

namespace CertiLean.EmitC.RuntimeRefinement

open CertiLean.CompCert.V318

open CertiLean.EmitC

/--
Semantic obligations connecting source LCNF case tags to the values consumed
by generated Clight `switch` and equality expressions.
-/
structure CaseRuntimeRefinement
    (rt : RuntimeModel)
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context) where
  StateRelation : rt.State → model.Memory → Prop
  ObjectValueRelation : rt.Value → model.Value → Prop
  ScalarValueRelation :
    rt.Value → model.Value → Clight.CType → Prop
  TagRelation : Nat → model.Value → Clight.CType → Prop
  scalarTag :
    ∀ {sourceState : rt.State}
      {sourceValue : rt.Value}
      {sourceTag : Nat}
      {targetValue : model.Value}
      {targetType : Clight.CType}
      {targetMemory : model.Memory},
      StateRelation sourceState targetMemory →
      ScalarValueRelation sourceValue targetValue targetType →
      rt.tag sourceValue sourceState = some sourceTag →
      TagRelation sourceTag targetValue targetType
  switchArgument :
    ∀ {sourceTag : Nat}
      {targetTag : model.Value}
      {type : Clight.CType},
      TagRelation sourceTag targetTag type →
      model.switchArgument targetTag type =
        some (Int.ofNat sourceTag)
  tagEquality :
    ∀ {sourceTag pivotTag : Nat}
      {targetTag conditionValue : model.Value}
      {tagType : Clight.CType}
      {targetMemory : model.Memory},
      EmittedNatLiteralSupported clightContext pivotTag →
      TagRelation sourceTag targetTag tagType →
      model.binary .equal
          targetTag tagType
          (emittedNatLiteralValue model clightContext pivotTag)
          (emittedNatLiteralClightExpr
            clightContext pivotTag).typeOf
          targetMemory =
        some conditionValue →
      model.boolValue conditionValue
          (ToClight.intType .signed) targetMemory =
        some (pivotTag == sourceTag)

/--
The additional runtime law needed only when `lean_obj_tag` is resolved as an
external function.

Complete programs resolve the pinned header definition as an
internal Clight function and therefore use `CaseRuntimeRefinement` directly.
-/
structure ExternalCaseRuntimeRefinement
    (rt : RuntimeModel)
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    extends CaseRuntimeRefinement rt model clightContext where
  objectTag :
    ∀ {sourceState : rt.State}
      {sourceValue : rt.Value}
      {sourceTag : Nat}
      {targetValue tagValue : model.Value}
      {targetMemory targetMemory' : model.Memory}
      {external : Clight.ExternalFunction}
      {trace : model.Trace},
      StateRelation sourceState targetMemory →
      ObjectValueRelation sourceValue targetValue →
      rt.tag sourceValue sourceState = some sourceTag →
      NamedExternal clightContext "lean_obj_tag" external →
      model.externalCall external [targetValue] targetMemory
        trace tagValue targetMemory' →
      StateRelation sourceState targetMemory' ∧
        TagRelation sourceTag tagValue leanObjTagResultType

/--
The representation part of case refinement, independent of runtime external
calls and CompCert operators.
-/
structure CaseValueRefinement
    (rt : RuntimeModel)
    (model : ClightSemantics.Model) where
  StateRelation : rt.State → model.Memory → Prop
  ObjectValueRelation : rt.Value → model.Value → Prop
  ScalarValueRelation :
    rt.Value → model.Value → Clight.CType → Prop
  TagRelation : Nat → model.Value → Clight.CType → Prop
  scalarTag :
    ∀ {sourceState : rt.State}
      {sourceValue : rt.Value}
      {sourceTag : Nat}
      {targetValue : model.Value}
      {targetType : Clight.CType}
      {targetMemory : model.Memory},
      StateRelation sourceState targetMemory →
      ScalarValueRelation sourceValue targetValue targetType →
      rt.tag sourceValue sourceState = some sourceTag →
      TagRelation sourceTag targetValue targetType

/--
The concrete scalar half of case-value refinement for the runtime
model. State and object-value relations remain parameters because they belong
to the separate heap/ABI refinement.
-/
def concreteCaseValueRefinement
    (primitives : Runtime.Primitives)
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (StateRelation : Runtime.State → model.Memory → Prop)
    (ObjectValueRelation :
      Runtime.Value → model.Value → Prop) :
    CaseValueRefinement (Runtime.model primitives) model where
  StateRelation := StateRelation
  ObjectValueRelation := ObjectValueRelation
  ScalarValueRelation :=
    ConcreteScalarCaseValueRelation model clightContext
  TagRelation :=
    ConcreteCaseTagRelation model clightContext
  scalarTag := by
    intro sourceState sourceValue sourceTag targetValue targetType
      targetMemory _ relation htag
    exact relation.tagRelation (Runtime.Value.caseTag?_of_readTag? htag)

/--
Source-state and object-value relations strong enough to justify the exact
unsigned result of `lean_obj_tag`.

The state relation exposes runtime well-formedness for heap-header tags. The
object relation exposes the separate range invariant for tagged immediates.
-/
structure ConcreteObjectCaseRelations
    (model : ClightSemantics.Model) where
  StateRelation : Runtime.State → model.Memory → Prop
  ObjectValueRelation :
    Runtime.Value → model.Value → Prop
  stateWellFormed :
    ∀ {sourceState : Runtime.State}
      {targetMemory : model.Memory},
      StateRelation sourceState targetMemory →
      sourceState.WellFormed RuntimeLimits.lean64
  objectTagBounded :
    ∀ {sourceValue : Runtime.Value}
      {targetValue : model.Value},
      ObjectValueRelation sourceValue targetValue →
      sourceValue.ObjectCaseTagBounded

/-- The `CaseValueRefinement` `concreteCaseValueRefinement` over the state and object relations of `relations`. -/
def ConcreteObjectCaseRelations.caseValueRefinement
    {model : ClightSemantics.Model}
    (relations : ConcreteObjectCaseRelations model)
    (primitives : Runtime.Primitives)
    (clightContext : ToClight.Context) :
    CaseValueRefinement (Runtime.model primitives) model :=
  concreteCaseValueRefinement primitives model clightContext
    relations.StateRelation relations.ObjectValueRelation

/--
The ABI and memory obligation for the emitted `lean_obj_tag` external call.
-/
structure ObjectTagExternalContract
    (rt : RuntimeModel)
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (values : CaseValueRefinement rt model) where
  call :
    ∀ {sourceState : rt.State}
      {sourceValue : rt.Value}
      {sourceTag : Nat}
      {targetValue tagValue : model.Value}
      {targetMemory targetMemory' : model.Memory}
      {external : Clight.ExternalFunction}
      {trace : model.Trace},
      values.StateRelation sourceState targetMemory →
      values.ObjectValueRelation sourceValue targetValue →
      rt.tag sourceValue sourceState = some sourceTag →
      NamedExternal clightContext "lean_obj_tag" external →
      model.externalCall external [targetValue] targetMemory
        trace tagValue targetMemory' →
      values.StateRelation sourceState targetMemory' ∧
        values.TagRelation sourceTag tagValue leanObjTagResultType

/--
The two exact effects of the pinned `lean_obj_tag` definition that remain at
the CompCert runtime/header boundary.

The source range proof and target tag relation are derived separately; this
law only states memory preservation and the concrete unsigned result value.
-/
structure LeanObjectTagExternalLaws
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (relations : ConcreteObjectCaseRelations model) where
  call :
    ∀ {sourceState : Runtime.State}
      {sourceValue : Runtime.Value}
      {sourceTag : Nat}
      {targetValue tagValue : model.Value}
      {targetMemory targetMemory' : model.Memory}
      {external : Clight.ExternalFunction}
      {trace : model.Trace},
      relations.StateRelation sourceState targetMemory →
      relations.ObjectValueRelation sourceValue targetValue →
      sourceValue.caseTag? sourceState = some sourceTag →
      NamedExternal clightContext "lean_obj_tag" external →
      model.externalCall external [targetValue] targetMemory
        trace tagValue targetMemory' →
      relations.StateRelation sourceState targetMemory' ∧
        tagValue =
          model.intValue (UInt32.ofNat sourceTag)

/-- The external `lean_obj_tag` laws give the `ObjectTagExternalContract` for `relations.caseValueRefinement`, for
any primitives. -/
theorem LeanObjectTagExternalLaws.toExternalContract
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {relations : ConcreteObjectCaseRelations model}
    (laws :
      LeanObjectTagExternalLaws model clightContext relations)
    (primitives : Runtime.Primitives) :
    ObjectTagExternalContract (Runtime.model primitives) model
      clightContext
      (relations.caseValueRefinement primitives clightContext) where
  call := by
    intro sourceState sourceValue sourceTag targetValue tagValue
      targetMemory targetMemory' external trace hstate hvalue
      htag hnamed hcall
    have hcaseTag :
        sourceValue.caseTag? sourceState = some sourceTag :=
      Runtime.Value.caseTag?_of_readTag? htag
    have hfit : sourceTag < UInt32.size :=
      (relations.objectTagBounded hvalue).caseTag_lt_uint32
        (relations.stateWellFormed hstate) hcaseTag
    have hresult :=
      laws.call hstate hvalue hcaseTag hnamed hcall
    refine ⟨hresult.1, ?_⟩
    rw [hresult.2]
    exact ConcreteCaseTagRelation.ofObjectTagValue hfit

/--
The exact type-directed CompCert `sem_switch_arg`, comparison, and boolean
interpretation obligations used by generated case dispatch.
-/
structure CompCertCaseOperatorContract
    (rt : RuntimeModel)
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (values : CaseValueRefinement rt model) where
  switchArgument :
    ∀ {sourceTag : Nat}
      {targetTag : model.Value}
      {type : Clight.CType},
      values.TagRelation sourceTag targetTag type →
      model.switchArgument targetTag type =
        some (Int.ofNat sourceTag)
  tagEquality :
    ∀ {sourceTag pivotTag : Nat}
      {targetTag conditionValue : model.Value}
      {tagType : Clight.CType}
      {targetMemory : model.Memory},
      EmittedNatLiteralSupported clightContext pivotTag →
      values.TagRelation sourceTag targetTag tagType →
      model.binary .equal
          targetTag tagType
          (emittedNatLiteralValue model clightContext pivotTag)
          (emittedNatLiteralClightExpr
            clightContext pivotTag).typeOf
          targetMemory =
        some conditionValue →
      model.boolValue conditionValue
          (ToClight.intType .signed) targetMemory =
        some (pivotTag == sourceTag)

/--
The four unsigned-integer cases of CompCert's `sem_switch_arg`, `Cop.sem_cmp`,
and `bool_val` needed by generated LCNF case dispatch.

These equations are deliberately pointwise in CompCert values and Clight
types. They are the remaining proof obligations for a concrete
`ClightSemantics.Model`, rather than a second source-language relation.
-/
structure CompCertUnsignedCaseOperatorLaws
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context) where
  switch_uint8 :
    ∀ value : UInt8,
      model.switchArgument
          (model.intValue value.toUInt32)
          (.int .i8 .unsigned Clight.noAttr) =
        some (Int.ofNat value.toNat)
  switch_uint16 :
    ∀ value : UInt16,
      model.switchArgument
          (model.intValue value.toUInt32)
          (.int .i16 .unsigned Clight.noAttr) =
        some (Int.ofNat value.toNat)
  switch_uint32 :
    ∀ value : UInt32,
      model.switchArgument
          (model.intValue value)
          (ToClight.intType .unsigned) =
        some (Int.ofNat value.toNat)
  switch_uint64 :
    ∀ value : UInt64,
      model.switchArgument
          (model.longValue value)
          (.long .unsigned Clight.noAttr) =
        some (Int.ofNat value.toNat)
  equal_uint8 :
    ∀ (value : UInt8)
      {pivotTag : Nat}
      {conditionValue : model.Value}
      {targetMemory : model.Memory},
      EmittedNatLiteralSupported clightContext pivotTag →
      model.binary .equal
          (model.intValue value.toUInt32)
          (.int .i8 .unsigned Clight.noAttr)
          (emittedNatLiteralValue model clightContext pivotTag)
          (emittedNatLiteralClightExpr
            clightContext pivotTag).typeOf
          targetMemory =
        some conditionValue →
      model.boolValue conditionValue
          (ToClight.intType .signed) targetMemory =
        some (pivotTag == value.toNat)
  equal_uint16 :
    ∀ (value : UInt16)
      {pivotTag : Nat}
      {conditionValue : model.Value}
      {targetMemory : model.Memory},
      EmittedNatLiteralSupported clightContext pivotTag →
      model.binary .equal
          (model.intValue value.toUInt32)
          (.int .i16 .unsigned Clight.noAttr)
          (emittedNatLiteralValue model clightContext pivotTag)
          (emittedNatLiteralClightExpr
            clightContext pivotTag).typeOf
          targetMemory =
        some conditionValue →
      model.boolValue conditionValue
          (ToClight.intType .signed) targetMemory =
        some (pivotTag == value.toNat)
  equal_uint32 :
    ∀ (value : UInt32)
      {pivotTag : Nat}
      {conditionValue : model.Value}
      {targetMemory : model.Memory},
      EmittedNatLiteralSupported clightContext pivotTag →
      model.binary .equal
          (model.intValue value)
          (ToClight.intType .unsigned)
          (emittedNatLiteralValue model clightContext pivotTag)
          (emittedNatLiteralClightExpr
            clightContext pivotTag).typeOf
          targetMemory =
        some conditionValue →
      model.boolValue conditionValue
          (ToClight.intType .signed) targetMemory =
        some (pivotTag == value.toNat)
  equal_uint64 :
    ∀ (value : UInt64)
      {pivotTag : Nat}
      {conditionValue : model.Value}
      {targetMemory : model.Memory},
      EmittedNatLiteralSupported clightContext pivotTag →
      model.binary .equal
          (model.longValue value)
          (.long .unsigned Clight.noAttr)
          (emittedNatLiteralValue model clightContext pivotTag)
          (emittedNatLiteralClightExpr
            clightContext pivotTag).typeOf
          targetMemory =
        some conditionValue →
      model.boolValue conditionValue
          (ToClight.intType .signed) targetMemory =
        some (pivotTag == value.toNat)

/--
The two LP64 comparison equations for one concrete unsigned scalar
representation, at the signed-`int` and signed-`long` cases.
-/
structure CompCertLp64ScalarEqualityLaws
    (model : ClightSemantics.Model)
    (Scalar : Type)
    (scalarValue : Scalar → model.Value)
    (scalarType : Clight.CType)
    (scalarTag : Scalar → Nat) where
  intLiteral :
    ∀ (value : Scalar)
      {pivotTag : Nat}
      {conditionValue : model.Value}
      {targetMemory : model.Memory},
      pivotTag < 2 ^ 31 →
      model.binary .equal
          (scalarValue value) scalarType
          (model.intValue (UInt32.ofNat pivotTag))
          (ToClight.intType .signed)
          targetMemory =
        some conditionValue →
      model.boolValue conditionValue
          (ToClight.intType .signed) targetMemory =
        some (pivotTag == scalarTag value)
  longLiteral :
    ∀ (value : Scalar)
      {pivotTag : Nat}
      {conditionValue : model.Value}
      {targetMemory : model.Memory},
      pivotTag < 2 ^ 63 →
      model.binary .equal
          (scalarValue value) scalarType
          (model.longValue (UInt64.ofNat pivotTag))
          (.long .signed Clight.noAttr)
          targetMemory =
        some conditionValue →
      model.boolValue conditionValue
          (ToClight.intType .signed) targetMemory =
        some (pivotTag == scalarTag value)

/--
LP64 operator facts in the exact case split exposed by CompCert 3.18 and the
pinned C frontend.

Unlike `CompCertUnsignedCaseOperatorLaws`, this structure does not mention
the derived emitted-literal helper: its fields are CompCert's switch and
comparison cases themselves.
-/
structure CompCertLp64CaseOperatorLaws
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context) where
  target_eq :
    clightContext.target = Surface.TargetModel.lp64
  switch_uint8 :
    ∀ value : UInt8,
      model.switchArgument
          (model.intValue value.toUInt32)
          (.int .i8 .unsigned Clight.noAttr) =
        some (Int.ofNat value.toNat)
  switch_uint16 :
    ∀ value : UInt16,
      model.switchArgument
          (model.intValue value.toUInt32)
          (.int .i16 .unsigned Clight.noAttr) =
        some (Int.ofNat value.toNat)
  switch_uint32 :
    ∀ value : UInt32,
      model.switchArgument
          (model.intValue value)
          (ToClight.intType .unsigned) =
        some (Int.ofNat value.toNat)
  switch_uint64 :
    ∀ value : UInt64,
      model.switchArgument
          (model.longValue value)
          (.long .unsigned Clight.noAttr) =
        some (Int.ofNat value.toNat)
  equal_uint8 :
    CompCertLp64ScalarEqualityLaws model UInt8
      (fun value => model.intValue value.toUInt32)
      (.int .i8 .unsigned Clight.noAttr)
      UInt8.toNat
  equal_uint16 :
    CompCertLp64ScalarEqualityLaws model UInt16
      (fun value => model.intValue value.toUInt32)
      (.int .i16 .unsigned Clight.noAttr)
      UInt16.toNat
  equal_uint32 :
    CompCertLp64ScalarEqualityLaws model UInt32
      model.intValue
      (ToClight.intType .unsigned)
      UInt32.toNat
  equal_uint64 :
    CompCertLp64ScalarEqualityLaws model UInt64
      model.longValue
      (.long .unsigned Clight.noAttr)
      UInt64.toNat

/-- If `value.toNat < UInt32.size`, truncating the `UInt64` `value` to `UInt32` keeps its natural-number value. -/
theorem uint64_toUInt32_toNat_eq
    (value : UInt64)
    (hfit : value.toNat < UInt32.size) :
    value.toUInt32.toNat = value.toNat := by
  rw [UInt64.toNat_toUInt32]
  exact Nat.mod_eq_of_lt hfit

/-- The unsigned CompCert case-operator laws give the `CompCertCaseOperatorContract` for
`concreteCaseValueRefinement` over any state and object relations. -/
theorem CompCertUnsignedCaseOperatorLaws.toOperatorContract
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (laws :
      CompCertUnsignedCaseOperatorLaws model clightContext)
    (primitives : Runtime.Primitives)
    (StateRelation : Runtime.State → model.Memory → Prop)
    (ObjectValueRelation :
      Runtime.Value → model.Value → Prop) :
    CompCertCaseOperatorContract (Runtime.model primitives) model
      clightContext
      (concreteCaseValueRefinement primitives model clightContext
        StateRelation ObjectValueRelation) where
  switchArgument := by
    intro sourceTag targetTag targetType relation
    cases relation with
    | uint8 value =>
        exact laws.switch_uint8 value
    | uint16 value =>
        exact laws.switch_uint16 value
    | uint32 value =>
        exact laws.switch_uint32 value
    | uint64 value =>
        exact laws.switch_uint64 value
    | usize32 value hwidth hfit =>
        simpa [uint64_toUInt32_toNat_eq value hfit] using
          laws.switch_uint32 value.toUInt32
    | usize64 value hwidth =>
        exact laws.switch_uint64 value
  tagEquality := by
    intro sourceTag pivotTag targetTag conditionValue tagType
      targetMemory hliteral relation hbinary
    cases relation with
    | uint8 value =>
        exact laws.equal_uint8 value hliteral hbinary
    | uint16 value =>
        exact laws.equal_uint16 value hliteral hbinary
    | uint32 value =>
        exact laws.equal_uint32 value hliteral hbinary
    | uint64 value =>
        exact laws.equal_uint64 value hliteral hbinary
    | usize32 value hwidth hfit =>
        simpa [uint64_toUInt32_toNat_eq value hfit] using
          laws.equal_uint32 value.toUInt32 hliteral hbinary
    | usize64 value hwidth =>
        exact laws.equal_uint64 value hliteral hbinary

/-- The representation part of a `CaseRuntimeRefinement`: its state, object, scalar and tag relations and its
`scalarTag` obligation, as a `CaseValueRefinement`. -/
def CaseRuntimeRefinement.valueRefinement
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      CaseRuntimeRefinement rt model clightContext) :
    CaseValueRefinement rt model where
  StateRelation := refinement.StateRelation
  ObjectValueRelation := refinement.ObjectValueRelation
  ScalarValueRelation := refinement.ScalarValueRelation
  TagRelation := refinement.TagRelation
  scalarTag := refinement.scalarTag

/-- The `switchArgument` and `tagEquality` obligations of a `CaseRuntimeRefinement`, as a
`CompCertCaseOperatorContract` over its `valueRefinement`. -/
theorem CaseRuntimeRefinement.operatorContract
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      CaseRuntimeRefinement rt model clightContext) :
    CompCertCaseOperatorContract rt model clightContext
      refinement.valueRefinement where
  switchArgument := refinement.switchArgument
  tagEquality := refinement.tagEquality

/--
Assemble the representation and operator obligations consumed by case
dispatch. Object-tag execution is supplied separately according to whether
the generated call resolves internally or externally.
-/
def CaseRuntimeRefinement.ofComponents
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (values : CaseValueRefinement rt model)
    (operators :
      CompCertCaseOperatorContract rt model clightContext values) :
    CaseRuntimeRefinement rt model clightContext where
  StateRelation := values.StateRelation
  ObjectValueRelation := values.ObjectValueRelation
  ScalarValueRelation := values.ScalarValueRelation
  TagRelation := values.TagRelation
  scalarTag := values.scalarTag
  switchArgument := operators.switchArgument
  tagEquality := operators.tagEquality

/-- `ofComponents` applied to the `valueRefinement` and `operatorContract` of a `CaseRuntimeRefinement` gives it
back. -/
@[simp] theorem CaseRuntimeRefinement.ofComponents_roundtrip
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      CaseRuntimeRefinement rt model clightContext) :
    CaseRuntimeRefinement.ofComponents refinement.valueRefinement
        refinement.operatorContract =
      refinement := by
  cases refinement
  rfl

/-- Attach an external `lean_obj_tag` law to the shared case-dispatch laws. -/
def ExternalCaseRuntimeRefinement.ofComponents
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (values : CaseValueRefinement rt model)
    (objectTag :
      ObjectTagExternalContract rt model clightContext values)
    (operators :
      CompCertCaseOperatorContract rt model clightContext values) :
    ExternalCaseRuntimeRefinement rt model clightContext where
  toCaseRuntimeRefinement :=
    CaseRuntimeRefinement.ofComponents values operators
  objectTag := objectTag.call

/-- The concrete `CaseRuntimeRefinement` for the given state and object relations: `concreteCaseValueRefinement` with
the operator contract of the unsigned CompCert operator laws `operators`. -/
def concreteCaseRuntimeRefinement
    (primitives : Runtime.Primitives)
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (StateRelation : Runtime.State → model.Memory → Prop)
    (ObjectValueRelation :
      Runtime.Value → model.Value → Prop)
    (operators :
      CompCertUnsignedCaseOperatorLaws model clightContext) :
    CaseRuntimeRefinement (Runtime.model primitives) model
      clightContext :=
  CaseRuntimeRefinement.ofComponents
    (concreteCaseValueRefinement primitives model clightContext
      StateRelation ObjectValueRelation)
    (operators.toOperatorContract primitives
      StateRelation ObjectValueRelation)

/-- The concrete `ExternalCaseRuntimeRefinement` for the given state and object relations:
`concreteCaseValueRefinement`, the `lean_obj_tag` contract `objectTag`, and the operator contract of the unsigned
CompCert operator laws `operators`. -/
def concreteExternalCaseRuntimeRefinement
    (primitives : Runtime.Primitives)
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (StateRelation : Runtime.State → model.Memory → Prop)
    (ObjectValueRelation :
      Runtime.Value → model.Value → Prop)
    (objectTag :
      ObjectTagExternalContract (Runtime.model primitives) model
        clightContext
        (concreteCaseValueRefinement primitives model clightContext
          StateRelation ObjectValueRelation))
    (operators :
      CompCertUnsignedCaseOperatorLaws model clightContext) :
    ExternalCaseRuntimeRefinement (Runtime.model primitives) model
      clightContext :=
  ExternalCaseRuntimeRefinement.ofComponents
    (concreteCaseValueRefinement primitives model clightContext
      StateRelation ObjectValueRelation)
    objectTag
    (operators.toOperatorContract primitives
      StateRelation ObjectValueRelation)

/-- `concreteExternalCaseRuntimeRefinement` over the relations of `relations`, with the `lean_obj_tag` contract
derived from the external laws `objectTag`. -/
def concreteExternalCaseRuntimeRefinementOfObjectLaws
    (primitives : Runtime.Primitives)
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (relations : ConcreteObjectCaseRelations model)
    (objectTag :
      LeanObjectTagExternalLaws model clightContext relations)
    (operators :
      CompCertUnsignedCaseOperatorLaws model clightContext) :
    ExternalCaseRuntimeRefinement (Runtime.model primitives) model
      clightContext :=
  concreteExternalCaseRuntimeRefinement primitives model clightContext
    relations.StateRelation relations.ObjectValueRelation
    (objectTag.toExternalContract primitives)
    operators

/--
Assemble the bridge-shaped LP64 equations into the eight operator laws used
by the case proof.
-/
theorem CompCertLp64CaseOperatorLaws.toUnsignedCaseOperatorLaws
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (laws :
      CompCertLp64CaseOperatorLaws model clightContext) :
    CompCertUnsignedCaseOperatorLaws model clightContext where
  switch_uint8 := laws.switch_uint8
  switch_uint16 := laws.switch_uint16
  switch_uint32 := laws.switch_uint32
  switch_uint64 := laws.switch_uint64
  equal_uint8 := by
    intro value pivotTag conditionValue targetMemory supported hbinary
    have fit :=
      emittedNatLiteralSupported_lp64_lt clightContext pivotTag
        laws.target_eq supported
    have literalShape :=
      emittedNatLiteralClightExpr_lp64 clightContext pivotTag
        laws.target_eq fit
    have valueShape :=
      emittedNatLiteralValue_lp64 model clightContext pivotTag
        laws.target_eq fit
    rw [valueShape, literalShape] at hbinary
    by_cases intFit : pivotTag < 2 ^ 31
    · simp [intFit, Clight.Expr.typeOf] at hbinary
      exact laws.equal_uint8.intLiteral value intFit hbinary
    · simp [intFit, Clight.Expr.typeOf] at hbinary
      exact laws.equal_uint8.longLiteral value fit hbinary
  equal_uint16 := by
    intro value pivotTag conditionValue targetMemory supported hbinary
    have fit :=
      emittedNatLiteralSupported_lp64_lt clightContext pivotTag
        laws.target_eq supported
    have literalShape :=
      emittedNatLiteralClightExpr_lp64 clightContext pivotTag
        laws.target_eq fit
    have valueShape :=
      emittedNatLiteralValue_lp64 model clightContext pivotTag
        laws.target_eq fit
    rw [valueShape, literalShape] at hbinary
    by_cases intFit : pivotTag < 2 ^ 31
    · simp [intFit, Clight.Expr.typeOf] at hbinary
      exact laws.equal_uint16.intLiteral value intFit hbinary
    · simp [intFit, Clight.Expr.typeOf] at hbinary
      exact laws.equal_uint16.longLiteral value fit hbinary
  equal_uint32 := by
    intro value pivotTag conditionValue targetMemory supported hbinary
    have fit :=
      emittedNatLiteralSupported_lp64_lt clightContext pivotTag
        laws.target_eq supported
    have literalShape :=
      emittedNatLiteralClightExpr_lp64 clightContext pivotTag
        laws.target_eq fit
    have valueShape :=
      emittedNatLiteralValue_lp64 model clightContext pivotTag
        laws.target_eq fit
    rw [valueShape, literalShape] at hbinary
    by_cases intFit : pivotTag < 2 ^ 31
    · simp [intFit, Clight.Expr.typeOf] at hbinary
      exact laws.equal_uint32.intLiteral value intFit hbinary
    · simp [intFit, Clight.Expr.typeOf] at hbinary
      exact laws.equal_uint32.longLiteral value fit hbinary
  equal_uint64 := by
    intro value pivotTag conditionValue targetMemory supported hbinary
    have fit :=
      emittedNatLiteralSupported_lp64_lt clightContext pivotTag
        laws.target_eq supported
    have literalShape :=
      emittedNatLiteralClightExpr_lp64 clightContext pivotTag
        laws.target_eq fit
    have valueShape :=
      emittedNatLiteralValue_lp64 model clightContext pivotTag
        laws.target_eq fit
    rw [valueShape, literalShape] at hbinary
    by_cases intFit : pivotTag < 2 ^ 31
    · simp [intFit, Clight.Expr.typeOf] at hbinary
      exact laws.equal_uint64.intLiteral value intFit hbinary
    · simp [intFit, Clight.Expr.typeOf] at hbinary
      exact laws.equal_uint64.longLiteral value fit hbinary

universe u

end CertiLean.EmitC.RuntimeRefinement
