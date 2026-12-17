/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.Extern
import CertiLean.Runtime.Header.IsShared
import CertiLean.Simulation.Locals.Captured

/-!
# Lowering of reference-count calls

The exact lowered calls of ownership increments and decrements, direct deletion and
exclusivity observations.
-/

/-!
## Generated exclusivity observations

This module isolates the deterministic compiler boundary for
`isShared` lets: the pinned `_Bool` helper prototype, exact internal function
designator, captured object argument, signed-`int` logical negation, checked
Clight lowering, and reconstructed-header membership.
-/

namespace CertiLean.EmitC.IsShared

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement
open IsSharedHeaderClight

/-- Surface-C designator of `lean_is_exclusive` carrying its pinned prototype: result type `.bool` and parameters
`Direct.objectParameterTypes`. -/
def surfaceFunction : Surface.Expr :=
  Direct.runtimeFunctionWithPrototype
    "lean_is_exclusive" .bool Direct.objectParameterTypes

/-- Clight designator of `lean_is_exclusive`: the variable `ids.isExclusive` of type `helperFunctionType ids`. -/
def functionExpression (ids : Identifiers) : Clight.Expr :=
  isExclusiveFunctionExpression ids

/-- Under a `HeaderBoundaryCertificate`, `ToClight.ofType` lowers `lean_object *` to `objectPointerType ids`. -/
theorem ofType_objectPointer
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {ids : Identifiers}
    (certificate :
      HeaderBoundaryCertificate context header ids) :
    ToClight.ofType context .leanObjectPointer =
      .ok ids.objectPointerType := by
  simp [Surface.CType.leanObjectPointer, ToClight.ofType,
    ToClight.pointerType, ObjectHeaderIdentifiers.objectPointerType,
    certificate.leanObjectType, Bind.bind, Pure.pure,
    Except.bind, Except.pure]

/-- `ToClight.ofType` lowers the Surface-C type `.bool` to `boolType` (`_Bool`). -/
theorem ofType_bool
    (context : ToClight.Context) :
    ToClight.ofType context .bool = .ok boolType := by
  simp [ToClight.ofType, boolType, Pure.pure, Except.pure]

/-- `ToClight.ofType` lowers the Surface-C type `.int .signed` to `signedIntType` (`int`). -/
theorem ofType_signedInt
    (context : ToClight.Context) :
    ToClight.ofType context (.int .signed) =
      .ok signedIntType := by
  simp [ToClight.ofType, ToClight.intType,
    signedIntType, Pure.pure, Except.pure]

/-- Under a `HeaderBoundaryCertificate`, `ToClight.ofType` lowers the prototype of `lean_is_exclusive` (result
`.bool`, parameters `Direct.objectParameterTypes`) to `helperFunctionType ids`. -/
theorem ofType_function
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {ids : Identifiers}
    (certificate :
      HeaderBoundaryCertificate context header ids) :
    ToClight.ofType context
        (.function .bool Direct.objectParameterTypes) =
      .ok (helperFunctionType ids) := by
  simp [Direct.objectParameterTypes,
    helperFunctionType, ToClight.ofType, ToClight.ofTypes,
    ofType_objectPointer certificate, ofType_bool,
    Bind.bind, Pure.pure, Except.bind, Except.pure]

/-- Under a `HeaderBoundaryCertificate`, lowering `surfaceFunction` in any state yields `functionExpression ids` with
no setup statements and leaves the state unchanged. -/
theorem lowerFunction
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {ids : Identifiers}
    (certificate :
      HeaderBoundaryCertificate context header ids)
    (state : ToClight.State) :
    (ToClight.lowerExpr context surfaceFunction).run state =
      .ok
        ({ setup := []
           value := functionExpression ids },
          state) := by
  simpa [surfaceFunction, Direct.runtimeFunctionWithPrototype,
    functionExpression, isExclusiveFunctionExpression,
    helperFunctionType, ToClight.decayArray,
    Clight.Expr.typeOf] using
    (ToClight.lower_global_expression context state
      "lean_is_exclusive" (.function .bool Direct.objectParameterTypes)
      ids.isExclusive (helperFunctionType ids)
      certificate.isExclusiveIdentifier_eq
      (ofType_function certificate))

/-- Deterministic lowering certificate for one captured object. -/
structure LoweringCertificate
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {ids : Identifiers}
    (header :
      HeaderBoundaryCertificate clightContext runtimeHeader ids)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectId : FVarId}
    {sourceValue : rt.Value}
    (read :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory objectId sourceValue) : Type where
  clightArguments : List Clight.Expr
  lowerFunction :
    (ToClight.lowerExpr clightContext surfaceFunction).run loweringState =
      .ok
        ({ setup := []
           value := functionExpression ids },
          loweringState)
  lowerArguments :
    (ToClight.lowerExprList clightContext
      [.local read.sourceName read.sourceSurfaceType]).run loweringState =
      .ok (([], clightArguments), loweringState)
  clightArguments_eq :
    clightArguments =
      [ToClight.decayArray
        (ToClight.localExpr read.sourceBinding)]
  callResultTypeLowering :
    ToClight.ofType clightContext .bool =
      .ok boolType
  unaryResultTypeLowering :
    ToClight.ofType clightContext (.int .signed) =
      .ok signedIntType
  headerMember :
    (ids.isExclusive,
      .function (.internal (isExclusiveFunction ids))) ∈
        runtimeHeader.definitions

/-- The `LoweringCertificate` of the captured object read `read` under `header`, built from `lowerFunction`, the
single-local argument lowering and `header.isExclusiveMember`. -/
def loweringCertificate_of_emission
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {ids : Identifiers}
    (header :
      HeaderBoundaryCertificate clightContext runtimeHeader ids)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectId : FVarId}
    {sourceValue : rt.Value}
    (read :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory objectId sourceValue) :
    LoweringCertificate header read := by
  have argumentLowering :
      (ToClight.lowerExprList clightContext
        [.local read.sourceName read.sourceSurfaceType]).run loweringState =
        .ok
          (([],
            [ToClight.decayArray
              (ToClight.localExpr read.sourceBinding)]),
            loweringState) :=
    ToClight.lower_single_local_expression_list
      clightContext loweringState read.sourceBinding
      read.sourceName read.sourceSurfaceType read.sourceBindingLookup
  exact {
    clightArguments :=
      [ToClight.decayArray
        (ToClight.localExpr read.sourceBinding)]
    lowerFunction := lowerFunction header loweringState
    lowerArguments := argumentLowering
    clightArguments_eq := rfl
    callResultTypeLowering := ofType_bool clightContext
    unaryResultTypeLowering := ofType_signedInt clightContext
    headerMember := header.isExclusiveMember
  }

end CertiLean.EmitC.IsShared

/-!
## Generated ownership-increment calls

This module isolates the deterministic part of the LCNF
ownership-increment case:

* the exact runtime name and prototype selected by `Direct.emitIncrement`;
* the exact successful-emission shape, including the counted literal;
* the checked translation of the pinned `lean/lean.h` parameter types;
* state-preserving lowering of the one- and two-argument lists.

Target execution and runtime-state refinement are deliberately absent here.
They are supplied by a separately named semantic boundary and composed with
these syntax/lowering certificates in the execution-induction layer.
-/

namespace CertiLean.EmitC.OwnershipIncrement

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement

/-- Runtime entry point selected for a single increment. -/
def singleOperation (check : Bool) : String :=
  if check then "lean_inc" else "lean_inc_ref"

/-- Runtime entry point selected for a counted increment. -/
def countedOperation (check : Bool) : String :=
  if check then "lean_inc_n" else "lean_inc_ref_n"

/-- Surface-C formal parameter list for a single increment. -/
def singleSurfaceParameters : List Surface.CType :=
  [.leanObjectPointer]

/-- Surface-C formal parameter list for a counted increment. -/
def countedSurfaceParameters : List Surface.CType :=
  [.leanObjectPointer, .size]

/-- Checked Clight formal parameter list for a single increment. -/
def singleClightParameters
    (context : ToClight.Context) : List Clight.CType :=
  [OwnershipHeaderClight.objectPointerType context]

/-- Checked Clight formal parameter list for a counted increment. -/
def countedClightParameters
    (context : ToClight.Context) : List Clight.CType :=
  [OwnershipHeaderClight.objectPointerType context,
    InitializationHeaderClight.sizeType context]

/-- Runtime entry point selected by the complete increment instruction. -/
def operation (count : Nat) (check : Bool) : String :=
  if count = 1 then singleOperation check else countedOperation check

/--
Every selected ownership operation begins with `l`, whereas generated LCNF
binder names begin with the reserved `v_` prefix.
-/
theorem binderName_ne_operation
    (name : Name)
    (count : Nat)
    (check : Bool) :
    Direct.binderName name ≠ operation count check := by
  intro equality
  have firstCharacter :=
    congrArg (fun value : String => value.toList.head?) equality
  by_cases count_eq : count = 1 <;>
    cases check <;>
      simp [Direct.binderName, Mangle.name, operation,
        singleOperation, countedOperation, count_eq] at firstCharacter

/--
Every underscore-prefixed helper name reserved by the generated function is
different from every selected ownership operation.
-/
theorem underscoredName_ne_operation
    (suffix : String)
    (count : Nat)
    (check : Bool) :
    "_" ++ suffix ≠ operation count check := by
  intro equality
  have firstCharacter :=
    congrArg (fun value : String => value.toList.head?) equality
  by_cases count_eq : count = 1 <;>
    cases check <;>
      simp [operation, singleOperation, countedOperation, count_eq]
        at firstCharacter

/-- Surface-C prototype selected by the complete increment instruction. -/
def surfaceParameters (count : Nat) : List Surface.CType :=
  if count = 1 then singleSurfaceParameters else countedSurfaceParameters

/-- Checked Clight prototype selected by the complete increment instruction. -/
def clightParameters
    (context : ToClight.Context)
    (count : Nat) : List Clight.CType :=
  if count = 1 then
    singleClightParameters context
  else
    countedClightParameters context

/-- Reconstructed-header identifier selected for one increment. -/
def selectedIdentifier
    {context : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate
        context runtimeHeader)
    (count : Nat)
    (check : Bool) : Clight.Ident :=
  if count = 1 then
    if check then header.incIdentifier else header.incRefIdentifier
  else if check then
    header.incNIdentifier
  else
    header.incRefNIdentifier

/-- Reconstructed-header fundef selected for one increment. -/
def selectedFundef
    (context : ToClight.Context)
    (count : Nat)
    (check : Bool) : Clight.Fundef :=
  if count = 1 then
    if check then
      RuntimeHeaderClight.externalFundef context
        (OwnershipHeaderClight.incSpec context)
    else
      RuntimeHeaderClight.externalFundef context
        (OwnershipHeaderClight.incRefSpec context)
  else if check then
    RuntimeHeaderClight.externalFundef context
      (OwnershipHeaderClight.incNSpec context)
  else
    RuntimeHeaderClight.externalFundef context
      (OwnershipHeaderClight.incRefNSpec context)

/-- The selected identifier resolves to the selected runtime operation name. -/
theorem selectedIdentifier_eq
    {context : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate
        context runtimeHeader)
    (count : Nat)
    (check : Bool) :
    context.identifier (operation count check) =
      some (selectedIdentifier header count check) := by
  by_cases count_eq : count = 1
  · cases check <;>
      simp [operation, selectedIdentifier, singleOperation, count_eq,
        header.incIdentifier_eq, header.incRefIdentifier_eq]
  · cases check <;>
      simp [operation, selectedIdentifier, countedOperation, count_eq,
        header.incNIdentifier_eq, header.incRefNIdentifier_eq]

/-- The selected reconstructed-header fundef occurs at its selected identifier. -/
theorem selectedFundef_mem
    {context : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate
        context runtimeHeader)
    (count : Nat)
    (check : Bool) :
    (selectedIdentifier header count check,
      .function (selectedFundef context count check)) ∈
        runtimeHeader.definitions := by
  by_cases count_eq : count = 1
  · cases check
    · simpa [selectedIdentifier, selectedFundef, count_eq] using
        header.incRefMember
    · simpa [selectedIdentifier, selectedFundef, count_eq] using
        header.incMember
  · cases check
    · simpa [selectedIdentifier, selectedFundef, count_eq] using
        header.incRefNMember
    · simpa [selectedIdentifier, selectedFundef, count_eq] using
        header.incNMember

/-- Type of the selected reconstructed-header fundef. -/
theorem selectedFundef_type
    (context : ToClight.Context)
    (count : Nat)
    (check : Bool) :
    ClightSemantics.fundefType (selectedFundef context count check) =
      .function (clightParameters context count) .void
        Clight.defaultCallingConvention := by
  by_cases count_eq : count = 1
  · cases check <;>
      simp [selectedFundef, clightParameters, count_eq,
        RuntimeHeaderClight.externalFundef_type,
        OwnershipHeaderClight.incSpec,
        OwnershipHeaderClight.incRefSpec,
        OwnershipHeaderClight.oneArgumentSpec,
        OwnershipHeaderClight.objectPointerType,
        singleClightParameters]
  · cases check <;>
      simp [selectedFundef, clightParameters, count_eq,
        RuntimeHeaderClight.externalFundef_type,
        OwnershipHeaderClight.incNSpec,
        OwnershipHeaderClight.incRefNSpec,
        OwnershipHeaderClight.countedSpec,
        OwnershipHeaderClight.objectPointerType,
        countedClightParameters]

/--
The selected reconstructed-header declaration is the exact named external
function used by the generated call.
-/
theorem selectedFundef_eq_external
    (context : ToClight.Context)
    (count : Nat)
    (check : Bool) :
    selectedFundef context count check =
      .external
        (ToClight.externalFunction context (operation count check)
          (ToClight.externalSignature
            (clightParameters context count) .void
            Clight.defaultCallingConvention))
        (clightParameters context count) .void
        Clight.defaultCallingConvention := by
  by_cases count_eq : count = 1
  · cases check <;>
      simp [selectedFundef, operation, clightParameters, count_eq,
        singleOperation, singleClightParameters,
        OwnershipHeaderClight.incSpec,
        OwnershipHeaderClight.incRefSpec,
        OwnershipHeaderClight.oneArgumentSpec,
        RuntimeHeaderClight.externalFundef]
  · cases check <;>
      simp [selectedFundef, operation, clightParameters, count_eq,
        countedOperation, countedClightParameters,
        OwnershipHeaderClight.incNSpec,
        OwnershipHeaderClight.incRefNSpec,
        OwnershipHeaderClight.countedSpec,
        RuntimeHeaderClight.externalFundef]

/-- Checked translation of the pinned `lean_object *` parameter type. -/
theorem ofType_objectPointer
    (context : ToClight.Context) :
    ToClight.ofType context .leanObjectPointer =
      .ok (OwnershipHeaderClight.objectPointerType context) := by
  simp [Surface.CType.leanObjectPointer, ToClight.ofType,
    OwnershipHeaderClight.objectPointerType,
    RuntimeHeaderClight.objectPointerType,
    InitializationHeaderClight.objectPointerType,
    GeneratedMain.objectPointerType, ToClight.pointerType,
    Bind.bind, Pure.pure, Except.bind, Except.pure]

/-- Checked translation of either single-increment function prototype. -/
theorem ofType_singleFunction
    (context : ToClight.Context) :
    ToClight.ofType context
        (.function .void singleSurfaceParameters) =
      .ok
        (.function (singleClightParameters context) .void
          Clight.defaultCallingConvention) := by
  simp [singleSurfaceParameters, singleClightParameters,
    ToClight.ofType, ToClight.ofTypes, ofType_objectPointer,
    Bind.bind, Pure.pure, Except.bind, Except.pure]

/-- Checked translation of either counted-increment function prototype. -/
theorem ofType_countedFunction
    (context : ToClight.Context) :
    ToClight.ofType context
        (.function .void countedSurfaceParameters) =
      .ok
        (.function (countedClightParameters context) .void
          Clight.defaultCallingConvention) := by
  simp [countedSurfaceParameters, countedClightParameters,
    ToClight.ofType, ToClight.ofTypes, ofType_objectPointer,
    InitializationHeaderClight.ofType_size, Bind.bind, Pure.pure, Except.bind, Except.pure]

/--
The exact successful-emission alternatives for one ownership increment.

The counted constructor retains the actual literal returned by
`Direct.natLiteral`; callers cannot replace it with an independently chosen
Surface expression.
-/
inductive EmissionCertificate
    (context : Direct.Context)
    (objectId : FVarId)
    (count : Nat)
    (check : Bool) :
    Surface.Statement → Type where
  | single
      (count_eq : count = 1)
      (value : Surface.Expr)
      (objectLocalEmission :
        context.objectLocal objectId = .ok value) :
      EmissionCertificate context objectId count check
        (.expression <|
          Direct.runtimeCallWithPrototype
            (singleOperation check) .void singleSurfaceParameters
            [value])
  | counted
      (count_ne : count ≠ 1)
      (value : Surface.Expr)
      (literal : Surface.Expr)
      (objectLocalEmission :
        context.objectLocal objectId = .ok value)
      (literalEmission :
        Direct.natLiteral context count = .ok literal) :
      EmissionCertificate context objectId count check
        (.expression <|
          Direct.runtimeCallWithPrototype
            (countedOperation check) .void countedSurfaceParameters
            [value, literal])

/--
Invert successful emission into one of the two exact call shapes.
-/
theorem emissionCertificate_of_emission
    {context : Direct.Context}
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {statement : Surface.Statement}
    (emission :
      Direct.emitIncrement context objectId count check =
        .ok statement) :
    Nonempty
      (EmissionCertificate context objectId count check statement) := by
  unfold Direct.emitIncrement at emission
  cases localResult : context.objectLocal objectId with
  | error error =>
      simp only [localResult, Bind.bind, Except.bind] at emission
      cases emission
  | ok value =>
      simp only [localResult, Bind.bind, Except.bind] at emission
      by_cases count_eq : count = 1
      · simp only [count_eq, ↓reduceIte, Pure.pure, Except.pure]
          at emission
        cases emission
        exact ⟨.single count_eq value localResult⟩
      · simp only [count_eq, ↓reduceIte] at emission
        cases literalResult :
            Direct.natLiteral context count with
        | error error =>
            simp only [literalResult] at emission
            cases emission
        | ok literal =>
            simp only [literalResult, Pure.pure,
              Except.pure] at emission
            cases emission
            exact
              ⟨.counted count_eq value literal localResult literalResult⟩

/--
Lowering two expressions that individually need no setup statements composes
to the exact two-element argument list without changing lowering state.
-/
theorem lower_two_expression_list
    (context : ToClight.Context)
    (state : ToClight.State)
    (first second : Surface.Expr)
    (firstClight secondClight : Clight.Expr)
    (firstLowering :
      (ToClight.lowerExpr context first).run state =
        .ok ({ setup := [], value := firstClight }, state))
    (secondLowering :
      (ToClight.lowerExpr context second).run state =
        .ok ({ setup := [], value := secondClight }, state)) :
    (ToClight.lowerExprList context [first, second]).run state =
      .ok (([], [firstClight, secondClight]), state) := by
  simp only [ToClight.lowerExprList, StateT.run_bind]
  rw [firstLowering]
  simp only [Bind.bind, Except.bind]
  rw [secondLowering]
  rfl

/--
Surface and Clight argument lists selected for one increment call.

The local expression comes from the captured read. The counted
case additionally retains the exact natural-literal emission used by the
producer.
-/
inductive ArgumentCertificate
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectId : FVarId}
    {sourceValue : rt.Value}
    (read :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory objectId sourceValue)
    (count : Nat) :
    List Surface.Expr → List Clight.Expr → Type where
  | single
      (count_eq : count = 1) :
      ArgumentCertificate read count
        [.local read.sourceName read.sourceSurfaceType]
        [ToClight.decayArray
          (ToClight.localExpr read.sourceBinding)]
  | counted
      (count_ne : count ≠ 1)
      (literal : Surface.Expr)
      (literalEmission :
        Direct.natLiteral directContext count = .ok literal) :
      ArgumentCertificate read count
        [.local read.sourceName read.sourceSurfaceType, literal]
        [ToClight.decayArray
            (ToClight.localExpr read.sourceBinding),
          emittedNatLiteralClightExpr clightContext count]

/--
The complete checked lowering of the exact generated ownership-increment
call. All lowering states are definitionally the same because globals,
captured locals, and emitted integer literals allocate no translator state.
-/
structure LoweringCertificate
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectId : FVarId}
    {sourceValue : rt.Value}
    (read :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory objectId sourceValue)
    (count : Nat)
    (check : Bool) : Type where
  surfaceFunction : Surface.Expr
  surfaceArguments : List Surface.Expr
  clightFunction : Clight.Expr
  clightArguments : List Clight.Expr
  surfaceFunction_eq :
    surfaceFunction =
      Direct.runtimeFunctionWithPrototype
        (operation count check) .void (surfaceParameters count)
  clightFunction_eq :
    clightFunction =
      .variable (selectedIdentifier header count check)
        (.function (clightParameters clightContext count) .void
          Clight.defaultCallingConvention)
  objectType :
    read.sourceSurfaceType = .leanObjectPointer
  arguments :
    ArgumentCertificate read count surfaceArguments clightArguments
  emission :
    Direct.emitIncrement directContext objectId count check =
      .ok
        (.expression
          (.call surfaceFunction surfaceArguments .void))
  lowerFunction :
    (ToClight.lowerExpr clightContext surfaceFunction).run
        loweringState =
      .ok
        ({ setup := [], value := clightFunction },
          loweringState)
  lowerArguments :
    (ToClight.lowerExprList clightContext surfaceArguments).run
        loweringState =
      .ok (([], clightArguments), loweringState)
  headerMember :
    (selectedIdentifier header count check,
      .function
        (selectedFundef clightContext count check)) ∈
      runtimeHeader.definitions

/--
Successful increment emission plus the captured local read
constructs the complete syntax-and-lowering certificate.
-/
theorem loweringCertificate_of_emission
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectId : FVarId}
    {sourceValue : rt.Value}
    (read :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory objectId sourceValue)
    (count : Nat)
    (check : Bool)
    {statement : Surface.Statement}
    (emission :
      Direct.emitIncrement directContext objectId count check =
        .ok statement) :
    Nonempty
      (LoweringCertificate compatibility header read count check) := by
  rcases emissionCertificate_of_emission emission with ⟨shape⟩
  cases shape with
  | single count_eq value objectLocalEmission =>
      have objectLocalCertificate :=
        Direct.Context.objectLocal_certificate objectLocalEmission
      have value_eq :
          value =
            .local read.sourceName read.sourceSurfaceType :=
        Except.ok.inj
          (objectLocalCertificate.1.symm.trans read.argumentEmission)
      subst value
      have objectType :
          read.sourceSurfaceType = .leanObjectPointer := by
        simpa [Surface.Expr.typeOf] using objectLocalCertificate.2
      let identifier := selectedIdentifier header count check
      let functionType :=
        Clight.CType.function
          (clightParameters clightContext count) .void
          Clight.defaultCallingConvention
      let surfaceFunction :=
        Direct.runtimeFunctionWithPrototype
          (singleOperation check) .void singleSurfaceParameters
      let clightFunction :=
        Clight.Expr.variable identifier functionType
      have identifierResolution :
          clightContext.identifier (singleOperation check) =
            some identifier := by
        simpa [operation, count_eq, identifier] using
          selectedIdentifier_eq header count check
      have typeLowering :
          ToClight.ofType clightContext
              (.function .void singleSurfaceParameters) =
            .ok functionType := by
        simpa [functionType, clightParameters, count_eq] using
          ofType_singleFunction clightContext
      have functionLowering :
          (ToClight.lowerExpr clightContext surfaceFunction).run
              loweringState =
            .ok
              ({ setup := [], value := clightFunction },
                loweringState) := by
        simpa [surfaceFunction, clightFunction, functionType,
          Direct.runtimeFunctionWithPrototype, ToClight.decayArray,
          Clight.Expr.typeOf] using
          ToClight.lower_global_expression clightContext loweringState
            (singleOperation check)
            (.function .void singleSurfaceParameters)
            identifier functionType identifierResolution typeLowering
      have argumentLowering :
          (ToClight.lowerExprList clightContext
            [.local read.sourceName read.sourceSurfaceType]).run
              loweringState =
            .ok
              (([],
                [ToClight.decayArray
                  (ToClight.localExpr read.sourceBinding)]),
                loweringState) :=
        ToClight.lower_single_local_expression_list
          clightContext loweringState read.sourceBinding
          read.sourceName read.sourceSurfaceType
          read.sourceBindingLookup
      exact
        ⟨{
          surfaceFunction := surfaceFunction
          surfaceArguments :=
            [.local read.sourceName read.sourceSurfaceType]
          clightFunction := clightFunction
          clightArguments :=
            [ToClight.decayArray
              (ToClight.localExpr read.sourceBinding)]
          surfaceFunction_eq := by
            simp [surfaceFunction, operation, surfaceParameters, count_eq]
          clightFunction_eq := by
            simp [clightFunction, identifier, functionType]
          objectType := objectType
          arguments := .single count_eq
          emission := by
            simpa [surfaceFunction, singleOperation,
              singleSurfaceParameters,
              Direct.runtimeCallWithPrototype] using emission
          lowerFunction := functionLowering
          lowerArguments := argumentLowering
          headerMember :=
            selectedFundef_mem header count check
        }⟩
  | counted count_ne value literal objectLocalEmission literalEmission =>
      have objectLocalCertificate :=
        Direct.Context.objectLocal_certificate objectLocalEmission
      have value_eq :
          value =
            .local read.sourceName read.sourceSurfaceType :=
        Except.ok.inj
          (objectLocalCertificate.1.symm.trans read.argumentEmission)
      subst value
      have objectType :
          read.sourceSurfaceType = .leanObjectPointer := by
        simpa [Surface.Expr.typeOf] using objectLocalCertificate.2
      let identifier := selectedIdentifier header count check
      let functionType :=
        Clight.CType.function
          (clightParameters clightContext count) .void
          Clight.defaultCallingConvention
      let surfaceFunction :=
        Direct.runtimeFunctionWithPrototype
          (countedOperation check) .void countedSurfaceParameters
      let clightFunction :=
        Clight.Expr.variable identifier functionType
      have identifierResolution :
          clightContext.identifier (countedOperation check) =
            some identifier := by
        simpa [operation, count_ne, identifier] using
          selectedIdentifier_eq header count check
      have typeLowering :
          ToClight.ofType clightContext
              (.function .void countedSurfaceParameters) =
            .ok functionType := by
        simpa [functionType, clightParameters, count_ne] using
          ofType_countedFunction clightContext
      have functionLowering :
          (ToClight.lowerExpr clightContext surfaceFunction).run
              loweringState =
            .ok
              ({ setup := [], value := clightFunction },
                loweringState) := by
        simpa [surfaceFunction, clightFunction, functionType,
          Direct.runtimeFunctionWithPrototype, ToClight.decayArray,
          Clight.Expr.typeOf] using
          ToClight.lower_global_expression clightContext loweringState
            (countedOperation check)
            (.function .void countedSurfaceParameters)
            identifier functionType identifierResolution typeLowering
      have literalLowering :=
        lowerEmittedNatLiteral directContext clightContext compatibility
          count literal loweringState literalEmission
      have argumentLowering :
          (ToClight.lowerExprList clightContext
            [.local read.sourceName read.sourceSurfaceType,
              literal]).run loweringState =
            .ok
              (([],
                [ToClight.decayArray
                    (ToClight.localExpr read.sourceBinding),
                  emittedNatLiteralClightExpr clightContext count]),
                loweringState) :=
        lower_two_expression_list clightContext loweringState
          (.local read.sourceName read.sourceSurfaceType) literal
          (ToClight.decayArray
            (ToClight.localExpr read.sourceBinding))
          (emittedNatLiteralClightExpr clightContext count)
          read.lowerExpression literalLowering
      exact
        ⟨{
          surfaceFunction := surfaceFunction
          surfaceArguments :=
            [.local read.sourceName read.sourceSurfaceType, literal]
          clightFunction := clightFunction
          clightArguments :=
            [ToClight.decayArray
                (ToClight.localExpr read.sourceBinding),
              emittedNatLiteralClightExpr clightContext count]
          surfaceFunction_eq := by
            simp [surfaceFunction, operation, surfaceParameters, count_ne]
          clightFunction_eq := by
            simp [clightFunction, identifier, functionType]
          objectType := objectType
          arguments := .counted count_ne literal literalEmission
          emission := by
            simpa [surfaceFunction, countedOperation,
              countedSurfaceParameters,
              Direct.runtimeCallWithPrototype] using emission
          lowerFunction := functionLowering
          lowerArguments := argumentLowering
          headerMember :=
            selectedFundef_mem header count check
        }⟩

end CertiLean.EmitC.OwnershipIncrement

/-!
## Lowering of the shared runtime-header types

`ToClight.ofType` lowers the generated `lean_object *` type to the Clight type
that the runtime-header prototypes use.
-/

namespace CertiLean.EmitC.RuntimeHeaderClight

open CertiLean.CompCert.V318

/-- `ToClight.ofType` lowers `lean_object *` to `objectPointerType context`. -/
theorem ofType_leanObjectPointer
    (context : ToClight.Context) :
    ToClight.ofType context .leanObjectPointer =
      .ok (RuntimeHeaderClight.objectPointerType context) := by
  simpa [RuntimeHeaderClight.objectPointerType,
    OwnershipHeaderClight.objectPointerType] using
    OwnershipIncrement.ofType_objectPointer context

/-- The Clight type of a prototyped runtime function with result `void`, parameter types `parameters` and the default
calling convention. -/
def voidFunctionType (parameters : List Clight.CType) : Clight.CType :=
  .function parameters .void Clight.defaultCallingConvention

/-- `ToClight.ofType` lowers the prototype with result `void` and Surface-C parameter types `parameters` to
`voidFunctionType clight` whenever `ToClight.ofTypes` lowers `parameters` to `clight`. -/
theorem ofType_voidFunction
    {context : ToClight.Context}
    {parameters : List Surface.CType}
    {clight : List Clight.CType}
    (lowered : ToClight.ofTypes context parameters = .ok clight) :
    ToClight.ofType context (.function .void parameters) =
      .ok (voidFunctionType clight) := by
  simp [ToClight.ofType, lowered, voidFunctionType,
    Bind.bind, Pure.pure, Except.bind, Except.pure]

end CertiLean.EmitC.RuntimeHeaderClight

/-!
## Generated direct-deletion calls

This module isolates the deterministic part of an LCNF direct
deletion: the pinned runtime prototype, exact function designator, captured
object argument, checked Clight lowering, and reconstructed-header membership.
-/

namespace CertiLean.EmitC.Delete

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement

/-- Checked Clight formal parameter list of `lean_del_object`: the single `lean_object *` parameter. -/
def clightParameters
    (context : ToClight.Context) : List Clight.CType :=
  [RuntimeHeaderClight.objectPointerType context]

/-- Clight designator of `lean_del_object`: the variable `header.identifier` of the `void` function type over
`clightParameters context`. -/
def functionExpression
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header :
      DeleteHeaderClight.HeaderBoundaryCertificate
        context runtimeHeader) : Clight.Expr :=
  .variable header.identifier
    (RuntimeHeaderClight.voidFunctionType (clightParameters context))

/-- Lowering the prototyped Surface-C designator of `DeleteHeaderClight.name` (`lean_del_object`) in any state yields
`functionExpression header` with no setup statements and leaves the state unchanged. -/
theorem lowerFunction
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header :
      DeleteHeaderClight.HeaderBoundaryCertificate
        context runtimeHeader)
    (state : ToClight.State) :
    (ToClight.lowerExpr context
      (Direct.runtimeFunctionWithPrototype
        DeleteHeaderClight.name .void Direct.objectParameterTypes)).run state =
      .ok
        ({ setup := []
           value := functionExpression header },
          state) := by
  simpa [Direct.runtimeFunctionWithPrototype, functionExpression,
    RuntimeHeaderClight.voidFunctionType, DeleteHeaderClight.spec,
    ToClight.decayArray, Clight.Expr.typeOf] using
    (ToClight.lower_global_expression context state
      DeleteHeaderClight.name (.function .void Direct.objectParameterTypes)
      header.identifier
      (RuntimeHeaderClight.voidFunctionType (clightParameters context))
      (by simpa [DeleteHeaderClight.spec] using header.identifier_eq)
      (RuntimeHeaderClight.ofType_voidFunction
        (by simp [Direct.objectParameterTypes, clightParameters,
          ToClight.ofTypes, RuntimeHeaderClight.ofType_leanObjectPointer,
          Bind.bind, Pure.pure, Except.bind, Except.pure])))

/-- Deterministic lowering certificate for the direct deletion of one captured object: exact lowering of the
`lean_del_object` designator and of the one-argument list, and reconstructed-header membership of its fundef. -/
structure LoweringCertificate
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      DeleteHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectId : FVarId}
    {sourceValue : rt.Value}
    (read :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory objectId sourceValue) : Type where
  clightArguments : List Clight.Expr
  lowerFunction :
    (ToClight.lowerExpr clightContext
      (Direct.runtimeFunctionWithPrototype
        DeleteHeaderClight.name .void Direct.objectParameterTypes)).run loweringState =
      .ok
        ({ setup := []
           value := functionExpression header },
          loweringState)
  lowerArguments :
    (ToClight.lowerExprList clightContext
      [.local read.sourceName read.sourceSurfaceType]).run loweringState =
      .ok (([], clightArguments), loweringState)
  clightArguments_eq :
    clightArguments =
      [ToClight.decayArray
        (ToClight.localExpr read.sourceBinding)]
  headerMember :
    (header.identifier,
      .function
        (RuntimeHeaderClight.externalFundef clightContext
          (DeleteHeaderClight.spec clightContext))) ∈
        runtimeHeader.definitions

/-- The `LoweringCertificate` of the captured object read `read` under `header`, built from `lowerFunction`, the
single-local argument lowering and `header.member`. -/
def loweringCertificate_of_emission
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      DeleteHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectId : FVarId}
    {sourceValue : rt.Value}
    (read :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory objectId sourceValue) :
    LoweringCertificate header read := by
  have argumentLowering :
      (ToClight.lowerExprList clightContext
        [.local read.sourceName read.sourceSurfaceType]).run loweringState =
        .ok
          (([],
            [ToClight.decayArray
              (ToClight.localExpr read.sourceBinding)]),
            loweringState) :=
    ToClight.lower_single_local_expression_list
      clightContext loweringState read.sourceBinding
      read.sourceName read.sourceSurfaceType read.sourceBindingLookup
  exact {
    clightArguments :=
      [ToClight.decayArray
        (ToClight.localExpr read.sourceBinding)]
    lowerFunction := lowerFunction header loweringState
    lowerArguments := argumentLowering
    clightArguments_eq := rfl
    headerMember := header.member
  }

end CertiLean.EmitC.Delete

/-!
## Generated ownership-decrement calls

This module isolates the deterministic part of an LCNF
nonpersistent decrement:

* successful emission certifies that the decrement count is one;
* the optional known-layout count selects the exact runtime entry point;
* the known-layout entry uses the pinned C `unsigned` prototype;
* the captured local and emitted natural literal lower to exact Clight
  expressions without changing translator state.

Target execution and runtime ownership behavior are kept in separate modules.
-/

namespace CertiLean.EmitC.OwnershipDecrement

open Lean
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement

/-- Runtime entry point selected for a decrement without a known layout: `lean_dec` if `check`, else `lean_dec_ref`. -/
def singleOperation (check : Bool) : String :=
  if check then "lean_dec" else "lean_dec_ref"

/-- Runtime entry point `lean_dec_ref_known` selected for a decrement with a known-layout count. -/
def knownLayoutOperation : String :=
  "lean_dec_ref_known"

/-- Runtime entry point selected by the complete decrement instruction: `singleOperation check` for `objects = none`,
else `knownLayoutOperation`. -/
def operation (check : Bool) (objects : Option Nat) : String :=
  match objects with
  | none => singleOperation check
  | some _ => knownLayoutOperation

/-- Surface-C prototype selected by the complete decrement instruction: `Direct.objectParameterTypes` for
`objects = none`, else `Direct.objectIndexParameterTypes`. -/
def surfaceParameters (objects : Option Nat) : List Surface.CType :=
  match objects with
  | none => Direct.objectParameterTypes
  | some _ => Direct.objectIndexParameterTypes

/-- Checked Clight formal parameter list of `lean_dec_ref_known`: `RuntimeHeaderClight.objectPointerType context` and
`RuntimeHeaderClight.uint32Type` (C `unsigned`). -/
def knownLayoutClightParameters
    (context : ToClight.Context) : List Clight.CType :=
  [RuntimeHeaderClight.objectPointerType context,
    RuntimeHeaderClight.uint32Type]

/-- Checked Clight prototype selected by the complete decrement instruction: `Delete.clightParameters context` for
`objects = none`, else `knownLayoutClightParameters context`. -/
def clightParameters
    (context : ToClight.Context)
    (objects : Option Nat) : List Clight.CType :=
  match objects with
  | none => Delete.clightParameters context
  | some _ => knownLayoutClightParameters context

/-- Reconstructed-header identifier selected for one decrement: that of `lean_dec` or `lean_dec_ref` (by `check`) for
`objects = none`, else that of `lean_dec_ref_known`. -/
def selectedIdentifier
    {context : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate
        context runtimeHeader)
    (check : Bool)
    (objects : Option Nat) : Clight.Ident :=
  match objects with
  | none => if check then header.dec.identifier else header.decRef.identifier
  | some _ => header.knownLayout.identifier

/-- Reconstructed-header fundef selected for one decrement: the external definition of `lean_dec` or `lean_dec_ref`
(by `check`) for `objects = none`, else that of `lean_dec_ref_known`. -/
def selectedFundef
    (context : ToClight.Context)
    (check : Bool)
    (objects : Option Nat) : Clight.Fundef :=
  match objects with
  | none =>
      if check then
        RuntimeHeaderClight.externalFundef context
          (OwnershipDecrementHeaderClight.decSpec context)
      else
        RuntimeHeaderClight.externalFundef context
          (OwnershipDecrementHeaderClight.decRefSpec context)
  | some _ =>
      RuntimeHeaderClight.externalFundef context
        (OwnershipDecrementHeaderClight.knownLayoutSpec context)

/-- The selected runtime operation name `operation check objects` resolves to
`selectedIdentifier header check objects`. -/
theorem selectedIdentifier_eq
    {context : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate
        context runtimeHeader)
    (check : Bool)
    (objects : Option Nat) :
    context.identifier (operation check objects) =
      some (selectedIdentifier header check objects) := by
  cases objects with
  | none =>
      cases check
      · simpa [operation, singleOperation, selectedIdentifier,
          OwnershipDecrementHeaderClight.decRefSpec,
          OwnershipDecrementHeaderClight.oneArgumentSpec] using
          header.decRef.identifier_eq
      · simpa [operation, singleOperation, selectedIdentifier,
          OwnershipDecrementHeaderClight.decSpec,
          OwnershipDecrementHeaderClight.oneArgumentSpec] using
          header.dec.identifier_eq
  | some objectCount =>
      simpa [operation, knownLayoutOperation, selectedIdentifier,
        OwnershipDecrementHeaderClight.knownLayoutSpec] using
        header.knownLayout.identifier_eq

/-- The selected reconstructed-header fundef occurs at its selected identifier in `runtimeHeader.definitions`. -/
theorem selectedFundef_mem
    {context : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate
        context runtimeHeader)
    (check : Bool)
    (objects : Option Nat) :
    (selectedIdentifier header check objects,
      .function (selectedFundef context check objects)) ∈
        runtimeHeader.definitions := by
  cases objects with
  | none =>
      cases check
      · simpa [selectedIdentifier, selectedFundef] using
          header.decRef.member
      · simpa [selectedIdentifier, selectedFundef] using
          header.dec.member
  | some objectCount =>
      simpa [selectedIdentifier, selectedFundef] using
        header.knownLayout.member

/-- Type of the selected reconstructed-header fundef: a `void` function over `clightParameters context objects` with
the default calling convention. -/
theorem selectedFundef_type
    (context : ToClight.Context)
    (check : Bool)
    (objects : Option Nat) :
    ClightSemantics.fundefType
        (selectedFundef context check objects) =
      .function (clightParameters context objects) .void
        Clight.defaultCallingConvention := by
  cases objects with
  | none =>
      cases check <;>
        simp [selectedFundef, clightParameters, Delete.clightParameters,
          RuntimeHeaderClight.externalFundef_type,
          OwnershipDecrementHeaderClight.decSpec,
          OwnershipDecrementHeaderClight.decRefSpec,
          OwnershipDecrementHeaderClight.oneArgumentSpec]
  | some objectCount =>
      simp [selectedFundef, clightParameters,
        knownLayoutClightParameters,
        RuntimeHeaderClight.externalFundef_type,
        OwnershipDecrementHeaderClight.knownLayoutSpec]

/-- The selected reconstructed-header fundef is the external function named `operation check objects` with parameters
`clightParameters context objects`, result `void` and the default calling convention. -/
theorem selectedFundef_eq_external
    (context : ToClight.Context)
    (check : Bool)
    (objects : Option Nat) :
    selectedFundef context check objects =
      .external
        (ToClight.externalFunction context (operation check objects)
          (ToClight.externalSignature
            (clightParameters context objects) .void
            Clight.defaultCallingConvention))
        (clightParameters context objects) .void
        Clight.defaultCallingConvention := by
  cases objects with
  | none =>
      cases check <;>
        simp [selectedFundef, operation, singleOperation,
          clightParameters, Delete.clightParameters,
          OwnershipDecrementHeaderClight.decSpec,
          OwnershipDecrementHeaderClight.decRefSpec,
          OwnershipDecrementHeaderClight.oneArgumentSpec,
          RuntimeHeaderClight.externalFundef]
  | some objectCount =>
      simp [selectedFundef, operation, knownLayoutOperation,
        clightParameters, knownLayoutClightParameters,
        OwnershipDecrementHeaderClight.knownLayoutSpec,
        RuntimeHeaderClight.externalFundef]

/-- Surface and Clight argument lists selected for one decrement call: the captured local alone for `objects = none`,
or the captured local followed by the exact natural literal emitted for the known-layout count. -/
inductive ArgumentCertificate
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectId : FVarId}
    {sourceValue : rt.Value}
    (read :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory objectId sourceValue) :
    Option Nat → List Surface.Expr → List Clight.Expr → Type where
  | single :
      ArgumentCertificate read none
        [.local read.sourceName read.sourceSurfaceType]
        [ToClight.decayArray
          (ToClight.localExpr read.sourceBinding)]
  | knownLayout
      (objectCount : Nat)
      (literal : Surface.Expr)
      (literalEmission :
        Direct.natLiteral directContext objectCount = .ok literal) :
      ArgumentCertificate read (some objectCount)
        [.local read.sourceName read.sourceSurfaceType, literal]
        [ToClight.decayArray
            (ToClight.localExpr read.sourceBinding),
          emittedNatLiteralClightExpr clightContext objectCount]

/-- The complete checked lowering of the exact generated ownership-decrement call; `count_eq` records that the
decrement count is one. -/
structure LoweringCertificate
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {runtimeHeader : Program.HeaderBoundary}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate
        clightContext runtimeHeader)
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {objectId : FVarId}
    {sourceValue : rt.Value}
    (read :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps memory objectId sourceValue)
    (count : Nat)
    (check : Bool)
    (objects : Option Nat) : Type where
  surfaceFunction : Surface.Expr
  surfaceArguments : List Surface.Expr
  clightFunction : Clight.Expr
  clightArguments : List Clight.Expr
  count_eq : count = 1
  surfaceFunction_eq :
    surfaceFunction =
      Direct.runtimeFunctionWithPrototype
        (operation check objects) .void (surfaceParameters objects)
  clightFunction_eq :
    clightFunction =
      .variable (selectedIdentifier header check objects)
        (.function (clightParameters clightContext objects) .void
          Clight.defaultCallingConvention)
  arguments :
    ArgumentCertificate read objects surfaceArguments clightArguments
  emission :
    Direct.emitDecrement directContext objectId count check objects =
      .ok
        (.expression
          (.call surfaceFunction surfaceArguments .void))
  lowerFunction :
    (ToClight.lowerExpr clightContext surfaceFunction).run
        loweringState =
      .ok
        ({ setup := [], value := clightFunction },
          loweringState)
  lowerArguments :
    (ToClight.lowerExprList clightContext surfaceArguments).run
        loweringState =
      .ok (([], clightArguments), loweringState)
  headerMember :
    (selectedIdentifier header check objects,
      .function (selectedFundef clightContext check objects)) ∈
        runtimeHeader.definitions

end CertiLean.EmitC.OwnershipDecrement
