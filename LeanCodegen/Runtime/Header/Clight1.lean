/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Extern

/-!
# The runtime header before `SimplLocals`

CompCert's `clightgen` fixtures are exported after `SimplLocals`, but the backend
theorem starts at Clight1, where parameters and source locals live in memory. This
module restores the Clight1 forms of the header helpers: boxing, initialization,
natural literals and scalar boxing, and the source-stage runtime header that contains them.
-/

/-!
## Source-stage initialization header helpers

The checked initialization-header fixtures are exported after CompCert's
`SimplLocals` pass. Backend composition begins with Clight1, where
parameters and source locals are memory variables. This module reconstructs
the source-stage forms independently of any generated-main proof.

Only `lean_io_result_mk_ok` has a lifted source local in this header slice.
The result temporary of `lean_box` is not a source local; the helper has one
memory-bound parameter and no variables.
-/

namespace LeanCodegen.EmitC.Clight1.InitializationHeader

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

abbrev Binding := RestoreLiftedBindings.Binding

/-- Clight1 form of the source inline `lean_box`. -/
def boxFunction
    (context : ToClight.Context)
    (ids : InitializationHeaderClight.Identifiers) : Clight.Function :=
  RestoreLiftedBindings.function []
    (InitializationHeaderClight.boxFunction context ids)

/-- Source-stage expression returned by `lean_box`. -/
def boxExpression
    (context : ToClight.Context)
    (ids : InitializationHeaderClight.Identifiers) : Clight.Expr :=
  RestoreLiftedBindings.expression
    (InitializationHeaderClight.boxFunction context ids).parameters
    (InitializationHeaderClight.boxExpression context ids)

/-- The sole source local lifted from `lean_io_result_mk_ok`. -/
def mkOkLiftedVariables
    (context : ToClight.Context)
    (ids : InitializationHeaderClight.Identifiers) :
    List Binding := [
  (ids.mkOkResult, InitializationHeaderClight.objectPointerType context)
]

/-- Clight1 form of the source inline `lean_io_result_mk_ok`. -/
def mkOkFunction
    (context : ToClight.Context)
    (ids : InitializationHeaderClight.Identifiers) : Clight.Function :=
  RestoreLiftedBindings.function
    (mkOkLiftedVariables context ids)
    (InitializationHeaderClight.mkOkFunction context ids)

@[simp]
theorem boxFunction_parameters
    (context : ToClight.Context)
    (ids : InitializationHeaderClight.Identifiers) :
    (boxFunction context ids).parameters =
      [(ids.boxParameter, InitializationHeaderClight.sizeType context)] := by
  rfl

@[simp]
theorem boxFunction_variables
    (context : ToClight.Context)
    (ids : InitializationHeaderClight.Identifiers) :
    (boxFunction context ids).variables = [] := by
  rfl

@[simp]
theorem boxFunction_body
    (context : ToClight.Context)
    (ids : InitializationHeaderClight.Identifiers) :
    (boxFunction context ids).body =
      .return (some (boxExpression context ids)) := by
  rfl

theorem boxFunction_type
    (context : ToClight.Context)
    (ids : InitializationHeaderClight.Identifiers) :
    ClightSemantics.functionType (boxFunction context ids) =
      InitializationHeaderClight.boxFunctionType context := by
  rfl

end LeanCodegen.EmitC.Clight1.InitializationHeader

/-!
## Source-stage natural-literal header helpers

The checked literal-helper fixtures are exported after CompCert's
`SimplLocals` pass. Both helpers have a source parameter and no source local
variables, so restoring their Clight1 form changes parameter reads from
temporary reads to memory-variable reads while preserving generated call
temporaries.
-/

namespace LeanCodegen.EmitC.Clight1.LiteralHeader

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/-- Clight1 form of the source inline `lean_usize_to_nat`. -/
def usizeToNatFunction
    (context : ToClight.Context)
    (initializationIds : InitializationHeaderClight.Identifiers)
    (ids : LiteralInlineClight.Identifiers) : Clight.Function :=
  RestoreLiftedBindings.function []
    (LiteralInlineClight.usizeToNatFunction
      context initializationIds ids)

/-- Clight1 form of the source inline `lean_unsigned_to_nat`. -/
def unsignedToNatFunction
    (context : ToClight.Context)
    (ids : LiteralInlineClight.Identifiers) : Clight.Function :=
  RestoreLiftedBindings.function []
    (LiteralInlineClight.unsignedToNatFunction context ids)

/-- Restored memory-bound branch condition of `lean_usize_to_nat`. -/
def smallNatCondition
    (context : ToClight.Context)
    (ids : LiteralInlineClight.Identifiers) : Clight.Expr :=
  .binary .lessEqual
    (.variable ids.parameter (LiteralInlineClight.sizeType context))
    (LiteralInlineClight.smallNatLimitExpression context)
    LiteralInlineClight.signedIntType

/-- Restored tagged branch of `lean_usize_to_nat`. -/
def usizeToNatSmallBranch
    (context : ToClight.Context)
    (initializationIds : InitializationHeaderClight.Identifiers)
    (ids : LiteralInlineClight.Identifiers) : Clight.Statement :=
  .sequence
    (.call (some ids.firstCallTemporary)
      (LiteralInlineClight.boxFunctionExpression
        context initializationIds)
      [.variable ids.parameter
        (LiteralInlineClight.sizeType context)])
    (.return
      (some
        (.tempVariable ids.firstCallTemporary
          (LiteralInlineClight.objectPointerType context))))

/-- Restored large-natural branch of `lean_usize_to_nat`. -/
def usizeToNatLargeBranch
    (context : ToClight.Context)
    (ids : LiteralInlineClight.Identifiers) : Clight.Statement :=
  .sequence
    (.call (some ids.secondCallTemporary)
      (LiteralInlineClight.bigUSizeToNatFunctionExpression context ids)
      [.variable ids.parameter
        (LiteralInlineClight.sizeType context)])
    (.return
      (some
        (.tempVariable ids.secondCallTemporary
          (LiteralInlineClight.objectPointerType context))))

/-- Restored body of `lean_unsigned_to_nat`. -/
def unsignedToNatBody
    (context : ToClight.Context)
    (ids : LiteralInlineClight.Identifiers) : Clight.Statement :=
  .sequence
    (.call (some ids.firstCallTemporary)
      (LiteralInlineClight.usizeToNatFunctionExpression context ids)
      [.variable ids.parameter LiteralInlineClight.uint32Type])
    (.return
      (some
        (.tempVariable ids.firstCallTemporary
          (LiteralInlineClight.objectPointerType context))))

theorem usizeToNatFunction_body
    (context : ToClight.Context)
    (initializationIds : InitializationHeaderClight.Identifiers)
    (ids : LiteralInlineClight.Identifiers)
    (parameter_ne_first :
      ids.parameter ≠ ids.firstCallTemporary)
    (parameter_ne_second :
      ids.parameter ≠ ids.secondCallTemporary) :
    (usizeToNatFunction context initializationIds ids).body =
      .ifThenElse
        (smallNatCondition context ids)
        (usizeToNatSmallBranch context initializationIds ids)
        (usizeToNatLargeBranch context ids) := by
  by_cases width : context.target.pointerBits = 32 <;>
  simp [usizeToNatFunction, RestoreLiftedBindings.function,
    RestoreLiftedBindings.statement,
    RestoreLiftedBindings.expression,
    RestoreLiftedBindings.bindingType?,
    LiteralInlineClight.usizeToNatFunction,
    LiteralInlineClight.smallNatCondition,
    LiteralInlineClight.smallNatLimitExpression,
    LiteralInlineClight.sizeMaximumExpression,
    LiteralInlineClight.usizeToNatSmallBranch,
    LiteralInlineClight.usizeToNatLargeBranch,
    LiteralInlineClight.boxFunctionExpression,
    LiteralInlineClight.bigUSizeToNatFunctionExpression,
    InitializationHeaderClight.one,
    smallNatCondition, usizeToNatSmallBranch,
    usizeToNatLargeBranch, parameter_ne_first,
    parameter_ne_second, width]

theorem unsignedToNatFunction_body
    (context : ToClight.Context)
    (ids : LiteralInlineClight.Identifiers)
    (parameter_ne_first :
      ids.parameter ≠ ids.firstCallTemporary) :
    (unsignedToNatFunction context ids).body =
      unsignedToNatBody context ids := by
  simp [unsignedToNatFunction, RestoreLiftedBindings.function,
    RestoreLiftedBindings.statement,
    RestoreLiftedBindings.expression,
    RestoreLiftedBindings.bindingType?,
    LiteralInlineClight.unsignedToNatFunction,
    LiteralInlineClight.usizeToNatFunctionExpression,
    unsignedToNatBody, parameter_ne_first]

@[simp]
theorem usizeToNatFunction_parameters
    (context : ToClight.Context)
    (initializationIds : InitializationHeaderClight.Identifiers)
    (ids : LiteralInlineClight.Identifiers) :
    (usizeToNatFunction context initializationIds ids).parameters =
      [(ids.parameter, LiteralInlineClight.sizeType context)] := by
  rfl

@[simp]
theorem usizeToNatFunction_variables
    (context : ToClight.Context)
    (initializationIds : InitializationHeaderClight.Identifiers)
    (ids : LiteralInlineClight.Identifiers) :
    (usizeToNatFunction context initializationIds ids).variables = [] := by
  rfl

theorem usizeToNatFunction_type
    (context : ToClight.Context)
    (initializationIds : InitializationHeaderClight.Identifiers)
    (ids : LiteralInlineClight.Identifiers) :
    ClightSemantics.functionType
        (usizeToNatFunction context initializationIds ids) =
      LiteralInlineClight.usizeToNatFunctionType context := by
  rfl

@[simp]
theorem unsignedToNatFunction_parameters
    (context : ToClight.Context)
    (ids : LiteralInlineClight.Identifiers) :
    (unsignedToNatFunction context ids).parameters =
      [(ids.parameter, LiteralInlineClight.uint32Type)] := by
  rfl

@[simp]
theorem unsignedToNatFunction_variables
    (context : ToClight.Context)
    (ids : LiteralInlineClight.Identifiers) :
    (unsignedToNatFunction context ids).variables = [] := by
  rfl

theorem unsignedToNatFunction_type
    (context : ToClight.Context)
    (ids : LiteralInlineClight.Identifiers) :
    ClightSemantics.functionType (unsignedToNatFunction context ids) =
      LiteralInlineClight.unsignedToNatFunctionType context := by
  rfl

end LeanCodegen.EmitC.Clight1.LiteralHeader

/-!
## Source-stage Lean runtime header

`RuntimeHeaderClight` retains the independently checked Clight2 fixtures
exported after CompCert's `SimplLocals` pass. Backend composition
starts one pass earlier. This module constructs the corresponding Clight1
header, using memory-bound parameter reads in every internal helper while
leaving external declarations, globals, and public ordering unchanged. It defines
no function of `EmitC.UIntHeaderClight.definitions`, such as `lean_uint8_dec_eq`: a lowered
unit that declares one defines it by its table body (`ToClight.headerBodies`).
-/

namespace LeanCodegen.EmitC.Clight1.RuntimeHeader

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

export LeanCodegen.EmitC.ToClight (Result)

/-- Construct one stage-consistent Clight1 runtime header: the internal helpers `lean_box`,
`lean_io_result_mk_ok`, `lean_usize_to_nat`, `lean_unsigned_to_nat`, `lean_alloc_ctor` and
`lean_ctor_set`, then the external declarations of
`RuntimeHeaderClight.externalSpecsWithInitializers`. -/
def build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String) :
    Result Program.HeaderBoundary := do
  let onceCellIds ← OnceCellClight.identifiers context
  let initializationIds ← RuntimeHeaderClight.identifiers context
  let literalIds ← LiteralInlineClight.identifiers context
  let externalDefinitions ←
    (RuntimeHeaderClight.externalSpecsWithInitializers
      context importedInitializationFunctions).mapM
        (RuntimeHeaderClight.lowerExternal context)
  let definitions := [
    (initializationIds.box,
      .function (.internal
        (InitializationHeader.boxFunction
          context initializationIds))),
    (initializationIds.mkOk,
      .function (.internal
        (InitializationHeader.mkOkFunction
          context initializationIds))),
    (literalIds.usizeToNat,
      .function (.internal
        (LiteralHeader.usizeToNatFunction
          context initializationIds literalIds))),
    (literalIds.unsignedToNat,
      .function (.internal
        (LiteralHeader.unsignedToNatFunction context literalIds))),
    (initializationIds.allocCtor,
      .function
        (InitializationHeaderClight.allocCtorFundef context)),
    (initializationIds.ctorSet,
      .function
        (InitializationHeaderClight.ctorSetFundef context))
  ] ++ externalDefinitions
  pure {
    compositeTypes := [OnceCellClight.composite onceCellIds]
    definitions
    publicInDefinitionOrder :=
      [initializationIds.allocCtor, initializationIds.ctorSet] ++
        externalDefinitions.map Prod.fst
  }

/--
All data exposed by one successful source-stage runtime-header construction.
Keeping this witness central avoids replaying the monadic construction in
each boundary-specific certificate theorem.
-/
structure BuildWitness
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary) : Type where
  onceCellIds : OnceCellClight.Identifiers
  initializationIds : InitializationHeaderClight.Identifiers
  literalIds : LiteralInlineClight.Identifiers
  externalDefinitions : List (Clight.Ident × Clight.GlobDef)
  onceCellIdentifiers_eq :
    OnceCellClight.identifiers context = .ok onceCellIds
  initializationIdentifiers_eq :
    RuntimeHeaderClight.identifiers context = .ok initializationIds
  literalIdentifiers_eq :
    LiteralInlineClight.identifiers context = .ok literalIds
  externalDefinitions_eq :
    (RuntimeHeaderClight.externalSpecsWithInitializers
      context importedInitializationFunctions).mapM
        (RuntimeHeaderClight.lowerExternal context) =
      .ok externalDefinitions
  compositeTypes_eq :
    header.compositeTypes = [OnceCellClight.composite onceCellIds]
  boxMember :
    (initializationIds.box,
      .function (.internal
        (InitializationHeader.boxFunction
          context initializationIds))) ∈ header.definitions
  mkOkMember :
    (initializationIds.mkOk,
      .function (.internal
        (InitializationHeader.mkOkFunction
          context initializationIds))) ∈ header.definitions
  usizeToNatMember :
    (literalIds.usizeToNat,
      .function (.internal
        (LiteralHeader.usizeToNatFunction
          context initializationIds literalIds))) ∈ header.definitions
  unsignedToNatMember :
    (literalIds.unsignedToNat,
      .function (.internal
        (LiteralHeader.unsignedToNatFunction context literalIds))) ∈
      header.definitions
  allocCtorMember :
    (initializationIds.allocCtor,
      .function (InitializationHeaderClight.allocCtorFundef context)) ∈
      header.definitions
  ctorSetMember :
    (initializationIds.ctorSet,
      .function (InitializationHeaderClight.ctorSetFundef context)) ∈
      header.definitions
  externalMember :
    ∀ definition ∈ externalDefinitions,
      definition ∈ header.definitions

/-- Extract the reusable construction witness from a successful build. -/
theorem buildWitness_nonempty
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (built :
      build context importedInitializationFunctions = .ok header) :
    Nonempty
      (BuildWitness context importedInitializationFunctions header) := by
  lowering_cases built [build]
    with onceCellIds initializationIds literalIds externalDefinitions
  subst built
  exact ⟨{
    onceCellIds
    initializationIds
    literalIds
    externalDefinitions
    onceCellIdentifiers_eq := honceCellIds
    initializationIdentifiers_eq := hinitializationIds
    literalIdentifiers_eq := hliteralIds
    externalDefinitions_eq := hexternalDefinitions
    compositeTypes_eq := rfl
    boxMember := by simp
    mkOkMember := by simp
    usizeToNatMember := by simp
    unsignedToNatMember := by simp
    allocCtorMember := by simp
    ctorSetMember := by simp
    externalMember := by
      intro definition member
      exact List.mem_append_right _ member
  }⟩

/-- Identifier facts for the initialization helper slice. -/
structure InitializationIdentifierCertificate
    (context : ToClight.Context)
    (ids : InitializationHeaderClight.Identifiers) : Prop where
  boxIdentifier_eq :
    context.identifier "lean_box" = some ids.box
  boxParameterIdentifier_eq :
    context.identifier "n" = some ids.boxParameter
  mkOkIdentifier_eq :
    context.identifier "lean_io_result_mk_ok" = some ids.mkOk
  mkOkParameterIdentifier_eq :
    context.identifier "value" = some ids.mkOkParameter
  mkOkResultIdentifier_eq :
    context.identifier "result" = some ids.mkOkResult
  allocCtorIdentifier_eq :
    context.identifier "lean_alloc_ctor" = some ids.allocCtor
  ctorSetIdentifier_eq :
    context.identifier "lean_ctor_set" = some ids.ctorSet

/-- Successful initialization-identifier resolution exposes every lookup. -/
theorem initializationIdentifierCertificate_of_identifiers
    (context : ToClight.Context)
    (ids : InitializationHeaderClight.Identifiers)
    (resolved :
      RuntimeHeaderClight.identifiers context = .ok ids) :
    InitializationIdentifierCertificate context ids := by
  unfold RuntimeHeaderClight.identifiers at resolved
  cases boxResult : context.identifier "lean_box" with
  | none =>
      simp only [boxResult] at resolved
      cases resolved
  | some box =>
      cases boxParameterResult : context.identifier "n" with
      | none =>
          simp only [boxResult, boxParameterResult] at resolved
          cases resolved
      | some boxParameter =>
          cases mkOkResult :
              context.identifier "lean_io_result_mk_ok" with
          | none =>
              simp only [boxResult, boxParameterResult, mkOkResult]
                at resolved
              cases resolved
          | some mkOk =>
              cases mkOkParameterResult : context.identifier "value" with
              | none =>
                  simp only [boxResult, boxParameterResult, mkOkResult,
                    mkOkParameterResult] at resolved
                  cases resolved
              | some mkOkParameter =>
                  cases mkOkResultResult :
                      context.identifier "result" with
                  | none =>
                      simp only [boxResult, boxParameterResult, mkOkResult,
                        mkOkParameterResult, mkOkResultResult] at resolved
                      cases resolved
                  | some mkOkResultIdentifier =>
                      cases mkOkAllocTemporaryResult :
                          context.freshIdentifier 0 with
                      | none =>
                          simp only [boxResult, boxParameterResult,
                            mkOkResult, mkOkParameterResult,
                            mkOkResultResult, mkOkAllocTemporaryResult]
                            at resolved
                          cases resolved
                      | some mkOkAllocTemporary =>
                          cases allocCtorResult :
                              context.identifier "lean_alloc_ctor" with
                          | none =>
                              simp only [boxResult, boxParameterResult,
                                mkOkResult, mkOkParameterResult,
                                mkOkResultResult, mkOkAllocTemporaryResult,
                                allocCtorResult] at resolved
                              cases resolved
                          | some allocCtor =>
                              cases ctorSetResult :
                                  context.identifier "lean_ctor_set" with
                              | none =>
                                  simp only [boxResult, boxParameterResult,
                                    mkOkResult, mkOkParameterResult,
                                    mkOkResultResult,
                                    mkOkAllocTemporaryResult,
                                    allocCtorResult, ctorSetResult]
                                    at resolved
                                  cases resolved
                              | some ctorSet =>
                                  simp only [boxResult, boxParameterResult,
                                    mkOkResult, mkOkParameterResult,
                                    mkOkResultResult,
                                    mkOkAllocTemporaryResult,
                                    allocCtorResult, ctorSetResult,
                                    Pure.pure, Except.pure] at resolved
                                  injection resolved with ids_eq
                                  subst ids
                                  exact {
                                    boxIdentifier_eq := boxResult
                                    boxParameterIdentifier_eq :=
                                      boxParameterResult
                                    mkOkIdentifier_eq := mkOkResult
                                    mkOkParameterIdentifier_eq :=
                                      mkOkParameterResult
                                    mkOkResultIdentifier_eq :=
                                      mkOkResultResult
                                    allocCtorIdentifier_eq := allocCtorResult
                                    ctorSetIdentifier_eq := ctorSetResult
                                  }

/-- Source-stage initialization boundary retained by the runtime header. -/
structure InitializationBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (ids : InitializationHeaderClight.Identifiers) : Prop
    extends InitializationIdentifierCertificate context ids where
  boxMember :
    (ids.box,
      .function (.internal
        (InitializationHeader.boxFunction context ids))) ∈
      header.definitions
  mkOkMember :
    (ids.mkOk,
      .function (.internal
        (InitializationHeader.mkOkFunction context ids))) ∈
      header.definitions
  allocCtorMember :
    (ids.allocCtor,
      .function (InitializationHeaderClight.allocCtorFundef context)) ∈
      header.definitions
  ctorSetMember :
    (ids.ctorSet,
      .function (InitializationHeaderClight.ctorSetFundef context)) ∈
      header.definitions

/-- Successful construction exposes the full source-stage initialization slice. -/
theorem initializationBoundaryCertificate_of_build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (built :
      build context importedInitializationFunctions = .ok header) :
    ∃ ids, InitializationBoundaryCertificate context header ids := by
  obtain ⟨witness⟩ :=
    buildWitness_nonempty
      context importedInitializationFunctions header built
  let identifiers :=
    initializationIdentifierCertificate_of_identifiers
      context witness.initializationIds
      witness.initializationIdentifiers_eq
  exact ⟨witness.initializationIds, {
    toInitializationIdentifierCertificate := identifiers
    boxMember := witness.boxMember
    mkOkMember := witness.mkOkMember
    allocCtorMember := witness.allocCtorMember
    ctorSetMember := witness.ctorSetMember
  }⟩

/-- Box-only view of the source-stage runtime header. -/
structure BoxBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) : Type where
  ids : InitializationHeaderClight.Identifiers
  initialization : InitializationBoundaryCertificate context header ids

namespace BoxBoundaryCertificate

def boxIdentifier
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : BoxBoundaryCertificate context header) :
    Clight.Ident :=
  certificate.ids.box

theorem boxIdentifier_eq
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : BoxBoundaryCertificate context header) :
    context.identifier "lean_box" = some certificate.boxIdentifier := by
  exact certificate.initialization.boxIdentifier_eq

theorem boxMember
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : BoxBoundaryCertificate context header) :
    (certificate.boxIdentifier,
      .function (.internal
        (InitializationHeader.boxFunction context certificate.ids))) ∈
      header.definitions := by
  exact certificate.initialization.boxMember

end BoxBoundaryCertificate

/-- Successful construction exposes the source-stage internal boxing helper. -/
theorem boxBoundaryCertificate_of_build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (built :
      build context importedInitializationFunctions = .ok header) :
    Nonempty (BoxBoundaryCertificate context header) := by
  obtain ⟨ids, initialization⟩ :=
    initializationBoundaryCertificate_of_build
      context importedInitializationFunctions header built
  exact ⟨{ ids, initialization }⟩

/--
Every external declaration in the ordinary runtime specification remains
present unchanged in the source-stage header.
-/
theorem externalBoundaryCertificate_of_build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (specification : RuntimeHeaderClight.ExternalSpec)
    (specificationMember :
      specification ∈ RuntimeHeaderClight.externalSpecs context)
    (built :
      build context importedInitializationFunctions = .ok header) :
    Nonempty
      (RuntimeHeaderClight.ExternalBoundaryCertificate
        context header specification) := by
  obtain ⟨witness⟩ :=
    buildWitness_nonempty
      context importedInitializationFunctions header built
  have allMember :
      specification ∈
        RuntimeHeaderClight.externalSpecsWithInitializers
          context importedInitializationFunctions := by
    exact List.mem_append_left _ specificationMember
  obtain ⟨identifier, identifier_eq, definitionMember⟩ :=
    RuntimeHeaderClight.lowerExternal_mem_of_mapM
      context allMember witness.externalDefinitions_eq
  exact ⟨{
    identifier
    identifier_eq
    member := witness.externalMember _ definitionMember
  }⟩

end LeanCodegen.EmitC.Clight1.RuntimeHeader

/-!
## Source-stage internal boxing header

This module is the Clight1 counterpart of `BoxHeaderClight`.  It re-exports
that namespace's generated-call name, identifiers and function type, but its
exact member is the memory-bound function reconstructed before CompCert's
`SimplLocals` pass.
-/

namespace LeanCodegen.EmitC.Clight1.BoxHeader

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

export LeanCodegen.EmitC.BoxHeaderClight (boxName Identifiers boxFunctionType)

def boxFunction
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Function :=
  InitializationHeader.boxFunction context ids

/-- Box-only view of a source-stage runtime header. -/
structure HeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) : Type where
  runtime : RuntimeHeader.BoxBoundaryCertificate context header

namespace HeaderBoundaryCertificate

def ids
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    Identifiers :=
  certificate.runtime.ids

def boxIdentifier
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    Clight.Ident :=
  certificate.runtime.boxIdentifier

theorem boxIdentifier_eq
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    context.identifier boxName = some certificate.boxIdentifier := by
  simpa [boxName, boxIdentifier] using
    certificate.runtime.boxIdentifier_eq

theorem boxMember
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : HeaderBoundaryCertificate context header) :
    (certificate.boxIdentifier,
      .function (.internal (boxFunction context certificate.ids))) ∈
        header.definitions := by
  simpa [boxIdentifier, ids, boxFunction] using
    certificate.runtime.boxMember

end HeaderBoundaryCertificate

theorem boxFunction_type
    (context : ToClight.Context)
    (ids : Identifiers) :
    ClightSemantics.functionType (boxFunction context ids) =
      boxFunctionType context := by
  rfl

/-- A successful source-stage runtime-header build exposes `lean_box`. -/
theorem certificate_of_build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (built :
      RuntimeHeader.build context importedInitializationFunctions =
        .ok header) :
    Nonempty (HeaderBoundaryCertificate context header) := by
  obtain ⟨runtime⟩ :=
    RuntimeHeader.boxBoundaryCertificate_of_build
      context importedInitializationFunctions header built
  exact ⟨{ runtime }⟩

end LeanCodegen.EmitC.Clight1.BoxHeader

/-!
## Source-stage literal runtime header

This module exposes the complete runtime-header slice used by literal
lowering before CompCert's `SimplLocals` pass. The two inline natural helpers
and their `lean_box` dependency are the restored Clight1 functions; the three
exported literal operations are unchanged external declarations.
-/

namespace LeanCodegen.EmitC.Clight1.LiteralRuntimeHeader

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/-- Source-stage inline helper slice used by natural literals. -/
structure InlineBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) : Type where
  initializationIds : InitializationHeaderClight.Identifiers
  literalIds : LiteralInlineClight.Identifiers
  initializationIdentifiers :
    RuntimeHeader.InitializationIdentifierCertificate
      context initializationIds
  literalIdentifiers :
    LiteralInlineClight.IdentifierCertificate context literalIds
  boxMember :
    (initializationIds.box,
      .function (.internal
        (InitializationHeader.boxFunction
          context initializationIds))) ∈
      header.definitions
  usizeToNatMember :
    (literalIds.usizeToNat,
      .function (.internal
        (LiteralHeader.usizeToNatFunction
          context initializationIds literalIds))) ∈
      header.definitions
  unsignedToNatMember :
    (literalIds.unsignedToNat,
      .function (.internal
        (LiteralHeader.unsignedToNatFunction context literalIds))) ∈
      header.definitions

/--
The complete source-stage boundary used by emitted natural and string
literals.
-/
structure BoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) : Type where
  inline : InlineBoundaryCertificate context header
  external : LiteralHeaderClight.ExternalBoundaryCertificate context header

namespace BoundaryCertificate

def initializationIds
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : BoundaryCertificate context header) :
    InitializationHeaderClight.Identifiers :=
  certificate.inline.initializationIds

def literalIds
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : BoundaryCertificate context header) :
    LiteralInlineClight.Identifiers :=
  certificate.inline.literalIds

theorem boxMember
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : BoundaryCertificate context header) :
    (certificate.initializationIds.box,
      .function (.internal
        (InitializationHeader.boxFunction
          context certificate.initializationIds))) ∈
      header.definitions := by
  exact certificate.inline.boxMember

theorem usizeToNatMember
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : BoundaryCertificate context header) :
    (certificate.literalIds.usizeToNat,
      .function (.internal
        (LiteralHeader.usizeToNatFunction
          context certificate.initializationIds
          certificate.literalIds))) ∈
      header.definitions := by
  exact certificate.inline.usizeToNatMember

theorem unsignedToNatMember
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : BoundaryCertificate context header) :
    (certificate.literalIds.unsignedToNat,
      .function (.internal
        (LiteralHeader.unsignedToNatFunction
          context certificate.literalIds))) ∈
      header.definitions := by
  exact certificate.inline.unsignedToNatMember

theorem boxIdentifier_eq
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : BoundaryCertificate context header) :
    context.identifier "lean_box" =
      some certificate.initializationIds.box := by
  exact certificate.inline.initializationIdentifiers.boxIdentifier_eq

theorem usizeToNatIdentifier_eq
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : BoundaryCertificate context header) :
    context.identifier LiteralInlineClight.usizeToNatName =
      some certificate.literalIds.usizeToNat := by
  exact certificate.inline.literalIdentifiers.usizeToNatIdentifier_eq

theorem unsignedToNatIdentifier_eq
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    (certificate : BoundaryCertificate context header) :
    context.identifier LiteralInlineClight.unsignedToNatName =
      some certificate.literalIds.unsignedToNat := by
  exact certificate.inline.literalIdentifiers.unsignedToNatIdentifier_eq

end BoundaryCertificate

/-- Successful construction exposes the complete source-stage literal slice. -/
theorem certificate_of_build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (built :
      RuntimeHeader.build context importedInitializationFunctions =
        .ok header) :
    Nonempty (BoundaryCertificate context header) := by
  obtain ⟨witness⟩ :=
    RuntimeHeader.buildWitness_nonempty
      context importedInitializationFunctions header built
  let initializationIdentifiers :=
    RuntimeHeader.initializationIdentifierCertificate_of_identifiers
      context witness.initializationIds
      witness.initializationIdentifiers_eq
  let literalIdentifiers :=
    LiteralInlineClight.identifierCertificate_of_identifiers
      context witness.literalIds witness.literalIdentifiers_eq
  obtain ⟨cstrToNat⟩ :=
    RuntimeHeader.externalBoundaryCertificate_of_build
      context importedInitializationFunctions header
      (LiteralHeaderClight.cstrToNatSpec context)
      (LiteralHeaderClight.cstrToNatSpec_mem_externalSpecs context)
      built
  obtain ⟨mkStringUnchecked⟩ :=
    RuntimeHeader.externalBoundaryCertificate_of_build
      context importedInitializationFunctions header
      (LiteralHeaderClight.mkStringUncheckedSpec context)
      (LiteralHeaderClight.mkStringUncheckedSpec_mem_externalSpecs context)
      built
  obtain ⟨bigUSizeToNat⟩ :=
    RuntimeHeader.externalBoundaryCertificate_of_build
      context importedInitializationFunctions header
      (LiteralHeaderClight.bigUSizeToNatSpec context)
      (LiteralHeaderClight.bigUSizeToNatSpec_mem_externalSpecs context)
      built
  exact ⟨{
    inline := {
      initializationIds := witness.initializationIds
      literalIds := witness.literalIds
      initializationIdentifiers
      literalIdentifiers
      boxMember := witness.boxMember
      usizeToNatMember := witness.usizeToNatMember
      unsignedToNatMember := witness.unsignedToNatMember
    }
    external := {
      cstrToNat
      mkStringUnchecked
      bigUSizeToNat
    }
  }⟩

end LeanCodegen.EmitC.Clight1.LiteralRuntimeHeader

/-!
## Source-stage scalar-boxing runtime boundaries

Explicit scalar boxing selects one helper from a finite table. At Clight1,
`UInt8` and `UInt16` resolve to the memory-bound source-stage `lean_box`
function. The remaining five rows resolve to external declarations retained
unchanged from the reconstructed runtime header.
-/

namespace LeanCodegen.EmitC.Clight1.ScalarBoxingHeader

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

export LeanCodegen.EmitC.ScalarBoxingHeaderClight (ScalarBoxingType)

abbrev boxSpec :=
  ScalarBoxingHeaderClight.boxSpec

theorem boxSpec_mem_externalSpecs
    (context : ToClight.Context)
    (type : ScalarBoxingType)
    (notUInt8 : type ≠ .uint8)
    (notUInt16 : type ≠ .uint16) :
    boxSpec context type ∈
      RuntimeHeaderClight.externalSpecs context :=
  ScalarBoxingHeaderClight.boxSpec_mem_externalSpecs
    context type notUInt8 notUInt16

/-- Source-stage header certificate selected by one boxing row. -/
def BoxHeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary) :
    ScalarBoxingType → Type
  | .uint8 =>
      BoxHeader.HeaderBoundaryCertificate context header
  | .uint16 =>
      BoxHeader.HeaderBoundaryCertificate context header
  | .uint32 =>
      ScalarBoxingHeaderClight.BoxHeaderBoundaryCertificate
        context header .uint32
  | .uint64 =>
      ScalarBoxingHeaderClight.BoxHeaderBoundaryCertificate
        context header .uint64
  | .usize =>
      ScalarBoxingHeaderClight.BoxHeaderBoundaryCertificate
        context header .usize
  | .float =>
      ScalarBoxingHeaderClight.BoxHeaderBoundaryCertificate
        context header .float
  | .float32 =>
      ScalarBoxingHeaderClight.BoxHeaderBoundaryCertificate
        context header .float32

/--
A successful source-stage runtime-header build supplies the exact helper
boundary selected by every explicit scalar-boxing row.
-/
theorem boxCertificate_of_build
    (context : ToClight.Context)
    (importedInitializationFunctions : List String)
    (header : Program.HeaderBoundary)
    (type : ScalarBoxingType)
    (built :
      RuntimeHeader.build context importedInitializationFunctions =
        .ok header) :
    Nonempty (BoxHeaderBoundaryCertificate context header type) := by
  cases type with
  | uint8 | uint16 =>
      simpa [BoxHeaderBoundaryCertificate] using
        BoxHeader.certificate_of_build
          context importedInitializationFunctions header built
  | uint32 =>
      exact RuntimeHeader.externalBoundaryCertificate_of_build
        context importedInitializationFunctions header
          (boxSpec context .uint32)
          (boxSpec_mem_externalSpecs context .uint32
            (by decide) (by decide))
          built
  | uint64 =>
      exact RuntimeHeader.externalBoundaryCertificate_of_build
        context importedInitializationFunctions header
          (boxSpec context .uint64)
          (boxSpec_mem_externalSpecs context .uint64
            (by decide) (by decide))
          built
  | usize =>
      exact RuntimeHeader.externalBoundaryCertificate_of_build
        context importedInitializationFunctions header
          (boxSpec context .usize)
          (boxSpec_mem_externalSpecs context .usize
            (by decide) (by decide))
          built
  | float =>
      exact RuntimeHeader.externalBoundaryCertificate_of_build
        context importedInitializationFunctions header
          (boxSpec context .float)
          (boxSpec_mem_externalSpecs context .float
            (by decide) (by decide))
          built
  | float32 =>
      exact RuntimeHeader.externalBoundaryCertificate_of_build
        context importedInitializationFunctions header
          (boxSpec context .float32)
          (boxSpec_mem_externalSpecs context .float32
            (by decide) (by decide))
          built

end LeanCodegen.EmitC.Clight1.ScalarBoxingHeader
