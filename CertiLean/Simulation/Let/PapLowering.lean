/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Call.Closure
public import CertiLean.Simulation.Locals.Declared

/-!
# Lowering of partial-application lets

The source function of a partial-application let and the final-program resolution
of its code pointer. A successful `emitLet` run fixes the source function stored in
the closure (`PartialApplicationSourceFunction`) with its checked
identifier and function type. The code pointer is resolved in the final assembled
program through an internal function or an external declaration
(`PartialApplicationFunctionResolution.Occurrence`). The emitted statements of the let and the
checked lowering of its allocation statement are `PapLetLowering`.
-/

@[expose] public section

/-!
## Source function of a partial application

A successful `emitLet` run for a partial-application let determines
the exact resolved source function and its generated C function type.
-/

namespace CertiLean.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement

/--
The exact source function selected by a partial application,
together with the checked identifier and function type used by Clight.
-/
structure PartialApplicationSourceFunction
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (functionName : Name)
    (info : Direct.FunctionInfo) : Type where
  requireFunctionEmission :
    Direct.requireFunction directContext functionName = .ok info
  surfaceResultType : Surface.CType
  surfaceArgumentTypes : List Surface.CType
  resultTypeEmission :
    info.resultType = .ok surfaceResultType
  argumentTypesEmission :
    info.argumentTypes = .ok surfaceArgumentTypes
  identifier : Clight.Ident
  clightFunctionType : Clight.CType
  identifierResolution :
    clightContext.identifier info.cName = some identifier
  functionTypeTranslation :
    ToClight.ofType clightContext
        (.function surfaceResultType surfaceArgumentTypes) =
      .ok clightFunctionType

namespace PartialApplicationSourceFunction

/--
The checked function type stored in the generated closure decomposes into
the exact translated argument and result types.
-/
theorem callShape
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {functionName : Name}
    {info : Direct.FunctionInfo}
    (source :
      PartialApplicationSourceFunction directContext
        clightContext functionName info) :
    ∃ clightArguments clightResult,
      source.surfaceArgumentTypes.mapM
          (ToClight.ofType clightContext) =
        .ok clightArguments ∧
      ToClight.ofType clightContext source.surfaceResultType =
        .ok clightResult ∧
      source.clightFunctionType =
        .function clightArguments clightResult
          Clight.defaultCallingConvention := by
  have translation := source.functionTypeTranslation
  simp only [ToClight.ofType] at translation
  cases argumentsTranslation :
      ToClight.ofTypes clightContext source.surfaceArgumentTypes with
  | error error =>
      simp only [argumentsTranslation, Bind.bind, Except.bind]
        at translation
      cases translation
  | ok clightArguments =>
      simp only [argumentsTranslation, Bind.bind, Except.bind]
        at translation
      cases resultTranslation :
          ToClight.ofType clightContext source.surfaceResultType with
      | error error =>
          simp only [resultTranslation] at translation
          cases translation
      | ok clightResult =>
          simp only [resultTranslation, Pure.pure, Except.pure]
            at translation
          refine ⟨clightArguments, clightResult, ?_,
            rfl, ?_⟩
          · simpa [ToClight.ofTypes_eq_mapM] using
              argumentsTranslation
          · exact (Except.ok.inj translation).symm

end PartialApplicationSourceFunction

end CertiLean.EmitC.Simulation

/-!
## Final-program resolution of partial-application code pointers

A generated partial application stores a global function expression in the
new closure. This module packages the two concrete ways that expression can
be supplied by the final assembled program:

* an internal Clight function lowered from an emitted definition;
* an external Clight function lowered from an emitted declaration.

Both constructors retain the exact global-environment resolution and prove
that the selected final-program function has the precise checked Clight type
carried by the generated closure allocation.
-/

namespace CertiLean.EmitC.PartialApplicationFunctionResolution

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

private theorem parameterTypeMapM
    (context : ToClight.Context)
    (parameters : List Surface.Parameter) :
    parameters.mapM (fun parameter =>
        ToClight.ofType context parameter.type) =
      (parameters.map (fun parameter => parameter.type)).mapM
        (ToClight.ofType context) :=
  (List.mapM_map (f := fun parameter : Surface.Parameter => parameter.type) (g := ToClight.ofType context)).symm

/--
One exact final-program function occurrence selected for the code pointer
stored by a partial application.
-/
structure Occurrence
    (model : ClightSemantics.Model)
    (memory : model.Memory)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (functionName : Name)
    (info : Direct.FunctionInfo)
    (source :
      PartialApplicationSourceFunction directContext
        clightContext functionName info) : Type where
  function : Clight.Fundef
  resolution :
    LeanObjectTagClight.ProgramFundefResolution model memory
      source.identifier function
  functionType :
    ClightSemantics.fundefType function =
      source.clightFunctionType

/--
Build the exact partial-application occurrence from an emitted internal
function whose Surface-C name and parameter/result types match the generated
closure expression.
-/
@[no_expose] noncomputable def Occurrence.ofInternal
    {model : ClightSemantics.Model}
    {program : Clight.ProgramInput}
    {memory : model.Memory}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {functionName : Name}
    {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext
        clightContext functionName info}
    {definition : Surface.FunctionDefinition}
    (laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model program memory)
    (definitionNamesNodup :
      (program.definitions.map Prod.fst).Nodup)
    (assembled :
      LeanObjectTagClight.AssembledFunctionResolution model
        clightContext definition program.definitions)
    (name_eq :
      definition.name = info.cName)
    (parameterTypes_eq :
      definition.parameters.map (fun parameter => parameter.type) =
        source.surfaceArgumentTypes)
    (resultType_eq :
      definition.result = source.surfaceResultType) :
    Occurrence model memory directContext clightContext functionName
      info source := by
  let clightArguments := Classical.choose source.callShape
  have remainingShape :=
    Classical.choose_spec source.callShape
  let clightResult := Classical.choose remainingShape
  have sourceShape :=
    Classical.choose_spec remainingShape
  have argumentsTranslation := sourceShape.1
  have resultTranslation := sourceShape.2.1
  have sourceType_eq := sourceShape.2.2
  have definitionIdentifier :
      clightContext.identifier definition.name =
        some source.identifier := by
    simpa [name_eq] using source.identifierResolution
  have definitionArguments :
      definition.parameters.mapM (fun parameter =>
          ToClight.ofType clightContext parameter.type) =
        .ok clightArguments := by
    rw [parameterTypeMapM, parameterTypes_eq]
    exact argumentsTranslation
  have definitionResult :
      ToClight.ofType clightContext definition.result =
        .ok clightResult := by
    simpa [clightResult, resultType_eq] using resultTranslation
  obtain ⟨identifier_eq, functionType⟩ :=
    Program.LeanObjectTagClight.AssembledFunctionResolution.callShape
      assembled definitionIdentifier definitionArguments definitionResult
  have globalResolution :
      LeanObjectTagClight.ProgramFundefResolution model memory
        source.identifier
        (.internal assembled.loweredFunction.function) := by
    rw [← identifier_eq]
    exact
      laws.resolveFunctionMemberWithoutLocals definitionNamesNodup
        assembled.definitionMember
  exact {
    function := .internal assembled.loweredFunction.function
    resolution := globalResolution
    functionType := functionType.trans sourceType_eq.symm
  }

/--
Build the exact partial-application occurrence from an emitted external
function declaration, a prototype, whose Surface-C name and parameter/result
types match the generated closure expression. The program may define the function
in another file: it has at the lowered name a function of the declared type (`typed`).
-/
@[no_expose] noncomputable def Occurrence.ofDeclaration
    {model : ClightSemantics.Model}
    {memory : model.Memory}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {functionName : Name}
    {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext
        clightContext functionName info}
    {program : Clight.ProgramInput}
    (laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws model program memory)
    (definitionNamesNodup : (program.definitions.map Prod.fst).Nodup)
    {declaration : Surface.FunctionDeclaration}
    {identifier : Clight.Ident} {declared function : Clight.Fundef}
    (lowering :
      ToClight.lowerFunctionDeclaration clightContext declaration =
        .ok (identifier, .function declared))
    (member : (identifier, .function function) ∈ program.definitions)
    (typed : ClightSemantics.fundefType function = ClightSemantics.fundefType declared)
    (name_eq :
      declaration.name = info.cName)
    (parameterTypes_eq :
      declaration.parameters.map (fun parameter => parameter.type) =
        source.surfaceArgumentTypes)
    (resultType_eq :
      declaration.result = source.surfaceResultType)
    (prototyped : declaration.prototyped = true) :
    Occurrence model memory directContext clightContext functionName
      info source := by
  let clightArguments := Classical.choose source.callShape
  have remainingShape :=
    Classical.choose_spec source.callShape
  let clightResult := Classical.choose remainingShape
  have sourceShape :=
    Classical.choose_spec remainingShape
  have argumentsTranslation := sourceShape.1
  have resultTranslation := sourceShape.2.1
  have sourceType_eq := sourceShape.2.2
  have declarationIdentifier :
      clightContext.identifier declaration.name =
        some source.identifier := by
    simpa [name_eq] using source.identifierResolution
  have declarationArguments :
      declaration.parameters.mapM (fun parameter =>
          ToClight.ofType clightContext parameter.type) =
        .ok clightArguments := by
    rw [parameterTypeMapM, parameterTypes_eq]
    exact argumentsTranslation
  have declarationResult :
      ToClight.ofType clightContext declaration.result =
        .ok clightResult := by
    simpa [clightResult, resultType_eq] using resultTranslation
  obtain ⟨identifier_eq, functionType⟩ :=
    ToClight.lowerFunctionDeclaration_callShape lowering declarationIdentifier
      declarationArguments declarationResult
  have convention_eq :
      ToClight.declarationCallingConvention declaration =
        Clight.defaultCallingConvention := by
    simp [ToClight.declarationCallingConvention, prototyped]
  rw [convention_eq] at functionType
  have globalResolution :
      LeanObjectTagClight.ProgramFundefResolution model memory
        source.identifier function := by
    rw [← identifier_eq]
    exact laws.resolveFunctionMemberWithoutLocals definitionNamesNodup member
  exact {
    function := function
    resolution := globalResolution
    functionType := (typed.trans functionType).trans sourceType_eq.symm
  }

end CertiLean.EmitC.PartialApplicationFunctionResolution

/-!
## Final-program resolution for a partial application

The complete generated-C certificate checks every partial-application site
against the exact combined translation unit. This module selects one leading
`.pap` site and turns its retained Surface-C definition or declaration into
the exact Clight global-function occurrence used by code-pointer execution.
-/

namespace CertiLean.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318

/--
Turn one callable entry retained by the exact Surface-C checker into the
matching final-program Clight occurrence.
-/
noncomputable def Program.Certificate.partialApplicationFunctionOccurrenceOfCallableEntry
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    {memory : model.Memory}
    (certificate :
      Program.Certificate moduleName declarationNames output
        resolved runtime context runtimeHeader main)
    (laws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLaws
        model certificate.program memory)
    {directContext : Direct.Context}
    {functionName : Name}
    (entry :
      PartialApplicationCallableReadiness.CallableEntry directContext
        certificate.surfaceUnit functionName)
    {info : Direct.FunctionInfo}
    (source :
      PartialApplicationSourceFunction
        directContext context functionName info)
    (info_eq : entry.info = info) :
    PartialApplicationFunctionResolution.Occurrence
      model memory directContext context functionName info source := by
  subst info
  cases entry.occurrence with
  | internal definition member name_eq resultEmission
      argumentEmission ordinary =>
      have parameterTypes_eq :
          definition.parameters.map
              (fun parameter => parameter.type) =
            source.surfaceArgumentTypes :=
        Except.ok.inj
          (argumentEmission.symm.trans
            source.argumentTypesEmission)
      have resultType_eq :
          definition.result = source.surfaceResultType :=
        Except.ok.inj
          (resultEmission.symm.trans source.resultTypeEmission)
      let assembled :=
        certificate.functionResolutionOfMember laws
          (certificate.surfaceAssembledFunction_mem member ordinary)
      exact
        PartialApplicationFunctionResolution.Occurrence.ofInternal
          laws certificate.definitionNamesNodup assembled name_eq
          parameterTypes_eq resultType_eq
  | external declaration member notDefined name_eq resultEmission
      argumentEmission prototyped =>
      have parameterTypes_eq :
          declaration.parameters.map
              (fun parameter => parameter.type) =
            source.surfaceArgumentTypes :=
        Except.ok.inj
          (argumentEmission.symm.trans
            source.argumentTypesEmission)
      have resultType_eq :
          declaration.result = source.surfaceResultType :=
        Except.ok.inj
          (resultEmission.symm.trans source.resultTypeEmission)
      refine Classical.choice ?_
      obtain ⟨_, _, _, lowering, defined, typed⟩ :=
        certificate.declaredFunction_mem member notDefined
      exact ⟨PartialApplicationFunctionResolution.Occurrence.ofDeclaration laws
        certificate.definitionNamesNodup lowering defined typed name_eq parameterTypes_eq
        resultType_eq prototyped⟩

end CertiLean.EmitC.Simulation

/-!
## Lowering of the allocation statement of a partial application

A successful `Direct.emitLet` run of `let x := pap f ys` (`Direct.emitPartialApplication`)
emits the assignment `x = lean_alloc_closure((void*)(f), n, k);`, where `n` is the arity of `f`
and `k` the number of fixed arguments, followed by one statement `lean_closure_set(x, i, y_i);`
per fixed argument. `PapLetLowering.ofEmission` recovers these statements and the checked
Clight lowering of the allocation: the call of the header's `lean_alloc_closure` on the code
pointer of `f` cast to `void*` and the two literals into a fresh temporary, then the store of
the temporary into `x`.
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement

/-- The function expression `f` that a partial application of `source` stores in its closure. -/
def PartialApplicationSourceFunction.surfaceFunction
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {functionName : Lean.Name}
    {info : Direct.FunctionInfo}
    (source :
      PartialApplicationSourceFunction directContext clightContext functionName info) :
    Surface.Expr :=
  .global info.cName (.function source.surfaceResultType source.surfaceArgumentTypes)

/-- The checked Clight function expression of `source`, the code pointer of its closures. -/
def PartialApplicationSourceFunction.clightFunction
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {functionName : Lean.Name}
    {info : Direct.FunctionInfo}
    (source :
      PartialApplicationSourceFunction directContext clightContext functionName info) :
    Clight.Expr :=
  ToClight.decayArray (.variable source.identifier source.clightFunctionType)

/-- `Direct.functionGlobal` of the function of `source` is `source.surfaceFunction`. -/
theorem PartialApplicationSourceFunction.functionGlobal
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {functionName : Lean.Name}
    {info : Direct.FunctionInfo}
    (source :
      PartialApplicationSourceFunction directContext clightContext functionName info) :
    Direct.functionGlobal info = .ok source.surfaceFunction := by
  simp [Direct.functionGlobal, source.resultTypeEmission, source.argumentTypesEmission,
    surfaceFunction, Bind.bind, Pure.pure, Except.bind, Except.pure]

/-- The code pointer `(void*)(f)` of `source` lowers without setup or state change to the cast of
`source.clightFunction` to `void*`. -/
theorem PartialApplicationSourceFunction.lowerPointer
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {functionName : Lean.Name}
    {info : Direct.FunctionInfo}
    (source :
      PartialApplicationSourceFunction directContext clightContext functionName info)
    (state : ToClight.State) :
    (ToClight.lowerExpr clightContext
      (.cast .voidPointer (.parenthesized source.surfaceFunction))).run state =
      .ok
        ({ setup := []
           value := .cast source.clightFunction RuntimeHeaderClight.voidPointerType },
          state) := by
  have global :=
    ToClight.lower_global_expression clightContext state info.cName
      (.function source.surfaceResultType source.surfaceArgumentTypes) source.identifier
      source.clightFunctionType source.identifierResolution source.functionTypeTranslation
  rw [ToClight.lowerExpr]
  simp only [StateT.run_bind]
  rw [ToClight.lowerExpr]
  rw [surfaceFunction, global]
  simp [ToClight.ofType, Surface.CType.voidPointer, RuntimeHeaderClight.voidPointerType,
    ToClight.pointerType, clightFunction, Bind.bind, Pure.pure, Except.bind, Except.pure,
    liftM, MonadLiftT.monadLift, MonadLift.monadLift]
  rfl

/-- The Surface-C prototype of `lean_alloc_closure` translates to the header's function type. -/
theorem _root_.CertiLean.EmitC.PartialApplicationHeaderClight.ofType_allocation
    (context : ToClight.Context) :
    ToClight.ofType context
        (.function .leanObjectPointer Direct.allocClosureParameterTypes) =
      .ok (EmitC.PartialApplicationHeaderClight.allocationFunctionType context) := by
  simp [Direct.allocClosureParameterTypes,
    EmitC.PartialApplicationHeaderClight.allocationFunctionType,
    EmitC.PartialApplicationHeaderClight.allocationParameters,
    ToClight.ofType, ToClight.ofTypes, Surface.CType.voidPointer,
    RuntimeHeaderClight.voidPointerType, ToClight.pointerType,
    RuntimeHeaderClight.ofType_leanObjectPointer,
    InitializationHeaderClight.uint32Type, RuntimeRefinement.leanObjTagResultType,
    ToClight.intType,
    Bind.bind, Pure.pure, Except.bind, Except.pure]

/-- The designator of `lean_alloc_closure` lowers without setup or state change to the
variable of the header's identifier. -/
theorem _root_.CertiLean.EmitC.PartialApplicationHeaderClight.lowerAllocationFunction
    {runtimeHeader : Program.HeaderBoundary}
    {context : ToClight.Context}
    (header :
      EmitC.PartialApplicationHeaderClight.HeaderBoundaryCertificate context runtimeHeader)
    (state : ToClight.State) :
    (ToClight.lowerExpr context
      (Direct.runtimeFunctionWithPrototype "lean_alloc_closure" .leanObjectPointer
        Direct.allocClosureParameterTypes)).run state =
      .ok
        ({ setup := []
           value :=
             .variable header.allocationIdentifier
               (EmitC.PartialApplicationHeaderClight.allocationFunctionType context) },
          state) := by
  simpa [Direct.runtimeFunctionWithPrototype, ToClight.decayArray, Clight.Expr.typeOf,
    EmitC.PartialApplicationHeaderClight.allocationFunctionType] using
    ToClight.lower_global_expression context state "lean_alloc_closure"
      (.function .leanObjectPointer Direct.allocClosureParameterTypes)
      header.allocationIdentifier
      (EmitC.PartialApplicationHeaderClight.allocationFunctionType context)
      (by simpa [EmitC.PartialApplicationHeaderClight.allocationName] using
        header.allocationIdentifier_eq)
      (EmitC.PartialApplicationHeaderClight.ofType_allocation context)

/-- The Surface-C allocation `x = lean_alloc_closure((void*)(f), arity, count);` that begins a
partial-application let, for the function expression `function` and the literals `arity` and
`count`. -/
def papAllocationSurfaceStatement
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState declaration)
    (function arity count : Surface.Expr) : Surface.Statement :=
  .assign
    (.local (Direct.binderName declaration.binderName) destination.destinationSurfaceType)
    (Direct.runtimeCallWithPrototype "lean_alloc_closure" .leanObjectPointer
      Direct.allocClosureParameterTypes
      [.cast .voidPointer (.parenthesized function), arity, count])

/-- The checked Clight lowering of `papAllocationSurfaceStatement`: the call of the header's
`lean_alloc_closure` on the code pointer of `source` and the literals `arity` and `count` into
the fresh temporary of `fresh`, then the store of that temporary into the destination. -/
def papAllocationClightStatement
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (header :
      EmitC.PartialApplicationHeaderClight.HeaderBoundaryCertificate clightContext
        runtimeHeader)
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState declaration)
    {functionName : Lean.Name}
    {info : Direct.FunctionInfo}
    (source :
      PartialApplicationSourceFunction directContext clightContext functionName info)
    (arity count : Nat)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)) :
    Clight.Statement :=
  .sequence
    (.sequence .skip
      (.call (some fresh.identifier)
        (.variable header.allocationIdentifier
          (EmitC.PartialApplicationHeaderClight.allocationFunctionType clightContext))
        [.cast source.clightFunction RuntimeHeaderClight.voidPointerType,
          emittedNatLiteralClightExpr clightContext arity,
          emittedNatLiteralClightExpr clightContext count]))
    (.assign
      (ToClight.localExpr destination.generatedLocal.binding)
      (.tempVariable fresh.identifier (RuntimeHeaderClight.objectPointerType clightContext)))

/--
The emission and checked lowering of a partial-application let `let x := pap f ys`: the emitted
arguments, the arity and count literals, the setter statements
`lean_closure_set(x, i, y_i);` (`ConstructorCorrespondence.emitClosureSetEntry`), the emitted
prefix `papAllocationSurfaceStatement … :: setterStatements`, and the lowering of the allocation
statement to `papAllocationClightStatement` from `loweringState` to `fresh.finalState`.
-/
structure PapLetLowering
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (header :
      EmitC.PartialApplicationHeaderClight.HeaderBoundaryCertificate clightContext
        runtimeHeader)
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState declaration)
    {functionName : Lean.Name}
    {info : Direct.FunctionInfo}
    (source :
      PartialApplicationSourceFunction directContext clightContext functionName info)
    (arguments : Array (Arg .impure))
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)) : Type where
  surfaceArguments : List Surface.Expr
  argumentsEmission : Direct.emitArgs directContext arguments = .ok surfaceArguments
  arityExpression : Surface.Expr
  countExpression : Surface.Expr
  arityEmission :
    Direct.natLiteral directContext info.signature.params.size = .ok arityExpression
  countEmission : Direct.natLiteral directContext arguments.size = .ok countExpression
  setterStatements : List Surface.Statement
  setterEmission :
    surfaceArguments.zipIdx.mapM
        (ConstructorCorrespondence.emitClosureSetEntry directContext
          (.local (Direct.binderName declaration.binderName)
            destination.destinationSurfaceType)) =
      .ok setterStatements
  prefixEmission :
    Direct.emitLet directContext declaration =
      .ok
        (papAllocationSurfaceStatement destination source.surfaceFunction arityExpression
            countExpression ::
          setterStatements)
  statementLowering :
    (ToClight.lowerStatement clightContext
      (papAllocationSurfaceStatement destination source.surfaceFunction arityExpression
        countExpression)).run loweringState =
      .ok
        (papAllocationClightStatement header destination source info.signature.params.size
            arguments.size fresh,
          fresh.finalState)

namespace PapLetLowering

/-- A successful emission of the partial-application let `declaration` of `pap functionName
arguments` has its `PapLetLowering`. -/
theorem ofEmission
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (compatibility : NatLiteralTargetCompatibility directContext clightContext)
    (header :
      EmitC.PartialApplicationHeaderClight.HeaderBoundaryCertificate clightContext
        runtimeHeader)
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState declaration)
    {functionName : Lean.Name}
    {info : Direct.FunctionInfo}
    (source :
      PartialApplicationSourceFunction directContext clightContext functionName info)
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .pap functionName arguments)
    {surfacePrefix : List Surface.Statement}
    (emission : Direct.emitLet directContext declaration = .ok surfacePrefix)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext)) :
    Nonempty (PapLetLowering header destination source arguments fresh) := by
  cases argumentsEmission : Direct.emitArgs directContext arguments with
  | error error =>
      simp only [Direct.emitLet, destination.typeEmission, valueShape,
        Direct.emitPartialApplication, source.requireFunctionEmission, argumentsEmission,
        Bind.bind, Except.bind] at emission
      cases emission
  | ok surfaceArguments =>
  cases arityEmission : Direct.natLiteral directContext info.signature.params.size with
  | error error =>
      simp only [Direct.emitLet, destination.typeEmission, valueShape,
        Direct.emitPartialApplication, source.requireFunctionEmission, argumentsEmission,
        source.functionGlobal, arityEmission, Bind.bind, Except.bind] at emission
      cases emission
  | ok arityExpression =>
  cases countEmission : Direct.natLiteral directContext arguments.size with
  | error error =>
      simp only [Direct.emitLet, destination.typeEmission, valueShape,
        Direct.emitPartialApplication, source.requireFunctionEmission, argumentsEmission,
        source.functionGlobal, arityEmission, countEmission, Bind.bind, Except.bind]
        at emission
      cases emission
  | ok countExpression =>
  cases setterEmission :
      surfaceArguments.zipIdx.mapM
        (ConstructorCorrespondence.emitClosureSetEntry directContext
          (.local (Direct.binderName declaration.binderName)
            destination.destinationSurfaceType)) with
  | error error =>
      have setters :
          surfaceArguments.zipIdx.mapM (fun entry => do
              return Surface.Statement.expression
                (Direct.runtimeCallWithPrototype "lean_closure_set" .void
                  Direct.objectSetParameterTypes
                  [.local (Direct.binderName declaration.binderName)
                      destination.destinationSurfaceType,
                    ← Direct.natLiteral directContext entry.2, entry.1])) =
            .error error :=
        setterEmission
      simp only [Bind.bind, Pure.pure, Except.bind, Except.pure] at setters
      simp only [Direct.emitLet, destination.typeEmission, valueShape,
        Direct.emitPartialApplication, source.requireFunctionEmission, argumentsEmission,
        source.functionGlobal, arityEmission, countEmission, Bind.bind, Pure.pure,
        Except.bind, Except.pure] at emission
      rw [setters] at emission
      cases emission
  | ok setterStatements =>
  have setters :
      surfaceArguments.zipIdx.mapM (fun entry => do
          return Surface.Statement.expression
            (Direct.runtimeCallWithPrototype "lean_closure_set" .void
              Direct.objectSetParameterTypes
              [.local (Direct.binderName declaration.binderName)
                  destination.destinationSurfaceType,
                ← Direct.natLiteral directContext entry.2, entry.1])) =
        .ok setterStatements :=
    setterEmission
  simp only [Bind.bind, Pure.pure, Except.bind, Except.pure] at setters
  have leftLowering :=
    SemanticBridge.lower_local_lvalue clightContext loweringState
      destination.generatedLocal.binding (Direct.binderName declaration.binderName)
      destination.destinationSurfaceType destination.generatedLocal.resolves
      destination.generatedLocal.kind
  have argumentLowering :=
    USizeSet.lower_three_expression_list clightContext loweringState
      (.cast .voidPointer (.parenthesized source.surfaceFunction)) arityExpression
      countExpression
      (.cast source.clightFunction RuntimeHeaderClight.voidPointerType)
      (emittedNatLiteralClightExpr clightContext info.signature.params.size)
      (emittedNatLiteralClightExpr clightContext arguments.size)
      (source.lowerPointer loweringState)
      (lowerEmittedNatLiteral directContext clightContext compatibility _ _ loweringState
        arityEmission)
      (lowerEmittedNatLiteral directContext clightContext compatibility _ _ loweringState
        countEmission)
  have assignmentLowering :=
    ToClight.lower_assignment_call_no_setup
      (context := clightContext)
      (initialState := loweringState)
      (leftState := loweringState)
      (functionState := loweringState)
      (argumentState := loweringState)
      (finalState := fresh.finalState)
      (surfaceLeft :=
        .local (Direct.binderName declaration.binderName) destination.destinationSurfaceType)
      (surfaceFunction :=
        Direct.runtimeFunctionWithPrototype "lean_alloc_closure" .leanObjectPointer
          Direct.allocClosureParameterTypes)
      (surfaceArguments :=
        [.cast .voidPointer (.parenthesized source.surfaceFunction), arityExpression,
          countExpression])
      (surfaceResult := .leanObjectPointer)
      (clightLeft := .variable (ToClight.localExpr destination.generatedLocal.binding))
      (clightFunction :=
        .variable header.allocationIdentifier
          (EmitC.PartialApplicationHeaderClight.allocationFunctionType clightContext))
      (clightArguments :=
        [.cast source.clightFunction RuntimeHeaderClight.voidPointerType,
          emittedNatLiteralClightExpr clightContext info.signature.params.size,
          emittedNatLiteralClightExpr clightContext arguments.size])
      (clightResult := RuntimeHeaderClight.objectPointerType clightContext)
      (result := fresh.identifier)
      (by simp [Surface.CType.leanObjectPointer])
      leftLowering
      (PartialApplicationHeaderClight.lowerAllocationFunction header loweringState)
      argumentLowering
      (RuntimeHeaderClight.ofType_leanObjectPointer clightContext)
      fresh.lower
  exact ⟨{
    surfaceArguments
    argumentsEmission
    arityExpression
    countExpression
    arityEmission
    countEmission
    setterStatements
    setterEmission
    prefixEmission := by
      simp only [Direct.emitLet, destination.typeEmission, valueShape,
        Direct.emitPartialApplication, source.requireFunctionEmission, argumentsEmission,
        source.functionGlobal, arityEmission, countEmission, Direct.assignment, Bind.bind,
        Pure.pure, Except.bind, Except.pure]
      rw [setters]
      rfl
    statementLowering := by
      simpa [papAllocationSurfaceStatement, papAllocationClightStatement,
        Direct.runtimeCallWithPrototype, ToClight.assignLValue] using assignmentLowering
  }⟩

end PapLetLowering

/-!
## Execution of the allocation statement of a partial application

The Clight run of `papAllocationClightStatement`: the call of the resolved `lean_alloc_closure`
on the converted code pointer, arity and count, then the store of its result into the
destination local.
-/

/--
One run of `papAllocationClightStatement` from `initialMemory` to `finalMemory`: the resolved
`lean_alloc_closure`, the code pointer and the literals `arity` and `count` evaluated and converted
to its parameter types, its external call returning `resultValue` in `callMemory`, and the store
of the converted result into the block of the destination local.
-/
structure PapAllocationExecution
    {model : ClightSemantics.Model}
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (header :
      EmitC.PartialApplicationHeaderClight.HeaderBoundaryCertificate clightContext
        runtimeHeader)
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState declaration)
    {functionName : Lean.Name}
    {info : Direct.FunctionInfo}
    (source :
      PartialApplicationSourceFunction directContext clightContext functionName info)
    (arity count : Nat)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory) : Type where
  target :
    PartialApplicationAllocationExecution.ResolvedTarget model targetLocals targetTemps
      initialMemory clightContext header
  argumentValues : List model.Value
  arguments :
    ClightSemantics.EvalExprList model targetLocals targetTemps initialMemory
      [.cast source.clightFunction RuntimeHeaderClight.voidPointerType,
        emittedNatLiteralClightExpr clightContext arity,
        emittedNatLiteralClightExpr clightContext count]
      EmitC.PartialApplication.allocationClightParameters argumentValues
  trace : model.Trace
  resultValue : model.Value
  callMemory : model.Memory
  externalCall :
    model.externalCall
      (ToClight.externalFunction clightContext
        EmitC.PartialApplicationHeaderClight.allocationName
        (ToClight.externalSignature EmitC.PartialApplicationHeaderClight.allocationParameters
          (RuntimeHeaderClight.objectPointerType clightContext)
          Clight.defaultCallingConvention))
      argumentValues initialMemory trace resultValue callMemory
  block : model.Block
  convertedValue : model.Value
  localLookup :
    targetLocals destination.generatedLocal.binding.identifier =
      some (block, destination.generatedLocal.binding.type)
  castResult :
    model.cast resultValue (RuntimeHeaderClight.objectPointerType clightContext)
        destination.generatedLocal.binding.type callMemory =
      some convertedValue
  assignResult :
    model.assign destination.generatedLocal.binding.type callMemory block model.zeroOffset
      model.fullBitfield convertedValue finalMemory

/--
The run of `execution` takes `papAllocationClightStatement` to `skip` in eight steps whose only
non-empty trace is the trace of the allocator call. The final temporaries bind the fresh
temporary of `fresh` to the allocator result, and the final memory is `finalMemory`.
-/
theorem PapAllocationExecution.steps
    {model : ClightSemantics.Model}
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {header :
      EmitC.PartialApplicationHeaderClight.HeaderBoundaryCertificate clightContext
        runtimeHeader}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext clightContext loweringState declaration}
    {functionName : Lean.Name}
    {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext clightContext functionName info}
    {arity count : Nat}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    (execution :
      PapAllocationExecution header destination source arity count targetLocals targetTemps
        initialMemory finalMemory)
    (fresh :
      ToClight.FreshTemporaryCertificate clightContext loweringState
        (RuntimeHeaderClight.objectPointerType clightContext))
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.executing caller
        (papAllocationClightStatement header destination source arity count fresh)
        continuation targetLocals targetTemps initialMemory)
      [model.emptyTrace, model.emptyTrace, model.emptyTrace,
        model.emptyTrace, execution.trace, model.emptyTrace,
        model.emptyTrace, model.emptyTrace]
      (.executing caller .skip continuation targetLocals
        (targetTemps.set fresh.identifier execution.resultValue)
        finalMemory) := by
  have findFunction :
      model.findFunction execution.target.target.functionValue =
        some
          (.external
            (ToClight.externalFunction clightContext
              EmitC.PartialApplicationHeaderClight.allocationName
              (ToClight.externalSignature
                EmitC.PartialApplicationHeaderClight.allocationParameters
                (RuntimeHeaderClight.objectPointerType clightContext)
                Clight.defaultCallingConvention))
            EmitC.PartialApplication.allocationClightParameters
            (RuntimeHeaderClight.objectPointerType clightContext)
            Clight.defaultCallingConvention) := by
    rw [execution.target.target.findFunction, execution.target.calledFunction_eq]
    rfl
  have evaluateFunction :
      ClightSemantics.EvalExpr model targetLocals targetTemps initialMemory
        (.variable header.allocationIdentifier
          (EmitC.PartialApplicationHeaderClight.allocationFunctionType clightContext))
        execution.target.target.functionValue :=
    execution.target.target.evaluateFunction
  have evaluateLeft :
      ClightSemantics.EvalLValue model targetLocals
        (targetTemps.set fresh.identifier execution.resultValue)
        execution.callMemory
        (ToClight.localExpr destination.generatedLocal.binding)
        execution.block model.zeroOffset model.fullBitfield := by
    simpa [ToClight.localExpr, destination.generatedLocal.kind] using
      ClightSemantics.EvalLValue.local execution.localLookup
  have assign :
      model.assign
        (ToClight.localExpr destination.generatedLocal.binding).typeOf
        execution.callMemory execution.block model.zeroOffset
        model.fullBitfield execution.convertedValue finalMemory := by
    simpa [ToClight.localExpr, destination.generatedLocal.kind,
      Clight.Expr.typeOf] using execution.assignResult
  have castResult :
      model.cast execution.resultValue
        (RuntimeHeaderClight.objectPointerType clightContext)
        (ToClight.localExpr destination.generatedLocal.binding).typeOf
        execution.callMemory =
          some execution.convertedValue := by
    simpa [ToClight.localExpr, destination.generatedLocal.kind,
      Clight.Expr.typeOf] using execution.castResult
  unfold papAllocationClightStatement
  clight_steps [execution.target.target.classify, evaluateFunction,
    execution.arguments, findFunction, execution.externalCall,
    evaluateLeft, castResult, assign]

end CertiLean.EmitC.Simulation
