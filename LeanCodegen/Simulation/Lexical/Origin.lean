/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Lexical.History

/-!
# Origins of locals

Every variable visible at a recursive execution entry denotes one exact
generated Clight local. `LocalBindingOrigin` records the emitted name, type
and checked Clight binding of a local at one lowering state, independently of runtime
values and label placement. Origins are relocated and rebased through lowering that
preserves local lookups, and two origins of the same local agree whenever their states
share the source-identifier map. `LocalBindingHistory` and
`LocalBindingRelocationHistory` extend this to every variable of a lexical
history.

`EmittedFunctionLocalOrigin` and `EmittedFunctionCapturedLocalOrigin` list the three
ways a source local enters the generated local environment: as a function parameter, as
an automatic declaration in the emitted outer prefix (including boxed-argument
unpacking), or as a declaration produced by `Direct.declareVariables`. Each origin
resolves to the captured read's exact binding at a selected join body.
`LocalOriginHistoryBoundary` and `CapturedLocalOriginBoundary`
package these origins for a whole lexical history and for the captured reads at one
entry.
-/

/-!
## Lowering-state origins of locals

Every variable visible at a recursive execution entry must denote
one exact generated Clight local. This module records that fact independently
of runtime values and of whole-function label placement.

The certificate is indexed by the exact lowering state. It can therefore be
transported through any checked lowering prefix that preserves existing local
lookups. A later control-flow module can separately prove that the selected
generated label retains the captured binding.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.RuntimeRefinement

/--
The exact emitted name, type, and checked Clight binding of one
local at one lowering state.
-/
structure LocalBindingOrigin
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (loweringState : ToClight.State)
    (fvarId : FVarId) : Type where
  sourceName : String
  sourceSurfaceType : Surface.CType
  binding : ToClight.LocalBinding
  localEmission :
    directContext.local fvarId =
      .ok (.local sourceName sourceSurfaceType)
  bindingLookup :
    ToClight.findLocal? sourceName loweringState.locals =
      some binding
  typeTranslation :
    ToClight.ofType clightContext sourceSurfaceType =
      .ok binding.type
  variableKind :
    binding.kind = .variable

namespace LocalBindingOrigin

/--
Relocate one local origin to a state where its exact checked binding has
already been resolved.
-/
def relocate
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState finalState : ToClight.State}
    {fvarId : FVarId}
    (origin :
      LocalBindingOrigin directContext clightContext
        initialState fvarId)
    (bindingLookup :
      ToClight.findLocal? origin.sourceName finalState.locals =
        some origin.binding) :
    LocalBindingOrigin directContext clightContext
      finalState fvarId where
  sourceName := origin.sourceName
  sourceSurfaceType := origin.sourceSurfaceType
  binding := origin.binding
  localEmission := origin.localEmission
  bindingLookup := bindingLookup
  typeTranslation := origin.typeTranslation
  variableKind := origin.variableKind

/--
Transport one local origin through lowering that preserves its exact checked
binding.
-/
def rebase
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState finalState : ToClight.State}
    {fvarId : FVarId}
    (preserves :
      ∀ {name binding},
        ToClight.findLocal? name initialState.locals = some binding →
          ToClight.findLocal? name finalState.locals = some binding)
    (origin :
      LocalBindingOrigin directContext clightContext
        initialState fvarId) :
    LocalBindingOrigin directContext clightContext
      finalState fvarId where
  sourceName := origin.sourceName
  sourceSurfaceType := origin.sourceSurfaceType
  binding := origin.binding
  localEmission := origin.localEmission
  bindingLookup := preserves origin.bindingLookup
  typeTranslation := origin.typeTranslation
  variableKind := origin.variableKind

/--
A runtime captured read of the same variable uses the exact binding
recorded by its lowering-state origin.
-/
theorem capturedBinding_eq
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement rt model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {fvarId : FVarId}
    {sourceValue : rt.Value}
    (origin :
      LocalBindingOrigin directContext clightContext
        loweringState fvarId)
    (read :
      CapturedLocalRead refinement directContext loweringState
        targetLocals targetTemps targetMemory fvarId sourceValue) :
    origin.binding = read.sourceBinding := by
  have expression_eq :
      (.local origin.sourceName origin.sourceSurfaceType : Surface.Expr) =
        .local read.sourceName read.sourceSurfaceType :=
    Except.ok.inj
      (origin.localEmission.symm.trans read.argumentEmission)
  injection expression_eq with sourceName_eq sourceSurfaceType_eq
  have originLookup :
      ToClight.findLocal? read.sourceName loweringState.locals =
        some origin.binding := by
    simpa only [sourceName_eq] using origin.bindingLookup
  exact Option.some.inj (originLookup.symm.trans read.sourceBindingLookup)

end LocalBindingOrigin

/--
Checked bindings for every variable in one lexical history.
-/
abbrev LocalBindingHistory
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (loweringState : ToClight.State)
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {joins : JoinEnv}
    (history :
      JoinHistory globals limits scope joins) :=
  VariableHistory
    (LocalBindingOrigin directContext clightContext loweringState)
    history

/--
One lexical local before and after a generated control-flow relocation,
together with the fact that both origins name the same checked C binding.
-/
structure LocalBindingRelocation
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (initialState finalState : ToClight.State)
    (fvarId : FVarId) : Type where
  initialOrigin :
    LocalBindingOrigin directContext clightContext
      initialState fvarId
  finalOrigin :
    LocalBindingOrigin directContext clightContext
      finalState fvarId
  binding_eq :
    initialOrigin.binding = finalOrigin.binding

/--
Binding-preserving relocations for every variable in one lexical
history.
-/
abbrev LocalBindingRelocationHistory
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (initialState finalState : ToClight.State)
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {joins : JoinEnv}
    (history :
      JoinHistory globals limits scope joins) :=
  VariableHistory
    (LocalBindingRelocation directContext clightContext
      initialState finalState)
    history

namespace LocalBindingHistory

/-- Transport every lexical local through one local-preserving state change. -/
noncomputable def rebase
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState finalState : ToClight.State}
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {joins : JoinEnv}
    {history :
      JoinHistory globals limits scope joins}
    (preserves :
      ∀ {name binding},
        ToClight.findLocal? name initialState.locals = some binding →
          ToClight.findLocal? name finalState.locals = some binding)
    (origins :
      LocalBindingHistory directContext clightContext
        initialState history) :
    LocalBindingHistory directContext clightContext
      finalState history :=
  origins.map fun _ origin => origin.rebase preserves

end LocalBindingHistory

namespace LocalBindingRelocationHistory

/-- Forget the source side of each relocation and retain the final origins. -/
noncomputable def finalOrigins
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState finalState : ToClight.State}
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {joins : JoinEnv}
    {history :
      JoinHistory globals limits scope joins}
    (relocations :
      LocalBindingRelocationHistory directContext clightContext
        initialState finalState history) :
    LocalBindingHistory directContext clightContext
      finalState history :=
  relocations.map fun _ relocation => relocation.finalOrigin

end LocalBindingRelocationHistory

end LeanCodegen.EmitC.Simulation

/-!
## Generated origins of locals

A source local visible in an emitted function can enter the
generated Clight local environment in exactly three ways:

* as a generated function parameter;
* as an automatic declaration in the emitted outer prefix, including boxed
  argument unpack declarations;
* as an automatic declaration produced by `Direct.declareVariables` for the
  enclosing code.

This module records those origins independently of jump execution and proves
that each origin resolves to the captured read's exact checked binding at a
selected generated join body.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge

/--
Concrete generated-C origin of one local, recorded before any
runtime read of that local.

The successful `Context.local` result ties the source `FVarId` to the exact
generated name and Surface-C type retained by the declaration evidence.
-/
inductive EmittedFunctionLocalOrigin
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (directContext : Direct.Context)
    {code : Code .impure}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation)
    (fvarId : FVarId) : Type
  | parameter
      (sourceName : String)
      (sourceSurfaceType : Surface.CType)
      (localEmission :
        directContext.local fvarId =
          .ok (.local sourceName sourceSurfaceType))
      (parameter : Surface.Parameter)
      (member : parameter ∈ emitted.definition.parameters)
      (name_eq : parameter.name = some sourceName)
      (type_eq : parameter.type = sourceSurfaceType)
  | outerDeclaration
      (sourceName : String)
      (sourceSurfaceType : Surface.CType)
      (localEmission :
        directContext.local fvarId =
          .ok (.local sourceName sourceSurfaceType))
      (initializer : Option Surface.Initializer)
      (completeType : Surface.CType)
      (bindingType : Clight.CType)
      (member :
        .declare .automatic sourceSurfaceType sourceName initializer ∈
          emitted.surfaceOuterBefore)
      (typeTranslation :
        ToClight.ofType clightContext sourceSurfaceType =
          .ok bindingType)
      (declarationType :
        ToClight.declarationType clightContext sourceSurfaceType initializer =
          .ok
            (completeType, bindingType,
              ToClight.LocalKind.variable))
  | codeDeclaration
      (sourceName : String)
      (sourceSurfaceType : Surface.CType)
      (localEmission :
        directContext.local fvarId =
          .ok (.local sourceName sourceSurfaceType))
      (declarations : List Surface.Statement)
      (declarationsEmission :
        Direct.declareVariables directContext code = .ok declarations)
      (member :
        .declare .automatic sourceSurfaceType sourceName none ∈ declarations)

/--
Concrete generated-C origin of one captured local.

The constructors retain membership in the actual emitted parameter or
declaration lists. They do not assume the desired binding at the selected join
body.
-/
inductive EmittedFunctionCapturedLocalOrigin
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement rt model clightContext)
    (directContext : Direct.Context)
    {code : Code .impure}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation)
    {readLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {argumentId : FVarId}
    {sourceValue : rt.Value}
    (read :
      CapturedLocalRead refinement directContext readLoweringState
        targetLocals targetTemps targetMemory argumentId sourceValue) : Type
  | parameter
      (parameter : Surface.Parameter)
      (member : parameter ∈ emitted.definition.parameters)
      (name_eq : parameter.name = some read.sourceName)
      (type_eq : parameter.type = read.sourceSurfaceType)
  | outerDeclaration
      (initializer : Option Surface.Initializer)
      (completeType : Surface.CType)
      (member :
        .declare .automatic read.sourceSurfaceType read.sourceName
            initializer ∈
          emitted.surfaceOuterBefore)
      (declarationType :
        ToClight.declarationType clightContext read.sourceSurfaceType
            initializer =
          .ok
            (completeType, read.sourceBinding.type,
              ToClight.LocalKind.variable))
  | codeDeclaration
      (declarations : List Surface.Statement)
      (declarationsEmission :
        Direct.declareVariables directContext code = .ok declarations)
      (member :
        .declare .automatic read.sourceSurfaceType read.sourceName none ∈
          declarations)

namespace EmittedFunctionLocalOrigin

/--
Resolve one stable emitted-local origin at a declared join body, using the
exact checked binding already carried by the current lexical entry.
-/
def toBindingOriginAtDeclaredJoin
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {code : Code .impure}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation}
    {target : FunDecl .impure}
    (core :
      EmittedFunctionDeclaredJoinCorePlacement emitted target)
    {initialState : ToClight.State}
    {fvarId : FVarId}
    (origin :
      EmittedFunctionLocalOrigin directContext emitted fvarId)
    (current :
      LocalBindingOrigin directContext clightContext
        initialState fvarId)
    (identifiersAgree :
      initialState.SourceIdentifiersAgree clightContext) :
    LocalBindingOrigin directContext clightContext
      core.bodyInitialLoweringState fvarId := by
  have identifierEmission :
      clightContext.identifier current.sourceName =
        some current.binding.identifier :=
    identifiersAgree current.bindingLookup
  have bindingSourceName :
      current.binding.sourceName = current.sourceName :=
    ToClight.findLocal?_sourceName_eq current.bindingLookup
  have binding_eq :
      ({
        sourceName := current.sourceName
        identifier := current.binding.identifier
        type := current.binding.type
        kind := .variable
      } : ToClight.LocalBinding) = current.binding := by
    rw [← bindingSourceName, ← current.variableKind]
  apply current.relocate
  cases origin with
  | parameter sourceName sourceSurfaceType localEmission parameter member
      name_eq type_eq =>
      have expression_eq :
          (.local sourceName sourceSurfaceType : Surface.Expr) =
            .local current.sourceName current.sourceSurfaceType :=
        Except.ok.inj
          (localEmission.symm.trans current.localEmission)
      injection expression_eq with sourceName_eq sourceSurfaceType_eq
      have resolution :=
        core.parameterMemberResolves_eq member
          (by simpa only [sourceName_eq] using name_eq)
          identifierEmission
          (by
            have parameterType_eq :
                parameter.type = current.sourceSurfaceType :=
              type_eq.trans sourceSurfaceType_eq
            exact parameterType_eq ▸ current.typeTranslation)
      simpa only [binding_eq] using resolution
  | outerDeclaration sourceName sourceSurfaceType localEmission initializer
      completeType bindingType member typeTranslation declarationType =>
      have expression_eq :
          (.local sourceName sourceSurfaceType : Surface.Expr) =
            .local current.sourceName current.sourceSurfaceType :=
        Except.ok.inj
          (localEmission.symm.trans current.localEmission)
      injection expression_eq with sourceName_eq sourceSurfaceType_eq
      have currentTypeTranslation :
          ToClight.ofType clightContext sourceSurfaceType =
            .ok current.binding.type := by
        simpa only [sourceSurfaceType_eq] using current.typeTranslation
      have bindingType_eq :
          bindingType = current.binding.type :=
        Except.ok.inj
          (typeTranslation.symm.trans currentTypeTranslation)
      have resolution :=
        core.outerDeclarationMemberResolves_eq
          (by
            simpa only [sourceName_eq, sourceSurfaceType_eq] using member)
          (by
            simpa only [sourceSurfaceType_eq, bindingType_eq] using
              declarationType)
          identifierEmission
      simpa only [binding_eq] using resolution
  | codeDeclaration sourceName sourceSurfaceType localEmission declarations
      declarationsEmission member =>
      have expression_eq :
          (.local sourceName sourceSurfaceType : Surface.Expr) =
            .local current.sourceName current.sourceSurfaceType :=
        Except.ok.inj
          (localEmission.symm.trans current.localEmission)
      injection expression_eq with sourceName_eq sourceSurfaceType_eq
      have resolution :=
        core.declarationMemberResolves_eq declarationsEmission
          (by
            simpa only [sourceName_eq, sourceSurfaceType_eq] using member)
          identifierEmission current.typeTranslation
      simpa only [binding_eq] using resolution

end EmittedFunctionLocalOrigin

namespace EmittedFunctionCapturedLocalOrigin

end EmittedFunctionCapturedLocalOrigin

/--
Stable emitted-local origins for every variable in one exact lexical history.

Unlike `CapturedLocalOriginBoundary`, this certificate is
independent of source runtime state, target memory, and the reads eventually
performed by a jump.
-/
structure LocalOriginHistoryBoundary
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (directContext : Direct.Context)
    {code : Code .impure}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation)
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {lexicalJoins : JoinEnv}
    (history :
      JoinHistory globals limits scope lexicalJoins)
    (readLoweringState : ToClight.State) : Type where
  identifiersAgree :
    readLoweringState.SourceIdentifiersAgree clightContext
  origins :
    VariableHistory
      (EmittedFunctionLocalOrigin directContext emitted) history

/--
Generated origins for every captured read admitted by one lexical
history.

This boundary retains identifier agreement at the read state and concrete
emitter provenance for each scoped source variable. Placement at a
selected label is derived below.
-/
structure CapturedLocalOriginBoundary
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement rt model clightContext)
    (directContext : Direct.Context)
    {code : Code .impure}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation)
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {lexicalJoins : JoinEnv}
    {readLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceState : rt.State}
    (history :
      JoinHistory globals limits scope lexicalJoins)
    (reads :
      ScopedJumpCapturedReadBoundary
        refinement directContext scope readLoweringState targetLocals
        targetTemps targetMemory sourceState) : Type where
  identifiersAgree :
    readLoweringState.SourceIdentifiersAgree clightContext
  origin :
    ∀ {fvarId : FVarId} {sourceValue : rt.Value}
        (inScope : scope.variables fvarId)
        (sourceRead :
          rt.read sourceState fvarId = some sourceValue),
      EmittedFunctionCapturedLocalOrigin
        refinement directContext emitted (reads.capture inScope sourceRead)

namespace CapturedLocalOriginBoundary

end CapturedLocalOriginBoundary

/--
Emitted origins of the parameters of the joins visible in `scope` with
lexical join environment `joins`: each parameter of such a join is a C
parameter, an outer declaration, or a declaration of the body of the emitted
function `emitted`.
-/
def EmittedFunctionJoinParameterOrigins
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (directContext : Direct.Context)
    {code : Code .impure}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation)
    (scope : Scope) (joins : JoinEnv) : Type :=
  ∀ {fvarId : FVarId} {arity : Nat} {declaration : FunDecl .impure},
    scope.joins fvarId arity →
      joins fvarId = some declaration →
        ∀ parameter ∈ declaration.params.toList,
          EmittedFunctionLocalOrigin directContext emitted parameter.fvarId

namespace LocalOriginHistoryBoundary

/--
Resolve every stable emitted-local origin at one declared join body and pair
it with the exact current origin. Each pair records that the generated label
retains the same checked C binding.
-/
noncomputable def relocateBindingsAtDeclaredJoin
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {code : Code .impure}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation}
    {target : FunDecl .impure}
    (core :
      EmittedFunctionDeclaredJoinCorePlacement emitted target)
    {globals : GlobalInfo}
    {limits : RuntimeLimits}
    {scope : Scope}
    {lexicalJoins : JoinEnv}
    {initialState : ToClight.State}
    {history :
      JoinHistory globals limits scope lexicalJoins}
    (boundary :
      LocalOriginHistoryBoundary directContext emitted history
        initialState)
    (current :
      LocalBindingHistory directContext clightContext
        initialState history) :
    LocalBindingRelocationHistory directContext clightContext
      initialState core.bodyInitialLoweringState history :=
  boundary.origins.mapWithLookup
    (fun inScope =>
      Classical.choice (current.get inScope))
    (fun _ emittedOrigin currentOrigin =>
      {
        initialOrigin := currentOrigin
        finalOrigin :=
          emittedOrigin.toBindingOriginAtDeclaredJoin core currentOrigin
            boundary.identifiersAgree
        binding_eq := rfl
      })

end LocalOriginHistoryBoundary

namespace CapturedLocalOriginBoundary

end CapturedLocalOriginBoundary

end LeanCodegen.EmitC.Simulation
