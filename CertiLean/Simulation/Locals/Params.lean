/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.ToClight.Code

import all CertiLean.Simulation.Block.Locals

/-!
# Generated locals of join and function parameters

`declareVariables` emits every declared join parameter as an uninitialized
automatic local before the executable basic block. This module connects that declaration
pass to the exact local expression selected by `Direct.parameterExpression` and the
internalized local resolver, in three layers. `GeneratedJoinParameterLocal`
holds the generated local alone, `GeneratedJoinParameterVariableLocal` adds
automatic-variable membership, and `JoinParameterLocal` adds resolver
readiness. Each layer has a boundary over a whole parameter list and is transported
through lowering that preserves local lookups. `EmittedCodeLowering` theorems supply
them for every join on the declaration-producing spine, and
`EmittedFunctionDeclaredJoinCorePlacement` theorems supply them for the parameters of a
certified join label.

`FunctionParameterLocal` and its boundary do the same for the current Lean
function's parameters, which are either Clight function parameters or, at a boxed entry,
automatic locals initialized from `_args`. All certificates are compiler-only, and
runtime values are attached later at the jump and entry boundaries.
-/

@[expose] public section

/-!
## Generated locals for join parameters

`declareVariables` emits every declared join parameter as a
uninitialized automatic local before lowering the executable basic block.
This module connects that real declaration pass to the exact local expression
later selected by `Direct.parameterExpression` and the internalized local
resolver.

The certificates here contain compiler computations only. Function
allocation, target memory, and runtime value correspondence are attached at
the later jump-execution boundary.
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.EmitC.SemanticBridge

/--
The exact generated local and parameter expression produced for one
join parameter.

This first layer contains only facts derived from declaration lowering and
`Direct.parameterExpression`. It deliberately does not assume that the
internalized local resolver is ready.
-/
structure GeneratedJoinParameterLocal
    (clightContext : ToClight.Context)
    (loweringState : ToClight.State)
    (parameter : Param .impure) : Type where
  destinationName : String
  destinationSurfaceType : Surface.CType
  generatedLocal :
    GeneratedLocalBindingCertificate clightContext loweringState
      destinationSurfaceType destinationName
  parameterEmission :
    Direct.parameterExpression parameter =
      .ok (.local destinationName destinationSurfaceType)

/--
One generated join-parameter local together with its exact membership in the
automatic-variable list produced by declaration lowering.

This stronger layer is retained at declaration sites so later jump execution
can connect the selected destination to the complete generated Clight
function. Ordinary lexical-local consumers can continue to use
`GeneratedJoinParameterLocal`.
-/
structure GeneratedJoinParameterVariableLocal
    (clightContext : ToClight.Context)
    (loweringState : ToClight.State)
    (parameter : Param .impure) : Type
    extends
      GeneratedJoinParameterLocal clightContext loweringState
        parameter where
  variableMember :
    (generatedLocal.binding.identifier, generatedLocal.binding.type) ∈
      loweringState.variables

/--
The exact generated local selected by both parameter emission and the
internalized local resolver of the emitter.
-/
structure JoinParameterLocal
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (loweringState : ToClight.State)
    (parameter : Param .impure) : Type
    extends
      GeneratedJoinParameterLocal clightContext loweringState
        parameter where
  parameterLocalEmission :
    directContext.local parameter.fvarId =
      .ok (.local destinationName destinationSurfaceType)

/--
Generated destinations for every parameter of one declared join,
before internalized-local resolver readiness is attached.
-/
def GeneratedJoinParameterLocalBoundary
    (clightContext : ToClight.Context)
    (loweringState : ToClight.State)
    (parameters : List (Param .impure)) : Prop :=
  ∀ parameter ∈ parameters,
    Nonempty
      (GeneratedJoinParameterLocal clightContext loweringState
        parameter)

/--
Generated destinations and automatic-variable membership for every
parameter of one declared join.
-/
def GeneratedJoinParameterVariableLocalBoundary
    (clightContext : ToClight.Context)
    (loweringState : ToClight.State)
    (parameters : List (Param .impure)) : Prop :=
  ∀ parameter ∈ parameters,
    Nonempty
      (GeneratedJoinParameterVariableLocal clightContext
        loweringState parameter)

/--
Compiler-generated destinations selected by the internalized local
resolver for every parameter of one declared join.
-/
def JoinParameterLocalBoundary
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (loweringState : ToClight.State)
    (parameters : List (Param .impure)) : Prop :=
  ∀ parameter ∈ parameters,
    Nonempty
      (JoinParameterLocal directContext clightContext
        loweringState parameter)

namespace GeneratedJoinParameterLocal

/--
Transport one exact generated join-parameter local through lowering that
preserves its checked local lookup.
-/
@[no_expose] def rebaseLoweringState
    {clightContext : ToClight.Context}
    {initialState finalState : ToClight.State}
    {parameter : Param .impure}
    (preserves :
      ∀ {name binding},
        ToClight.findLocal? name initialState.locals = some binding →
          ToClight.findLocal? name finalState.locals = some binding)
    (certificate :
      GeneratedJoinParameterLocal clightContext initialState
        parameter) :
    GeneratedJoinParameterLocal clightContext finalState
      parameter where
  destinationName := certificate.destinationName
  destinationSurfaceType := certificate.destinationSurfaceType
  generatedLocal :=
    GeneratedLocalBindingCertificate.ofResolution
      certificate.generatedLocal.binding
      certificate.generatedLocal.typeTranslation
      certificate.generatedLocal.kind
      (preserves certificate.generatedLocal.resolves)
  parameterEmission := certificate.parameterEmission

end GeneratedJoinParameterLocal

namespace GeneratedJoinParameterVariableLocal

/--
Transport one generated join-parameter variable through lowering that
preserves both its checked local lookup and automatic-variable membership.
-/
@[no_expose] def rebaseLoweringState
    {clightContext : ToClight.Context}
    {initialState finalState : ToClight.State}
    {parameter : Param .impure}
    (preservesLocal :
      ∀ {name binding},
        ToClight.findLocal? name initialState.locals = some binding →
          ToClight.findLocal? name finalState.locals = some binding)
    (preservesVariable :
      ∀ {item},
        item ∈ initialState.variables →
          item ∈ finalState.variables)
    (certificate :
      GeneratedJoinParameterVariableLocal clightContext
        initialState parameter) :
    GeneratedJoinParameterVariableLocal clightContext
      finalState parameter where
  toGeneratedJoinParameterLocal :=
    certificate.toGeneratedJoinParameterLocal.rebaseLoweringState
      preservesLocal
  variableMember :=
    preservesVariable certificate.variableMember

end GeneratedJoinParameterVariableLocal

namespace GeneratedJoinParameterLocalBoundary

/--
Transport every generated join-parameter destination through one lowering
state change that preserves existing local lookups.
-/
theorem rebaseLoweringState
    {clightContext : ToClight.Context}
    {initialState finalState : ToClight.State}
    {parameters : List (Param .impure)}
    (preserves :
      ∀ {name binding},
        ToClight.findLocal? name initialState.locals = some binding →
          ToClight.findLocal? name finalState.locals = some binding)
    (locals :
      GeneratedJoinParameterLocalBoundary clightContext
        initialState parameters) :
    GeneratedJoinParameterLocalBoundary clightContext
      finalState parameters := by
  intro parameter member
  exact
    ⟨(Classical.choice (locals parameter member)).rebaseLoweringState
      preserves⟩

end GeneratedJoinParameterLocalBoundary

namespace GeneratedJoinParameterVariableLocalBoundary

/-- Forget automatic-variable membership while retaining exact destinations. -/
theorem toGenerated
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {parameters : List (Param .impure)}
    (locals :
      GeneratedJoinParameterVariableLocalBoundary clightContext
        loweringState parameters) :
    GeneratedJoinParameterLocalBoundary clightContext
      loweringState parameters := by
  intro parameter member
  exact
    ⟨(Classical.choice
      (locals parameter member)).toGeneratedJoinParameterLocal⟩

/--
Transport every generated join-parameter variable through a lowering-state
change preserving local lookups and automatic-variable membership.
-/
theorem rebaseLoweringState
    {clightContext : ToClight.Context}
    {initialState finalState : ToClight.State}
    {parameters : List (Param .impure)}
    (preservesLocal :
      ∀ {name binding},
        ToClight.findLocal? name initialState.locals = some binding →
          ToClight.findLocal? name finalState.locals = some binding)
    (preservesVariable :
      ∀ {item},
        item ∈ initialState.variables →
          item ∈ finalState.variables)
    (locals :
      GeneratedJoinParameterVariableLocalBoundary clightContext
        initialState parameters) :
    GeneratedJoinParameterVariableLocalBoundary clightContext
      finalState parameters := by
  intro parameter member
  exact
    ⟨(Classical.choice (locals parameter member)).rebaseLoweringState
      preservesLocal preservesVariable⟩

end GeneratedJoinParameterVariableLocalBoundary

namespace JoinParameterLocal

/--
Attach the checked internalized-local resolver equality to a generated
join-parameter destination.
-/
def ofGenerated
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {parameter : Param .impure}
    (generated :
      GeneratedJoinParameterLocal clightContext loweringState
        parameter)
    (ready :
      NameReadiness.ParameterResolverReady directContext parameter) :
    JoinParameterLocal directContext clightContext loweringState
      parameter where
  toGeneratedJoinParameterLocal := generated
  parameterLocalEmission :=
    ready.local_eq_parameterExpression.trans generated.parameterEmission

/--
Transport one exact join-parameter local through lowering that preserves its
checked generated-local lookup.
-/
@[no_expose] def rebaseLoweringState
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState finalState : ToClight.State}
    {parameter : Param .impure}
    (preserves :
      ∀ {name binding},
        ToClight.findLocal? name initialState.locals = some binding →
          ToClight.findLocal? name finalState.locals = some binding)
    (certificate :
      JoinParameterLocal directContext clightContext
        initialState parameter) :
    JoinParameterLocal directContext clightContext
      finalState parameter where
  toGeneratedJoinParameterLocal :=
    certificate.toGeneratedJoinParameterLocal.rebaseLoweringState
      preserves
  parameterLocalEmission := certificate.parameterLocalEmission

end JoinParameterLocal

namespace JoinParameterLocalBoundary

/--
Attach resolver readiness to every generated destination in one join
parameter list.
-/
theorem ofGenerated
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {parameters : List (Param .impure)}
    (generated :
      GeneratedJoinParameterLocalBoundary clightContext
        loweringState parameters)
    (ready :
      NameReadiness.JoinParametersResolverReady directContext parameters) :
    JoinParameterLocalBoundary directContext clightContext
      loweringState parameters := by
  intro parameter member
  exact
    ⟨JoinParameterLocal.ofGenerated
      (Classical.choice (generated parameter member))
      (ready.parameter member)⟩

end JoinParameterLocalBoundary

namespace EmittedCodeLowering

/--
The real declaration prefix of a successfully lowered code body
contains an exact generated local and automatic-variable membership for every
parameter of every declared join on its declaration-producing spine.
-/
theorem declaredJoinParameterVariableLocals
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {code : Code .impure}
    {surfaceBody : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightBody : CertiLean.CompCert.V318.Clight.Statement}
    (lowering :
      EmittedCodeLowering directContext clightContext code surfaceBody
        initialState finalState clightBody)
    {target : FunDecl .impure}
    (spine :
      DeclaredJoinOnSpine directContext target code) :
    GeneratedJoinParameterVariableLocalBoundary clightContext
      lowering.basicInitialState target.params.toList := by
  intro parameter parameterMember
  obtain ⟨declarations, emittedDeclarations, _⟩ :=
    ConstructorCorrespondence.declareVariables_text
      lowering.declarationsEmission
  obtain ⟨surfaceType, typeEmission, declarationMember⟩ :=
    spine.declarationMember emittedDeclarations
      parameterMember
  obtain ⟨identifier, clightType, identifierResolution,
      typeTranslation, localResolution⟩ :=
    lower_declareVariables_member_resolves_generated
      lowering.declarationsEmission emittedDeclarations
      lowering.declarationsLowering declarationMember
  have variableMember :
      (identifier, clightType) ∈
        lowering.basicInitialState.variables :=
    lower_declareVariables_member_variable
      lowering.declarationsEmission emittedDeclarations
      lowering.declarationsLowering declarationMember
      identifierResolution typeTranslation
  have parameterEmission :
      Direct.parameterExpression parameter =
        .ok
          (.local (Direct.binderName parameter.binderName)
            surfaceType) := by
    simp [Direct.parameterExpression, typeEmission,
      Functor.map, Except.map]
  let binding : ToClight.LocalBinding := {
    sourceName := Direct.binderName parameter.binderName
    identifier := identifier
    type := clightType
    kind := .variable
  }
  exact ⟨{
    destinationName := Direct.binderName parameter.binderName
    destinationSurfaceType := surfaceType
    generatedLocal :=
      GeneratedLocalBindingCertificate.ofResolution binding
        typeTranslation rfl (by simpa [binding] using localResolution)
    parameterEmission := parameterEmission
    variableMember := by
      change (identifier, clightType) ∈
        lowering.basicInitialState.variables
      exact variableMember
  }⟩

end EmittedCodeLowering

end CertiLean.EmitC.Simulation

/-!
## Generated locals for current function parameters

Current Lean function parameters have two representations:

* ordinary parameters are Clight function parameters;
* boxed-entry parameters are automatic locals initialized from `_args`.

Both representations resolve through the same generated-local machinery at
the emitted body entry. This module records that compiler-only fact together
with membership in the checked Clight function. Runtime allocation and memory
contents remain separate entry invariants.
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318

/--
The exact generated local selected for one current Lean function parameter,
together with its occurrence in the checked Clight function.
-/
structure FunctionParameterLocal
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (function : Clight.Function)
    (loweringState : ToClight.State)
    (parameter : Param .impure) : Type
    extends
      JoinParameterLocal directContext clightContext loweringState
        parameter where
  functionMember :
    (generatedLocal.binding.identifier, generatedLocal.binding.type) ∈
      function.parameters ++ function.variables

/--
Checked-Clight destinations for every current Lean function parameter
in the selected list.
-/
def FunctionParameterLocalBoundary
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (function : Clight.Function)
    (loweringState : ToClight.State)
    (parameters : List (Param .impure)) : Prop :=
  ∀ parameter ∈ parameters,
    Nonempty
      (FunctionParameterLocal directContext clightContext function
        loweringState parameter)

namespace FunctionParameterLocal

/--
Attach checked-function membership to an exact generated parameter local.
-/
def ofParameterLocal
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {parameter : Param .impure}
    (parameterLocal :
      JoinParameterLocal directContext clightContext loweringState
        parameter)
    (functionMember :
      (parameterLocal.generatedLocal.binding.identifier,
          parameterLocal.generatedLocal.binding.type) ∈
        function.parameters ++ function.variables) :
    FunctionParameterLocal directContext clightContext function
      loweringState parameter where
  toJoinParameterLocal := parameterLocal
  functionMember := functionMember

/--
Transport one current-parameter destination through lowering that preserves
its exact local lookup.
-/
@[no_expose] def rebaseLoweringState
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {function : Clight.Function}
    {initialState finalState : ToClight.State}
    {parameter : Param .impure}
    (preserves :
      ∀ {name binding},
        ToClight.findLocal? name initialState.locals = some binding →
          ToClight.findLocal? name finalState.locals = some binding)
    (certificate :
      FunctionParameterLocal directContext clightContext function
        initialState parameter) :
    FunctionParameterLocal directContext clightContext function
      finalState parameter where
  toJoinParameterLocal :=
    certificate.toJoinParameterLocal.rebaseLoweringState preserves
  functionMember := certificate.functionMember

end FunctionParameterLocal

namespace FunctionParameterLocalBoundary

/--
Transport every current-function parameter destination through lowering that
preserves existing local lookups.
-/
theorem rebaseLoweringState
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {function : Clight.Function}
    {initialState finalState : ToClight.State}
    {parameters : List (Param .impure)}
    (preserves :
      ∀ {name binding},
        ToClight.findLocal? name initialState.locals = some binding →
          ToClight.findLocal? name finalState.locals = some binding)
    (locals :
      FunctionParameterLocalBoundary directContext clightContext
        function initialState parameters) :
    FunctionParameterLocalBoundary directContext clightContext
      function finalState parameters := by
  intro parameter member
  exact
    ⟨(Classical.choice (locals parameter member)).rebaseLoweringState
      preserves⟩

end FunctionParameterLocalBoundary

end CertiLean.EmitC.Simulation
