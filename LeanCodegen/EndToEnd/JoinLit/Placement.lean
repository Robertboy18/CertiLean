/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.JoinLit.Certificate
import LeanCodegen.Simulation.Concrete.Jump.Setup

/-!
# The emitted placement of `joinLit`'s join point and the setup of a jump to it

The compiler half of a jump to `joinLit`'s join point, for the data recorded
in `EndToEnd.JoinLit.Source`; the emitted body and its lowering are computed by
the kernel:

* `placement`, the `EmittedFunctionStartPlacement` of the emitted body
  inside the lowered C function: nothing precedes `_start`, as both
  parameters are ordinary C parameters;
* `joinCore`, the `EmittedFunctionDeclaredJoinCorePlacement` of the join
  declaration, which heads the body (`DeclaredJoinOnSpine.head`);
* `captureHistory`, the lexical history at the join declaration (`b`, `x`),
  and `captureOrigins`, the emitted origins of its locals and of the join
  parameter `_y.4`;
* `sectionMember`, the `EmittedFunctionSectionMember` of `placement`; and
* `jumpSetup`, the `AllocationJumpStructuralSetup` of a jump to the join
  point at every lowering state, from
  `AllocationJumpStructuralSetup.ofSectionMember`; its `joinPlacement` is
  the `LoweredFunctionJoinPlacement` of the join label.

All of them hold under every continuation of every Clight model.
-/

namespace LeanCodegen.EndToEnd.JoinLit

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.CompCert.V318.Concrete.Runtime

noncomputable section

/-- The impure LCNF body of `joinLit` after internalization. -/
abbrev code : Code .impure :=
  body (.num `_jp 3) (.num `_y 4) (.num `_x 5) (.num `_x 6) (.num `_x 7)
    (.num `_x 8)

/-- The join declaration that heads `code`. -/
abbrev joinTarget : FunDecl .impure :=
  joinDeclaration (.num `_jp 3) (.num `_y 4) (.num `_x 5) (.num `_x 6)
    (.num `_x 7)

codegen_certificate value_eq

codegen_certificate declaration_mem

/-- The emitter context inside `joinLit`. -/
abbrev directContext : Direct.Context :=
  FunctionContext.forDeclaration (resolved.context runtime)
    internalDeclaration

/-- The lowering of the parameter list from an empty string table. -/
def parameterLowering :
    List (Clight.Ident × Clight.CType) × ToClight.State :=
  okValue
    ((definition.parameters.mapM (ToClight.addParameter clightContext)).run
      { stringTable := {} })
    (by decide +kernel)

/-- The lowering state at `_start`: the two parameters are the only locals. -/
abbrev startState : ToClight.State := parameterLowering.2

/-- The Surface-C body the emitter produces for `joinLit`. -/
def emittedBody : Surface.Statement :=
  okValue (Direct.emitCode directContext code) (by decide +kernel)

/-- The checked Clight lowering of the body at `_start`. -/
def bodyLowering : List Clight.Statement × ToClight.State :=
  okValue ((ToClight.lowerStatements clightContext [emittedBody]).run startState)
    (by decide +kernel)

/--
The emitted placement of `joinLit`'s body inside its lowered C function:
nothing precedes `_start`, as both parameters are ordinary C parameters.
-/
def placement {model : ClightSemantics.Model}
    (continuation : ClightSemantics.Continuation model) :
    EmittedFunctionStartPlacement directContext code clightContext lowered
      continuation where
  definition := definition
  stringTable := {}
  parameters := parameterLowering.1
  parameterState := startState
  bodyInitialLoweringState := startState
  bodyFinalLoweringState := bodyLowering.2
  surfaceOuterBefore := []
  body := emittedBody
  entryName := "_start"
  entryLabel := LP64ClightContext.sourceIdentifier "_start"
  clightOuterBefore := []
  bodyStatements := bodyLowering.1
  bodyEmission := eq_okValue _ _
  definitionBody := by kernel_rfl
  parametersLowering := eq_okValue _ _
  entryIdentifier := rfl
  outerBeforeLowering := by
    rw [ToClight.lowerStatements]
    rfl
  bodyLowering := eq_okValue _ _
  functionLowering := lowered_eq
  outerLabelsAbsent := by
    intro statement member
    simp at member

/--
The core placement of the join declaration in the lowered function: its
label, the lowering of its body, and the Surface-C and Clight code around the
label.
-/
def joinCore {model : ClightSemantics.Model}
    (continuation : ClightSemantics.Continuation model) :
    EmittedFunctionDeclaredJoinCorePlacement (placement continuation)
      joinTarget :=
  Classical.choice <|
    (placement continuation).declaredJoinCorePlacement (.head _)

/-! ## The parameters and the head declaration -/

/-- The C parameter of `b`. -/
def bParameter : Surface.Parameter := ⟨.uint8, some "v_b_1_"⟩

/-- The C parameter of `x`. -/
def xParameter : Surface.Parameter := ⟨.uint8, some "v_x_2_"⟩

theorem definition_parameters :
    definition.parameters = [bParameter, xParameter] := by
  kernel_rfl

theorem bParameter_mem {model : ClightSemantics.Model}
    (continuation : ClightSemantics.Continuation model) :
    bParameter ∈ (placement continuation).definition.parameters := by
  show bParameter ∈ definition.parameters
  rw [definition_parameters]
  exact List.mem_cons_self ..

theorem xParameter_mem {model : ClightSemantics.Model}
    (continuation : ClightSemantics.Continuation model) :
    xParameter ∈ (placement continuation).definition.parameters := by
  show xParameter ∈ definition.parameters
  rw [definition_parameters]
  exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

/-- The declaration of the join parameter `_y.4` at the head of the body. -/
def yDeclaration : Surface.Statement :=
  .declare .automatic .uint8 "v___y_4_" none

/-- The only declaration the emitter puts at the head of the body is `yDeclaration`. -/
theorem declareVariables_eq :
    Direct.declareVariables directContext code = .ok [yDeclaration] := by
  kernel_rfl

/-- `directContext` emits `b` as the `uint8` local `v_b_1_`. -/
theorem b_local :
    directContext.local (uniqFVarId 1) = .ok (.local "v_b_1_" .uint8) := by
  kernel_rfl

/-- `directContext` emits `x` as the `uint8` local `v_x_2_`. -/
theorem x_local :
    directContext.local (uniqFVarId 2) = .ok (.local "v_x_2_" .uint8) := by
  kernel_rfl

/-- `directContext` emits the join parameter `_y.4` as the `uint8` local `v___y_4_`. -/
theorem y_local :
    directContext.local (uniqFVarId 3) = .ok (.local "v___y_4_" .uint8) := by
  kernel_rfl

/-! ## The structural setup of a jump to the join point -/

/--
The lexical history of `joinLit` at the declaration of its join point, which
heads the body: the parameters `b` and `x`.
-/
abbrev captureHistory {globals : GlobalInfo} {limits : RuntimeLimits} :
    JoinHistory globals limits
      (Scope.empty.addParams internalParameters.toList) JoinEnv.empty :=
  JoinHistory.empty.addParams internalParameters.toList

/--
The emitted origins of the locals of `captureHistory` extended by the join
parameter: `b` and `x` are parameters of the emitted C function and `_y.4` is
declared by `yDeclaration`.
-/
def captureOrigins {model : ClightSemantics.Model}
    (continuation : ClightSemantics.Continuation model)
    {globals : GlobalInfo} {limits : RuntimeLimits} :
    VariableHistory
      (EmittedFunctionLocalOrigin directContext (placement continuation))
      ((captureHistory (globals := globals) (limits := limits)).addParams
        joinTarget.params.toList) :=
  (VariableHistory.empty.addParams
      (.cons
        (.parameter "v_b_1_" .uint8 b_local bParameter
          (bParameter_mem continuation) rfl rfl)
        (.cons
          (.parameter "v_x_2_" .uint8 x_local xParameter
            (xParameter_mem continuation) rfl rfl)
          .nil))).addParams
    (.cons
      (.codeDeclaration "v___y_4_" .uint8 y_local [yDeclaration]
        declareVariables_eq (List.mem_singleton.mpr rfl))
      .nil)

/-- No join is visible at the declaration of `joinLit`'s join point. -/
def captureJoinOrigins {model : ClightSemantics.Model}
    (continuation : ClightSemantics.Continuation model) :
    EmittedFunctionJoinParameterOrigins directContext (placement continuation)
      (Scope.empty.addParams internalParameters.toList) JoinEnv.empty :=
  fun _ found => by cases found

/-- `placement` is the emitted function of `internalDeclaration` in `resolved`. -/
def sectionMember {model : ClightSemantics.Model}
    (continuation : ClightSemantics.Continuation model) :
    EmittedFunctionSectionMember resolved runtime internalDeclaration
      (placement continuation) where
  declarationMember := declaration_mem
  info := information
  context_eq := rfl
  requireFunction_eq := by kernel_rfl
  active := by decide
  value_eq := value_eq
  emission := definition_eq

/--
The structural setup of a jump to `joinLit`'s join point `_jp.3`, at every
lowering state, for the lexical history `captureHistory` at the join
declaration. Both jumps of `joinLit`, `goto _jp.3 x` in the `false` branch and
the jump with `_x.8` in the `true` branch, are jumps to this join point.
-/
noncomputable def jumpSetup {model : ClightSemantics.Model}
    (functionContinuation : ClightSemantics.Continuation model)
    (state : ToClight.State)
    (continuation : ClightSemantics.Continuation model)
    {globals : GlobalInfo} {limits : RuntimeLimits} :
    AllocationJumpStructuralSetup directContext lowered
      (fvarId := uniqFVarId 7) (declaration := joinTarget) state continuation
      (captureHistory (globals := globals) (limits := limits)) :=
  .ofSectionMember functionSectionCertificate
    (sectionMember functionContinuation) (joinCore functionContinuation)
    (captureOrigins functionContinuation)
    (captureJoinOrigins functionContinuation)

end

end LeanCodegen.EndToEnd.JoinLit
