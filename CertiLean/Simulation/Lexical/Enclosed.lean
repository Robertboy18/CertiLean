/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Jump.Resolved
public import CertiLean.Simulation.Lexical.Lowered
public import CertiLean.Simulation.Lexical.Origin

/-!
# Joins in enclosed blocks

The emitter makes a code block of every join body and every `cases` alternative, so a join can be
declared in a block that other blocks enclose. The label of such a join is nested in the emitted
body of the function, and the declarations of the blocks that enclose it are in its scope.

* `BlockPosition.enclosedJoinLabel`: the label of a join on the spine of a block `block` of a
  block `enclosing` of the root is nested in the root's statement, with the declarations of the
  root, of `enclosing` and of `block` in its scope;
* `NestedJoinPlacement`: the label of a join in a lowered function, with one lowering run of the
  join body from a state that keeps every local resolved at the start of the code and resolves
  every declaration in the label's scope;
* `EmittedFunctionStartPlacement.labelPlacement`: every join whose label is nested in the
  emitted body, with a scope that holds the declarations of the code and of the join's parameters,
  has such a placement with that scope;
* `EmittedFunctionStartPlacement.nestedJoinPlacement`: every join of a block of an emitted
  function has such a placement, whose scope holds the declarations of the enclosing block and of
  the join's own block;
* `NestedJoinPlacement.resolvedLabel`: its label is a resolved placement when the labels of the
  function body are distinct;
* `NestedJoinPlacement.scopeResolves_eq`, `NestedJoinPlacement.scopedResolves` and
  `NestedJoinPlacement.localResolves`: every uninitialized declaration in the scope, every local
  named by one, and every generated origin of a local (a parameter, an outer declaration, a
  declaration of the code), resolves to its checked binding at the start of the join body;
* `NestedJoinPlacement.toResolvedJoin`: it is a `ResolvedJoinPlacement` of the join under every
  continuation, with `ClightSemantics.findLabel_callContinuation` (a label search keeps the call
  continuation) and `EmittedFunctionStartPlacement.sourceIdentifiersAgree`;
* `ScopedLocalOrigin`, `ScopedLocalOrigin.widen`, `ScopedLocalOrigin.resolves` and
  `NestedJoinPlacement.relocateBindings`: a local has an origin in a list of statements when it
  has an emitted origin or is declared in the list, an origin stays one in every larger list, an
  origin in the scope of a nested join's label resolves at the start of the join body, and every
  lexical history whose locals have such origins relocates to the start of the join body with the
  same bindings.

All results hold for every emitted function and every join.
-/

@[expose] public section

namespace CertiLean.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.SemanticBridge

/-- **The label of a join in an enclosed block is nested in the root's statement.** If `root`
emits to `rootStatement`, the label of a join at a point of the spine of a block `block` of a
block `enclosing` of `root` is nested in `rootStatement`, its body is the statement of the join
body, and the declarations of `root`, of `enclosing` and of `block` are in its scope. -/
theorem BlockPosition.enclosedJoinLabel {context : Direct.Context}
    {root enclosing block next : Code .impure} {declaration : FunDecl .impure}
    (outer : BlockPosition context root enclosing enclosing)
    (inner : BlockPosition context enclosing block (.jp declaration next))
    {rootStatement : Surface.Statement}
    (rootEmission : Direct.emitCode context root = .ok rootStatement) :
    ∃ body scope, Direct.emitCode context declaration.value = .ok body ∧
      SurfaceNested rootStatement (.label (Direct.binderName declaration.binderName) [body])
        scope ∧
      (∀ declarations, Direct.declareVariables context root = .ok declarations →
        declarations ⊆ scope) ∧
      (∀ declarations, Direct.declareVariables context enclosing = .ok declarations →
        declarations ⊆ scope) ∧
      ∀ declarations, Direct.declareVariables context block = .ok declarations →
        declarations ⊆ scope := by
  obtain ⟨outerDeclarations, _, outerScope, outerEmission, outerNested, enclosingEmission, rootIn,
    -⟩ := outer.emission rootEmission
  obtain ⟨body, declarations, scope, bodyEmission, declarationsEmission, nested, enclosingIn⟩ :=
    inner.joinLabel enclosingEmission
  refine ⟨body, declarations ++ scope ++ outerScope, bodyEmission, outerNested.trans nested,
    fun _ rootEmission _ member => ?_, fun _ emission _ member =>
      List.mem_append_left _ (enclosingIn _ emission member),
    fun _ emission _ member => ?_⟩
  · rcases List.mem_append.mp (rootIn _ rootEmission member) with member | member
    · exact List.mem_append_left _ (enclosingIn _ outerEmission member)
    · exact List.mem_append_right _ member
  · cases Except.ok.inj (emission.symm.trans declarationsEmission)
    exact List.mem_append_left _ (List.mem_append_left _ member)

/-- **Every declaration in the scope of a nesting is nested.** Every statement in the scope of a
statement nested in `outer` is itself nested in `outer`. -/
theorem SurfaceNested.of_scope {outer inner : Surface.Statement} {scope : List Surface.Statement}
    (nested : SurfaceNested outer inner scope) {statement : Surface.Statement}
    (member : statement ∈ scope) :
    ∃ statementScope, SurfaceNested outer statement statementScope := by
  induction nested with
  | refl => cases member
  | codeBlock previous _ ih =>
      rcases List.mem_append.mp member with member | member
      · obtain ⟨first, rest, rfl⟩ := List.append_of_mem member
        rw [List.append_assoc, List.cons_append] at previous
        exact ⟨_, .codeBlock previous (List.mem_cons_self ..)⟩
      · exact ih member
  | label previous _ ih =>
      rcases List.mem_append.mp member with member | member
      · obtain ⟨first, rest, rfl⟩ := List.append_of_mem member
        rw [List.append_assoc, List.cons_append] at previous
        exact ⟨_, .label previous (List.mem_cons_self ..)⟩
      · exact ih member
  | ifThen _ ih => exact ih member
  | ifElse _ ih => exact ih member
  | switchArm previous armMember arm_eq _ ih =>
      rcases List.mem_append.mp member with member | member
      · obtain ⟨first, rest, rfl⟩ := List.append_of_mem member
        rw [List.append_assoc, List.cons_append] at arm_eq
        exact ⟨_, .switchArm previous armMember arm_eq (List.mem_cons_self ..)⟩
      · exact ih member

private theorem statementKeepsVariable (context : ToClight.Context)
    (item : Clight.Ident × Clight.CType) :
    ∀ statement (before : ToClight.State) result after, item ∈ before.variables →
      (ToClight.lowerStatement context statement).run before = .ok (result, after) →
        item ∈ after.variables :=
  fun statement before _ after kept lowering =>
    ToClight.lowerStatement_preservesVariable context statement before _ after item lowering kept

private theorem exprKeepsVariable (context : ToClight.Context)
    (item : Clight.Ident × Clight.CType) :
    ∀ expression (before : ToClight.State) result after, item ∈ before.variables →
      (ToClight.lowerExpr context expression).run before = .ok (result, after) →
        item ∈ after.variables := by
  intro expression before _ after kept lowering
  rw [ToClight.lowerExpr_preservesVariables context expression before _ after lowering]
  exact kept

/-- **A nested declaration is a variable of the lowering.** For every successful lowering of
`outer`, every uninitialized automatic declaration nested in `outer` occurs as its checked
identifier and type in the variables at the end of the lowering. -/
theorem SurfaceNested.declarationVariable {context : ToClight.Context}
    {outer : Surface.Statement} {scope : List Surface.Statement} {surfaceType : Surface.CType}
    {name : String} {identifier : Clight.Ident} {clightType : Clight.CType}
    (nested : SurfaceNested outer (.declare .automatic surfaceType name none) scope)
    {state finalState : ToClight.State} {lowered : Clight.Statement}
    (lowering : (ToClight.lowerStatement context outer).run state = .ok (lowered, finalState))
    (named : context.identifier name = some identifier)
    (typed : ToClight.ofType context surfaceType = .ok clightType) :
    (identifier, clightType) ∈ finalState.variables := by
  obtain ⟨_, _, _, run, -, -, reach⟩ := nested.lowered lowering
  refine (reach _ (statementKeepsVariable context _) (exprKeepsVariable context _)).2
    (fun _ _ kept => kept) ?_
  rw [ToClight.lower_declaration_without_initializer_variables_eq named typed run]
  exact ToClight.mem_addVariable.mpr (.inl rfl)

/--
`NestedJoinPlacement emitted target`: the label `label` of the join `target` in the lowered
function of `emitted` is nested in the function body, and its body is one `lowerStatements` run of
the emitted join body. That run starts from a state that keeps every local resolved at the start
of the emitted code, agrees with the context's identifiers when that start does, and resolves
every declaration in `scope`, which holds the declarations of the code and the join's parameters;
the variables and string entries at its end are the function's, and so is every uninitialized
declaration in `scope`.
-/
structure NestedJoinPlacement {model : ClightSemantics.Model} {directContext : Direct.Context}
    {code : Code .impure} {clightContext : ToClight.Context} {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (emitted : EmittedFunctionStartPlacement directContext code clightContext lowered continuation)
    (target : FunDecl .impure) : Type where
  label : Clight.Ident
  body : Surface.Statement
  scope : List Surface.Statement
  bodyInitialLoweringState : ToClight.State
  bodyFinalLoweringState : ToClight.State
  labelBodyStatements : List Clight.Statement
  targetIdentifier : clightContext.identifier (Direct.binderName target.binderName) = some label
  bodyEmission : Direct.emitCode directContext target.value = .ok body
  bodyLowering :
    (ToClight.lowerStatements clightContext [body]).run bodyInitialLoweringState =
      .ok (labelBodyStatements, bodyFinalLoweringState)
  nested :
    SubStatement (.label label (Clight.Statement.sourceSeq labelBodyStatements))
      lowered.function.body
  sourceIdentifiersAgree :
    emitted.bodyInitialLoweringState.SourceIdentifiersAgree clightContext →
      bodyInitialLoweringState.SourceIdentifiersAgree clightContext
  keepsLocal :
    ∀ name binding,
      ToClight.findLocal? name emitted.bodyInitialLoweringState.locals = some binding →
      ToClight.findLocal? name bodyInitialLoweringState.locals = some binding
  scopeResolves : bodyInitialLoweringState.ScopeResolves clightContext scope
  rootScope :
    ∀ declarations, Direct.declareVariables directContext code = .ok declarations →
      declarations ⊆ scope
  finalVariableMember :
    ∀ item, item ∈ bodyFinalLoweringState.variables → item ∈ lowered.function.variables
  finalStringEntryMember :
    ∀ entry, entry ∈ bodyFinalLoweringState.stringTable.entries →
      entry ∈ lowered.stringTable.entries
  parameterDeclaration :
    ∀ {parameter : Param .impure}, parameter ∈ target.params.toList →
      ∃ surfaceType, Direct.ofImpureType parameter.type = .ok surfaceType ∧
        .declare .automatic surfaceType (Direct.binderName parameter.binderName) none ∈ scope
  scopeVariable :
    ∀ {surfaceType : Surface.CType} {name : String} {identifier : Clight.Ident}
      {clightType : Clight.CType}, .declare .automatic surfaceType name none ∈ scope →
      clightContext.identifier name = some identifier →
      ToClight.ofType clightContext surfaceType = .ok clightType →
      (identifier, clightType) ∈ lowered.function.variables

/-- **Every nested join label of an emitted function has a nested placement.** For every emitted
function placement, a join `target` whose body emits to `body` and whose label is nested in the
emitted body with the scope `scope` has a `NestedJoinPlacement` with that scope, when `scope` holds
the declarations of the code and declares every parameter of `target` at its emitted type. -/
theorem _root_.CertiLean.EmitC.SemanticBridge.EmittedFunctionStartPlacement.labelPlacement
    {model : ClightSemantics.Model}
    {directContext : Direct.Context} {code : Code .impure} {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction} {continuation : ClightSemantics.Continuation model}
    (emitted : EmittedFunctionStartPlacement directContext code clightContext lowered continuation)
    {target : FunDecl .impure} {body : Surface.Statement} {scope : List Surface.Statement}
    (bodyEmission : Direct.emitCode directContext target.value = .ok body)
    (nested :
      SurfaceNested emitted.body (.label (Direct.binderName target.binderName) [body]) scope)
    (rootIn :
      ∀ declarations, Direct.declareVariables directContext code = .ok declarations →
        declarations ⊆ scope)
    (parameterDeclaration :
      ∀ {parameter : Param .impure}, parameter ∈ target.params.toList →
        ∃ surfaceType, Direct.ofImpureType parameter.type = .ok surfaceType ∧
          .declare .automatic surfaceType (Direct.binderName parameter.binderName) none ∈
            scope) :
    ∃ placement : NestedJoinPlacement emitted target, placement.scope = scope := by
  obtain ⟨statement, run, statements_eq⟩ :=
    ToClight.lowerStatements_singleton_success emitted.bodyLowering
  obtain ⟨label, bodyState, bodyFinal, loweredBody, named, bodyRun, sub, agree, inScope, keeps,
    reach⟩ := nested.loweredLabel run
  have functionBody := lowerFunction_generatedStart_body emitted.definitionBody
    emitted.parametersLowering emitted.entryIdentifier emitted.outerBeforeLowering
    emitted.bodyLowering emitted.functionLowering
  rw [statements_eq] at functionBody
  have nonSkip : Clight.Statement.label label (Clight.Statement.sourceSeq loweredBody) ≠ .skip := by
    simp
  refine ⟨
    { label, body, scope, bodyInitialLoweringState := bodyState,
      bodyFinalLoweringState := bodyFinal, labelBodyStatements := loweredBody,
      targetIdentifier := named, bodyEmission, bodyLowering := bodyRun, nested := ?_,
      sourceIdentifiersAgree := agree, keepsLocal := keeps, scopeResolves := inScope,
      rootScope := rootIn, finalVariableMember := fun item member => ?_,
      finalStringEntryMember := fun entry member => ?_,
      parameterDeclaration := parameterDeclaration,
      scopeVariable := fun member named typed => ?_ }, rfl⟩
  · rw [functionBody]
    exact SubStatement.sourceSeq
      (.labelBody (SubStatement.sourceSeq sub (List.mem_singleton_self _) nonSkip))
      (List.mem_append_right _ (List.mem_singleton_self _)) nonSkip
  · rw [emitted.functionVariables, List.mem_reverse]
    exact reach (fun state => item ∈ state.variables)
      (fun statement before _ after kept lowering =>
        ToClight.lowerStatement_preservesVariable clightContext statement before _ after item
          lowering kept)
      (fun expression before _ after kept lowering => by
        rw [ToClight.lowerExpr_preservesVariables clightContext expression before _ after lowering]
        exact kept)
      (fun _ _ kept => kept) member
  · rw [emitted.functionStringTable]
    exact reach (fun state => entry ∈ state.stringTable.entries)
      (fun statement before _ after kept lowering =>
        (ToClight.lowerStatement_preservesRelation (relation := ToClight.StringRegistryExtension)
          clightContext statement before _ after
          lowering).entries entry kept)
      (fun expression before _ after kept lowering =>
        (ToClight.lowerExpr_preservesRelation (relation := ToClight.StringRegistryExtension)
          clightContext expression before _ after
          lowering).entries entry kept)
      (fun _ _ kept => kept) member
  · obtain ⟨_, declarationNested⟩ := nested.of_scope member
    rw [emitted.functionVariables, List.mem_reverse]
    exact declarationNested.declarationVariable run named typed

/-- **Every join of an enclosed block of an emitted function has a nested placement.** For every
emitted function placement and every join at a point of the spine of a block `block` of a block
`enclosing` of the code, there is a `NestedJoinPlacement` of the join whose scope holds the
declarations of `enclosing` and of `block`. -/
theorem _root_.CertiLean.EmitC.SemanticBridge.EmittedFunctionStartPlacement.nestedJoinPlacement
    {model : ClightSemantics.Model}
    {directContext : Direct.Context} {code : Code .impure} {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction} {continuation : ClightSemantics.Continuation model}
    (emitted : EmittedFunctionStartPlacement directContext code clightContext lowered continuation)
    {enclosing block next : Code .impure} {target : FunDecl .impure}
    (outer : BlockPosition directContext code enclosing enclosing)
    (inner : BlockPosition directContext enclosing block (.jp target next)) :
    ∃ placement : NestedJoinPlacement emitted target,
      (∀ declarations, Direct.declareVariables directContext enclosing = .ok declarations →
        declarations ⊆ placement.scope) ∧
      ∀ declarations, Direct.declareVariables directContext block = .ok declarations →
        declarations ⊆ placement.scope := by
  obtain ⟨body, scope, bodyEmission, nested, rootIn, enclosingIn, blockIn⟩ :=
    outer.enclosedJoinLabel inner emitted.bodyEmission
  obtain ⟨placement, rfl⟩ := emitted.labelPlacement bodyEmission nested rootIn fun member => by
    obtain ⟨_, _, _, _, _, enclosingEmission, -⟩ := outer.emission emitted.bodyEmission
    obtain ⟨blockDeclarations, _, _, blockEmission, -⟩ := inner.emission enclosingEmission
    obtain ⟨surfaceType, typeEmission, declared⟩ :=
      inner.declaredJoinOnSpine.declarationStatementMember blockEmission member
    exact ⟨surfaceType, typeEmission, blockIn _ blockEmission declared⟩
  exact ⟨placement, enclosingIn, blockIn⟩

end CertiLean.EmitC.Simulation

namespace CertiLean.CompCert.V318.ClightSemantics

mutual

/-- A label search keeps the call continuation: the continuation at a found label returns where
the continuation of the search does. -/
theorem findLabel_callContinuation
    {model : ClightSemantics.Model} {label : Clight.Ident} :
    ∀ {statement : Clight.Statement} {continuation : ClightSemantics.Continuation model}
      {found : Clight.Statement} {foundContinuation : ClightSemantics.Continuation model},
      ClightSemantics.findLabel label statement continuation = some (found, foundContinuation) →
        foundContinuation.callContinuation = continuation.callContinuation
  | .sequence first second, continuation, _, _, search => by
    simp only [ClightSemantics.findLabel] at search
    split at search
    · next firstSearch =>
      cases search
      exact (findLabel_callContinuation firstSearch :)
    · exact (findLabel_callContinuation search :)
  | .ifThenElse _ thenBranch elseBranch, continuation, _, _, search => by
    simp only [ClightSemantics.findLabel] at search
    split at search
    · next thenSearch =>
      cases search
      exact (findLabel_callContinuation thenSearch :)
    · exact (findLabel_callContinuation search :)
  | .loop body increment, continuation, _, _, search => by
    simp only [ClightSemantics.findLabel] at search
    split at search
    · next bodySearch =>
      cases search
      exact (findLabel_callContinuation bodySearch :)
    · exact (findLabel_callContinuation search :)
  | .switch _ statements, continuation, _, _, search => by
    simp only [ClightSemantics.findLabel] at search
    exact (findLabelInLabeled_callContinuation search :)
  | .label candidate body, continuation, _, _, search => by
    simp only [ClightSemantics.findLabel] at search
    split at search
    · cases search
      rfl
    · exact (findLabel_callContinuation search :)
  | .skip, _, _, _, search => by simp [ClightSemantics.findLabel] at search
  | .assign .., _, _, _, search => by simp [ClightSemantics.findLabel] at search
  | .setTemp .., _, _, _, search => by simp [ClightSemantics.findLabel] at search
  | .call .., _, _, _, search => by simp [ClightSemantics.findLabel] at search
  | .builtin .., _, _, _, search => by simp [ClightSemantics.findLabel] at search
  | .break, _, _, _, search => by simp [ClightSemantics.findLabel] at search
  | .continue, _, _, _, search => by simp [ClightSemantics.findLabel] at search
  | .return .., _, _, _, search => by simp [ClightSemantics.findLabel] at search
  | .goto .., _, _, _, search => by simp [ClightSemantics.findLabel] at search

/-- A label search in switch arms keeps the call continuation. -/
theorem findLabelInLabeled_callContinuation
    {model : ClightSemantics.Model} {label : Clight.Ident} :
    ∀ {statements : Clight.LabeledStatements} {continuation : ClightSemantics.Continuation model}
      {found : Clight.Statement} {foundContinuation : ClightSemantics.Continuation model},
      ClightSemantics.findLabelInLabeled label statements continuation =
          some (found, foundContinuation) →
        foundContinuation.callContinuation = continuation.callContinuation
  | .nil, _, _, _, search => by simp [ClightSemantics.findLabelInLabeled] at search
  | .cons _ statement tail, continuation, _, _, search => by
    simp only [ClightSemantics.findLabelInLabeled] at search
    split at search
    · next armSearch =>
      cases search
      exact (findLabel_callContinuation armSearch :)
    · exact (findLabelInLabeled_callContinuation search :)

end


end CertiLean.CompCert.V318.ClightSemantics

namespace CertiLean.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.SemanticBridge

/-- At the start of the emitted code of a function the local bindings agree with the context's
identifiers. -/
theorem _root_.CertiLean.EmitC.SemanticBridge.EmittedFunctionStartPlacement.sourceIdentifiersAgree
    {model : ClightSemantics.Model}
    {directContext : Direct.Context} {code : Code .impure} {clightContext : ToClight.Context}
    {lowered : ToClight.LoweredFunction} {continuation : ClightSemantics.Continuation model}
    (emitted :
      EmittedFunctionStartPlacement directContext code clightContext lowered continuation) :
    emitted.bodyInitialLoweringState.SourceIdentifiersAgree clightContext :=
  ToClight.lowerStatements_preservesSourceIdentifiers clightContext emitted.surfaceOuterBefore
    emitted.parameterState emitted.clightOuterBefore emitted.bodyInitialLoweringState
    (ToClight.lowerParameters_preservesSourceIdentifiers clightContext
      emitted.definition.parameters { stringTable := emitted.stringTable } emitted.parameters
      emitted.parameterState
      (by intro name binding resolved; simp [ToClight.findLocal?] at resolved)
      emitted.parametersLowering)
    emitted.outerBeforeLowering

namespace NestedJoinPlacement

variable {model : ClightSemantics.Model} {directContext : Direct.Context} {code : Code .impure}
  {clightContext : ToClight.Context} {lowered : ToClight.LoweredFunction}
  {continuation : ClightSemantics.Continuation model}
  {emitted : EmittedFunctionStartPlacement directContext code clightContext lowered continuation}
  {target : FunDecl .impure}

/-- The label of a nested join placement is a resolved placement under every continuation when
the labels of the function body are distinct. -/
theorem resolvedLabel (placement : NestedJoinPlacement emitted target)
    (nodup : lowered.function.body.declaredLabels.Nodup)
    (labelContinuation : ClightSemantics.Continuation model) :
    ∃ bodyContinuation, ResolvedLabelPlacement model lowered.function labelContinuation
      bodyContinuation placement.label placement.labelBodyStatements :=
  placement.nested.resolvedLabelPlacement nodup labelContinuation

/-- Every uninitialized declaration in the scope of a nested join placement resolves to its
checked binding at the start of the join body. -/
theorem scopeResolves_eq (placement : NestedJoinPlacement emitted target)
    {surfaceType : Surface.CType} {name : String} {identifier : Clight.Ident}
    {clightType : Clight.CType}
    (member : .declare .automatic surfaceType name none ∈ placement.scope)
    (named : clightContext.identifier name = some identifier)
    (typed : ToClight.ofType clightContext surfaceType = .ok clightType) :
    ToClight.findLocal? name placement.bodyInitialLoweringState.locals =
      some
        { sourceName := name, identifier := identifier, type := clightType,
          kind := .variable } :=
  placement.scopeResolves (completeType := surfaceType) member
    (by unfold ToClight.declarationType; split <;> simp_all [ToClight.ofType] <;> rfl) named

/-- **Every scoped declaration of a local resolves at a nested join.** For every nested join
placement, a local that the emitter names as an uninitialized declaration in the label's scope is
bound at the start of the join body to the checked binding that a lexical entry carries for it at
any state whose bindings agree with the context's identifiers. -/
theorem scopedResolves (placement : NestedJoinPlacement emitted target) {fvarId : FVarId}
    {sourceName : String} {surfaceType : Surface.CType}
    (localEmission : directContext.local fvarId = .ok (.local sourceName surfaceType))
    (member : .declare .automatic surfaceType sourceName none ∈ placement.scope)
    {initialState : ToClight.State}
    (current : LocalBindingOrigin directContext clightContext initialState fvarId)
    (identifiersAgree : initialState.SourceIdentifiersAgree clightContext) :
    ToClight.findLocal? current.sourceName placement.bodyInitialLoweringState.locals =
      some current.binding := by
  injection Except.ok.inj (localEmission.symm.trans current.localEmission) with
    sourceName_eq type_eq
  subst sourceName_eq type_eq
  have binding_eq :
      ({ sourceName := current.sourceName, identifier := current.binding.identifier,
         type := current.binding.type, kind := .variable } : ToClight.LocalBinding) =
        current.binding := by
    rw [← ToClight.findLocal?_sourceName_eq current.bindingLookup, ← current.variableKind]
  rw [← binding_eq]
  exact placement.scopeResolves_eq member (identifiersAgree current.bindingLookup)
    current.typeTranslation

/-- **Every generated origin of a local resolves at a nested join.** For every nested join
placement, every local with a generated origin (a function parameter, an outer declaration, a
declaration of the code) is bound at the start of the join body to the checked binding that a
lexical entry carries for it at any state whose bindings agree with the context's identifiers. -/
theorem localResolves (placement : NestedJoinPlacement emitted target) {fvarId : FVarId}
    {initialState : ToClight.State}
    (origin : EmittedFunctionLocalOrigin directContext emitted fvarId)
    (current : LocalBindingOrigin directContext clightContext initialState fvarId)
    (identifiersAgree : initialState.SourceIdentifiersAgree clightContext) :
    ToClight.findLocal? current.sourceName placement.bodyInitialLoweringState.locals =
      some current.binding := by
  have named := identifiersAgree current.bindingLookup
  have binding_eq :
      ({ sourceName := current.sourceName, identifier := current.binding.identifier,
         type := current.binding.type, kind := .variable } : ToClight.LocalBinding) =
        current.binding := by
    rw [← ToClight.findLocal?_sourceName_eq current.bindingLookup, ← current.variableKind]
  rw [← binding_eq]
  cases origin with
  | parameter _ _ localEmission _ member name_eq type_eq =>
      injection Except.ok.inj (localEmission.symm.trans current.localEmission) with
        sourceName_eq type_eq'
      subst sourceName_eq type_eq'
      exact placement.keepsLocal _ _
        (ToClight.lowerStatements_preservesLocal clightContext emitted.surfaceOuterBefore
          emitted.parameterState emitted.clightOuterBefore emitted.bodyInitialLoweringState _ _
          emitted.outerBeforeLowering
          (ToClight.lowerParameters_member_resolves_eq emitted.parametersLowering member name_eq
            named (type_eq ▸ current.typeTranslation)))
  | outerDeclaration _ _ localEmission _ _ bindingType member typeTranslation declarationType =>
      injection Except.ok.inj (localEmission.symm.trans current.localEmission) with
        sourceName_eq type_eq
      subst sourceName_eq type_eq
      cases Except.ok.inj (typeTranslation.symm.trans current.typeTranslation)
      exact placement.keepsLocal _ _
        (ToClight.lowerStatements_declaration_member_resolves_eq emitted.outerBeforeLowering
          member declarationType named)
  | codeDeclaration _ _ localEmission _ declarationsEmission member =>
      rw [binding_eq]
      exact placement.scopedResolves localEmission
        (placement.rootScope _ declarationsEmission member) current identifiersAgree

/-- **A nested join placement is a resolved join placement.** When the labels of the function
body are distinct, the label of a nested join placement is a `ResolvedJoinPlacement` of the join
under every continuation, whose body continuation is the one its label search finds. -/
noncomputable def toResolvedJoin (placement : NestedJoinPlacement emitted target)
    (nodup : lowered.function.body.declaredLabels.Nodup)
    (jumpContinuation : ClightSemantics.Continuation model) :
    ResolvedJoinPlacement directContext clightContext target lowered placement.label
      jumpContinuation (placement.resolvedLabel nodup jumpContinuation).choose :=
  have resolved := (placement.resolvedLabel nodup jumpContinuation).choose_spec;
    { body := placement.body
      bodyInitialLoweringState := placement.bodyInitialLoweringState
      bodyFinalLoweringState := placement.bodyFinalLoweringState
      labelBodyStatements := placement.labelBodyStatements
      targetIdentifier := placement.targetIdentifier
      bodyLowering := placement.bodyLowering
      nested := placement.nested
      placement := resolved
      callContinuation_eq :=
        (ClightSemantics.findLabel_callContinuation resolved.lookup).trans
          (ClightSemantics.Continuation.callContinuation_callContinuation _)
      bodyInitialSourceIdentifiersAgree :=
        placement.sourceIdentifiersAgree emitted.sourceIdentifiersAgree
      finalVariableMember := placement.finalVariableMember
      finalStringEntryMember := placement.finalStringEntryMember }

/-- **Every generated local of a join parameter is a variable of the function.** For every
nested join placement, the checked binding that a generated local certificate gives a parameter
of the join, at a state whose bindings agree with the context's identifiers, occurs as its
identifier and type in the variables of the lowered function. -/
theorem parameterLocalMember (placement : NestedJoinPlacement emitted target)
    {basicInitialLoweringState : ToClight.State} {parameter : Param .impure}
    (parameterMember : parameter ∈ target.params.toList) {destinationName : String}
    {destinationSurfaceType : Surface.CType}
    (parameterEmission :
      Direct.parameterExpression parameter = .ok (.local destinationName destinationSurfaceType))
    (generatedLocal :
      GeneratedLocalBindingCertificate clightContext basicInitialLoweringState
        destinationSurfaceType destinationName)
    (loweringIdentifiers : basicInitialLoweringState.SourceIdentifiersAgree clightContext) :
    (generatedLocal.binding.identifier, generatedLocal.binding.type) ∈
      lowered.function.variables := by
  obtain ⟨surfaceType, typeEmission, declarationMember⟩ :=
    placement.parameterDeclaration parameterMember
  have name_eq := Direct.parameterExpression_name parameterEmission
  have type_eq : destinationSurfaceType = surfaceType :=
    Except.ok.inj ((Direct.parameterExpression_type parameterEmission).symm.trans typeEmission)
  subst name_eq type_eq
  exact placement.scopeVariable declarationMember (loweringIdentifiers generatedLocal.resolves)
    generatedLocal.typeTranslation

/-- The origin of a local at a nested join with label scope `scope` in `emitted`: an emitted
origin (a function parameter, an outer declaration, a declaration of the code) or an uninitialized
declaration in `scope`, such as a declaration of an enclosing block or a parameter of the join. -/
inductive _root_.CertiLean.EmitC.Simulation.ScopedLocalOrigin
    (emitted : EmittedFunctionStartPlacement directContext code clightContext lowered continuation)
    (scope : List Surface.Statement) (fvarId : FVarId) : Type
  | emitted (origin : EmittedFunctionLocalOrigin directContext emitted fvarId)
  | scopeDeclaration {sourceName : String} {surfaceType : Surface.CType}
      (localEmission : directContext.local fvarId = .ok (.local sourceName surfaceType))
      (member : .declare .automatic surfaceType sourceName none ∈ scope)

/-- An origin in a scope is an origin in every larger scope. -/
def _root_.CertiLean.EmitC.Simulation.ScopedLocalOrigin.widen
    {scope wider : List Surface.Statement} {fvarId : FVarId}
    (origin : ScopedLocalOrigin emitted scope fvarId) (subset : scope ⊆ wider) :
    ScopedLocalOrigin emitted wider fvarId :=
  match origin with
  | .emitted origin => .emitted origin
  | .scopeDeclaration localEmission member => .scopeDeclaration localEmission (subset member)

/-- **Every local with an origin resolves at a nested join.** For every nested join placement,
every local with an origin in its scope is bound at the start of the join body to the checked
binding that a lexical entry carries for it at any state whose bindings agree with the context's
identifiers. -/
theorem _root_.CertiLean.EmitC.Simulation.ScopedLocalOrigin.resolves
    {placement : NestedJoinPlacement emitted target} {fvarId : FVarId}
    (origin : ScopedLocalOrigin emitted placement.scope fvarId) {initialState : ToClight.State}
    (current : LocalBindingOrigin directContext clightContext initialState fvarId)
    (identifiersAgree : initialState.SourceIdentifiersAgree clightContext) :
    ToClight.findLocal? current.sourceName placement.bodyInitialLoweringState.locals =
      some current.binding := by
  cases origin with
  | emitted origin => exact placement.localResolves origin current identifiersAgree
  | scopeDeclaration localEmission member =>
      exact placement.scopedResolves localEmission member current identifiersAgree

/-- Relocate the checked bindings of every local of a lexical history whose locals have origins
at a nested join to the start of the join body; each relocation keeps the binding. -/
noncomputable def relocateBindings (placement : NestedJoinPlacement emitted target)
    {globals : GlobalInfo} {limits : RuntimeLimits} {scope : Scope} {lexicalJoins : JoinEnv}
    {history : JoinHistory globals limits scope lexicalJoins} {initialState : ToClight.State}
    (origins : VariableHistory (ScopedLocalOrigin emitted placement.scope) history)
    (identifiersAgree : initialState.SourceIdentifiersAgree clightContext)
    (current : LocalBindingHistory directContext clightContext initialState history) :
    LocalBindingRelocationHistory directContext clightContext initialState
      placement.bodyInitialLoweringState history :=
  origins.mapWithLookup (fun inScope => Classical.choice (current.get inScope))
    (fun _ origin currentOrigin =>
      { initialOrigin := currentOrigin
        finalOrigin := currentOrigin.relocate (origin.resolves currentOrigin identifiersAgree)
        binding_eq := rfl })

end NestedJoinPlacement

end CertiLean.EmitC.Simulation
