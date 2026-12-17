/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Jump.Spine
import CertiLean.Simulation.Lexical.Enclosed

/-!
# The structural setup of a jump to a join in an enclosed block

A jump's structural setup (`AllocationJumpStructuralSetup`) needs the label of its join anywhere
in the function, one lowering of the join body, and the relocation of every lexical local, every
parameter of a captured join and every current function parameter to the start of the join body.
A `NestedJoinPlacement` gives all of them:

* `ScopedJoinParameterOrigins`: origins in a list of statements of the parameters of the joins
  visible in a lexical prefix;
* `LexicalJoinParameterLocals.relocateAtNestedJoin`: the generated locals of those parameters
  resolve at the start of the join body;
* `NestedJoinPlacement.currentFunctionParameterLocals`: so do the generated locals of the current
  function's parameters;
* `AllocationJumpStructuralSetup.ofNestedJoin`: the structural setup of a jump, at every lowering
  state, to a join with a nested placement in the emitted function of a declaration of a
  certified function section, when the labels of the function body are distinct;
* `EmittedFunctionNestedJoinOrigins emitted root`: every join that the lexical history at a point
  of the spine at `root` declares has a nested placement at which the locals of its captured
  history, its parameters and the parameters of the joins visible at it have origins;
* `EmittedFunctionNestedJoinOrigins.ofCertifiedPresent`: these origins hold for every certified
  function whose entry is not boxed, at a root whose parameters are its parameters that are not
  void, wherever its body declares its joins; `ofCertified` is the case where none is void;
* `JumpStructuralEnvironment.ofNestedJoinOrigins`: the structural jump environment of the
  generated function at `root` from these origins;
* `JumpStructuralEnvironment.ofCertifiedPresent`: the structural jump environment of every
  certified function with a non-boxed entry, at a root whose parameters are its parameters that
  are not void, wherever its body declares its joins; `ofCertified` is the case where none is void;
* `JoinedCallee.jumpStructural`: that environment at the root of a callee's parameters and body;
* `JoinedCallee.returning_of_headCheckAt`, `returning_of_checkAt` and `returning_of_check`: the
  call of a callee whose checked body declares join points returns with continuation `stop`.

All results hold for every emitted function and every join.
-/

namespace CertiLean.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.SemanticBridge

variable {model : ClightSemantics.Model} {directContext : Direct.Context} {code : Code .impure}
  {clightContext : ToClight.Context} {lowered : ToClight.LoweredFunction}
  {continuation : ClightSemantics.Continuation model}
  {emitted : EmittedFunctionStartPlacement directContext code clightContext lowered continuation}
  {target : FunDecl .impure}

/-- Origins in the statements `labelScope` of the parameters of the joins visible in `scope`
with lexical join environment `joins`. -/
def ScopedJoinParameterOrigins
    (emitted : EmittedFunctionStartPlacement directContext code clightContext lowered continuation)
    (labelScope : List Surface.Statement) (scope : Scope) (joins : JoinEnv) : Type :=
  ∀ {fvarId : FVarId} {arity : Nat} {declaration : FunDecl .impure},
    scope.joins fvarId arity → joins fvarId = some declaration →
      ∀ parameter ∈ declaration.params.toList,
        ScopedLocalOrigin emitted labelScope parameter.fvarId

/-- **The parameters of the visible joins resolve at a nested join.** For every nested join
placement, the generated local of every parameter of a join visible in a lexical prefix, at a
state whose bindings agree with the context's identifiers, resolves to the same binding at the
start of the join body, when every such parameter has an origin at the placement. -/
theorem LexicalJoinParameterLocals.relocateAtNestedJoin
    {placement : NestedJoinPlacement emitted target}
    {initialState : ToClight.State} {scope : Scope} {joins : JoinEnv}
    (locals : LexicalJoinParameterLocals clightContext initialState scope joins)
    (identifiersAgree : initialState.SourceIdentifiersAgree clightContext)
    (origins : ScopedJoinParameterOrigins emitted placement.scope scope joins)
    (readiness : LexicalJoinReadiness model clightContext directContext scope joins) :
    LexicalJoinParameterLocals clightContext placement.bodyInitialLoweringState scope joins where
  parameters := by
    intro fvarId arity declaration inScope found parameter parameterMember
    let current := Classical.choice <| locals.parameters inScope found parameter parameterMember
    let currentOrigin :=
      current.toLocalBindingOrigin ((readiness.parameters inScope found).parameter parameterMember)
    exact ⟨{
      destinationName := current.destinationName
      destinationSurfaceType := current.destinationSurfaceType
      generatedLocal :=
        GeneratedLocalBindingCertificate.ofResolution current.generatedLocal.binding
          current.generatedLocal.typeTranslation current.generatedLocal.kind
          ((origins inScope found parameter parameterMember).resolves currentOrigin
            identifiersAgree)
      parameterEmission := current.parameterEmission }⟩

/-- **The current function parameters resolve at a nested join.** For every nested join placement
of an emitted function, the generated locals of the function's non-void parameters at the start
of the emitted body resolve to the same bindings at the start of the join body. -/
theorem NestedJoinPlacement.currentFunctionParameterLocals
    (placement : NestedJoinPlacement emitted target) {baseContext : Direct.Context}
    {declaration : Decl .impure} {info : Direct.FunctionInfo}
    (emission :
      RuntimeRefinement.FunctionEmission directContext baseContext declaration
        emitted.definition info code)
    (parametersReady :
      NameReadiness.JoinParametersResolverReady directContext declaration.params.toList)
    (boxedParametersReady : NameReadiness.BoxedEntryParametersReady baseContext declaration) :
    FunctionParameterLocalBoundary directContext clightContext lowered.function
      placement.bodyInitialLoweringState
      (directContext.currentParameters.toList.filter fun parameter => !parameter.type.isVoid) :=
  FunctionParameterLocalBoundary.rebaseLoweringState
    (fun {_name _binding} resolved => placement.keepsLocal _name _binding resolved)
    (EmittedFunctionStartPlacement.currentFunctionParameterLocals emitted emission
      parametersReady boxedParametersReady)

end CertiLean.EmitC.Simulation

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

namespace AllocationJumpStructuralSetup

/-- **A jump to a nested join has a structural setup.** The structural setup of a jump, at every
lowering state, to the join `target` with the nested placement `placement` in `emitted`, the
emitted function of a declaration of a certified function section, with lexical history
`captureHistory` at the join declaration, when the labels of the function body are distinct.
`origins` gives the origins at the placement of the locals of `captureHistory` and of `target`'s
parameters, and `joinOrigins` those of the parameters of the captured joins. -/
noncomputable def ofNestedJoin {model : ClightSemantics.Model}
    {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary} {output : String}
    (certificate :
      Pipeline.FunctionSectionCertificate resolved runtime LP64ClightContext.context output)
    {directContext : Direct.Context} {code : Code .impure} {lowered : ToClight.LoweredFunction}
    {functionContinuation : ClightSemantics.Continuation model}
    {emitted :
      EmittedFunctionStartPlacement directContext code LP64ClightContext.context lowered
        functionContinuation}
    {declaration : Decl .impure}
    (member : EmittedFunctionSectionMember resolved runtime declaration emitted)
    {target : FunDecl .impure} (placement : NestedJoinPlacement emitted target)
    (nodup : lowered.function.body.declaredLabels.Nodup)
    {fvarId : FVarId} {initialLoweringState : ToClight.State}
    {continuation : ClightSemantics.Continuation model} {globals : GlobalInfo}
    {limits : RuntimeLimits} {captureScope : Scope} {captureJoins : JoinEnv}
    {captureHistory : JoinHistory globals limits captureScope captureJoins}
    (origins :
      VariableHistory (ScopedLocalOrigin emitted placement.scope)
        (captureHistory.addParams target.params.toList))
    (joinOrigins : ScopedJoinParameterOrigins emitted placement.scope captureScope captureJoins) :
    AllocationJumpStructuralSetup directContext lowered (fvarId := fvarId) (declaration := target)
      initialLoweringState continuation captureHistory where
  label := placement.label
  bodyContinuation := (placement.resolvedLabel nodup continuation).choose
  joinPlacement := placement.toResolvedJoin nodup continuation
  parameterLocalMember := fun {_ _} parameterMember {_ _} parameterEmission generatedLocal
      loweringIdentifiers =>
    placement.parameterLocalMember parameterMember parameterEmission generatedLocal
      loweringIdentifiers
  bodyLowering :=
    Classical.choice <|
      SingletonEmittedCodeLowering.ofLowering placement.bodyEmission placement.bodyLowering
  relocateLocalOrigins := fun identifiersAgree bindings =>
    placement.relocateBindings origins identifiersAgree bindings
  relocateJoinLocals := fun identifiersAgree readiness locals =>
    locals.relocateAtNestedJoin identifiersAgree joinOrigins readiness
  currentParameterLocals :=
    placement.currentFunctionParameterLocals
      ⟨member.context_eq, member.requireFunction_eq, member.active, member.value_eq,
        member.emission⟩
      (by
        rw [member.context_eq]
        simpa [FunctionContext.forDeclaration] using
          certificate.functionParametersCNamesReady member.declarationMember)
      (certificate.boxedEntryParametersReady member.declarationMember)

end AllocationJumpStructuralSetup

/--
`EmittedFunctionNestedJoinOrigins emitted root`: every join `declaration` that the lexical history
`history` at a point `current` of the spine at `root` declares, with the captured history
`capture`, has a nested placement in `emitted` (`NestedJoinPlacement`) at which the locals of
`capture` and the parameters of `declaration` have origins in its scope (`ScopedLocalOrigin`), and
so do the parameters of the joins visible in the scope and join environment of `capture`.
-/
structure EmittedFunctionNestedJoinOrigins {model : ClightSemantics.Model}
    {directContext : Direct.Context} {code : Code .impure} {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    (emitted :
      EmittedFunctionStartPlacement directContext code LP64ClightContext.context lowered
        continuation)
    (root : LexicalRoot) : Prop where
  /-- The nested placement and the origins of every join declared along the spine. -/
  declares :
    ∀ {globals : GlobalInfo} {limits : RuntimeLimits} {scope : Scope} {joins : JoinEnv}
      {history : JoinHistory globals limits scope joins} {current : Code .impure}
      {capture : Σ scope joins, JoinHistory globals limits scope joins}
      {declaration : FunDecl .impure},
      LexicalSpine (some root) history current →
        history.Declares capture declaration →
          ∃ placement : NestedJoinPlacement emitted declaration,
            Nonempty
                (VariableHistory (ScopedLocalOrigin emitted placement.scope)
                  (capture.2.2.addParams declaration.params.toList)) ∧
              Nonempty (ScopedJoinParameterOrigins emitted placement.scope capture.1 capture.2.1)

/--
**The nested join origins of a certified function, at its parameters that are not void.** For the
emitted function `emitted` of the declaration `declaration` of a certified function section
(`certificate`, `member`) whose entry is not boxed (`notBoxed`) and whose parameters that are not of
the void type are the parameters of the root (`parameters_eq`), every join declared along the
lexical spine at `root`, wherever the body declares it, has a nested placement with origins for the
locals of its captured history, its parameters and the parameters of the joins visible at it. Along
the spine, the current point is a point of the spine of an emitted block (`BlockPosition`) whose
statement is nested in the emitted body; the function parameters are C parameters
(`EmittedFunctionSectionMember.parameterOrigin`); the variables of the let declarations and the join
parameters before the point are declared in that block or in the blocks that enclose it; and all
these declarations are in the scope of the label of a join declared at the point
(`BlockPosition.joinLabel`, `EmittedFunctionStartPlacement.labelPlacement`) and of every block
nested in it (`BlockPosition.emission`).
-/
theorem EmittedFunctionNestedJoinOrigins.ofCertifiedPresent
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {output : String}
    (certificate :
      Pipeline.FunctionSectionCertificate resolved runtimeBoundary LP64ClightContext.context
        output)
    {model : ClightSemantics.Model} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction} {continuation : ClightSemantics.Continuation model}
    {root : LexicalRoot}
    {emitted :
      EmittedFunctionStartPlacement directContext root.body LP64ClightContext.context lowered
        continuation}
    {declaration : Decl .impure}
    (member : EmittedFunctionSectionMember resolved runtimeBoundary declaration emitted)
    (notBoxed :
      ¬((resolved.context runtimeBoundary).closureMaxArgs < declaration.params.size ∧
        member.info.boxedName = true))
    (parameters_eq :
      root.parameters = declaration.params.toList.filter fun parameter => !parameter.type.isVoid) :
    EmittedFunctionNestedJoinOrigins emitted root where
  declares := by
    intro globals limits _ _ _ _ _ _ spine declares
    have functionReady :
        NameReadiness.JoinParametersResolverReady directContext declaration.params.toList := by
      rw [member.context_eq]
      exact certificate.functionParametersCNamesReady member.declarationMember
    have codeReady : NameReadiness.CodeCNamesReady directContext root.body := by
      rw [member.context_eq]
      exact certificate.codeCNamesReady member.declarationMember member.value_eq
    have widenBy :
        ∀ {inner outer extra : List Surface.Statement}, inner ⊆ outer →
          inner ++ extra ⊆ outer ++ extra :=
      fun subset _ member =>
        (List.mem_append.mp member).elim (fun member => List.mem_append_left _ (subset member))
          (List.mem_append_right _)
    have joinParameterIn :
        ∀ {joinDeclaration : FunDecl .impure} {next : Code .impure}
          {pointDeclarations : List Surface.Statement},
          NameReadiness.CodeCNamesReady directContext (.jp joinDeclaration next) →
            Direct.declareVariables directContext (.jp joinDeclaration next) =
              .ok pointDeclarations →
              ∀ {parameter : Param .impure}, parameter ∈ joinDeclaration.params.toList →
                ∃ surfaceType, Direct.ofImpureType parameter.type = .ok surfaceType ∧
                  directContext.local parameter.fvarId =
                    .ok (.local (Direct.binderName parameter.binderName) surfaceType) ∧
                  .declare .automatic surfaceType (Direct.binderName parameter.binderName) none ∈
                    pointDeclarations := by
      intro _ next _ ready pointEmission parameter parameterMember
      cases ready with
      | joinPoint parametersReady _ _ =>
          obtain ⟨surfaceType, parameterEmission, localEmission⟩ :=
            parametersReady.parameter parameterMember
          have typeEmission := Direct.parameterExpression_type parameterEmission
          exact ⟨surfaceType, typeEmission, localEmission,
            DeclaredJoinOnSpine.declareVariables_mem (.head next) pointEmission parameterMember
              typeEmission⟩
    have invariant :
        ∀ {anchor : Option LexicalRoot} {scope : Scope} {joins : JoinEnv}
          {history : JoinHistory globals limits scope joins} {code : Code .impure},
          LexicalSpine anchor history code → anchor = some root →
            (∀ {capture : Σ scope joins, JoinHistory globals limits scope joins}
                {declared : FunDecl .impure},
                history.Declares capture declared →
                  ∃ placement : NestedJoinPlacement emitted declared,
                    Nonempty
                        (VariableHistory (ScopedLocalOrigin emitted placement.scope)
                          (capture.2.2.addParams declared.params.toList)) ∧
                      Nonempty
                        (ScopedJoinParameterOrigins emitted placement.scope capture.1
                          capture.2.1)) ∧
              ((∃ block declarations statements blockScope,
                  Direct.emitCode directContext block =
                      .ok (.codeBlock (declarations ++ statements)) ∧
                    Direct.declareVariables directContext block = .ok declarations ∧
                    SurfaceNested emitted.body (.codeBlock (declarations ++ statements))
                      blockScope ∧
                    BlockPosition directContext block block code ∧
                    (∀ rootDeclarations,
                      Direct.declareVariables directContext root.body = .ok rootDeclarations →
                        rootDeclarations ⊆ declarations ++ blockScope) ∧
                    (∃ pointDeclarations,
                      Direct.declareVariables directContext code = .ok pointDeclarations ∧
                        pointDeclarations ⊆ declarations) ∧
                    NameReadiness.CodeCNamesReady directContext code ∧
                    Nonempty
                      (VariableHistory (ScopedLocalOrigin emitted (declarations ++ blockScope))
                        history) ∧
                    ∀ {capture : Σ scope joins, JoinHistory globals limits scope joins}
                      {declared : FunDecl .impure}, history.Declares capture declared →
                        ∀ parameter ∈ declared.params.toList,
                          Nonempty
                            (ScopedLocalOrigin emitted (declarations ++ blockScope)
                              parameter.fvarId)) ∨
                CodeJoinFree code) := by
      intro anchor scope joins history code spine
      induction spine with
      | unanchored =>
          intro anchor_eq
          cases anchor_eq
      | root _ =>
          intro anchor_eq
          cases anchor_eq
          obtain ⟨declarations, statements, blockScope, declarationsEmission, nested, blockEmission,
            rootIn, -⟩ :=
            (BlockPosition.root :
                BlockPosition directContext root.body root.body root.body).emission
              emitted.bodyEmission
          have functionData :
              Nonempty
                (ParameterVariableData (ScopedLocalOrigin emitted (declarations ++ blockScope))
                  root.parameters) := by
            refine ParameterVariableData.nonempty fun parameter parameterMember => ?_
            rw [parameters_eq, List.mem_filter] at parameterMember
            obtain ⟨origin⟩ := member.parameterOrigin notBoxed parameterMember.1
              (by simpa using parameterMember.2) (functionReady.parameter parameterMember.1)
            exact ⟨.emitted origin⟩
          exact ⟨fun declares => False.elim (JoinHistory.not_declares_empty_addParams _ declares),
            Or.inl ⟨root.body, declarations, statements, blockScope, blockEmission,
              declarationsEmission, nested, .root, rootIn,
              ⟨declarations, declarationsEmission, fun _ member => member⟩, codeReady,
              ⟨VariableHistory.empty.addParams (Classical.choice functionData)⟩,
              fun declares => False.elim (JoinHistory.not_declares_empty_addParams _ declares)⟩⟩
      | @letNext _ _ _ _ letDeclaration next _ ih =>
          intro anchor_eq
          obtain ⟨declaresIn, located⟩ := ih anchor_eq
          refine ⟨fun declares => declaresIn declares, ?_⟩
          rcases located with ⟨block, declarations, statements, blockScope, blockEmission,
            declarationsEmission, nested, position, rootIn,
            ⟨pointDeclarations, pointEmission, pointIn⟩, ready, ⟨variables⟩, joinData⟩ | joinFree
          · by_cases tail : Direct.isTailCall directContext (.let letDeclaration next) = true
            · exact Or.inr (CodeJoinFree.of_isTailCall tail)
            · cases ready with
              | letDecl resolverReady nextReady =>
                  obtain ⟨letType, rest, letTypeEmission, restEmission, rfl⟩ :=
                    declareVariables_let_inversion tail pointEmission
                  obtain ⟨surfaceType, typeEmission, localEmission⟩ := resolverReady
                  rw [letTypeEmission] at typeEmission
                  cases typeEmission
                  exact Or.inl ⟨block, declarations, statements, blockScope, blockEmission,
                    declarationsEmission, nested, .letNext position tail, rootIn,
                    ⟨rest, restEmission, fun _ member => pointIn (List.mem_cons_of_mem _ member)⟩,
                    nextReady,
                    ⟨variables.addVariable _
                      (.scopeDeclaration localEmission
                        (List.mem_append_left _ (pointIn (List.mem_cons_self ..))))⟩,
                    fun declares => joinData declares⟩
          · cases joinFree with
            | letDecl joinFree => exact Or.inr joinFree
      | @joinPointNext _ _ _ history joinDeclaration next bodyReady fresh _ ih =>
          intro anchor_eq
          obtain ⟨declaresIn, located⟩ := ih anchor_eq
          rcases located with ⟨block, declarations, statements, blockScope, blockEmission,
            declarationsEmission, nested, position, rootIn,
            ⟨pointDeclarations, pointEmission, pointIn⟩, ready, ⟨variables⟩, joinData⟩ | joinFree
          · have parameterIn := @joinParameterIn _ _ _ ready pointEmission
            cases ready with
            | joinPoint _ _ nextReady =>
                obtain ⟨body, _, _, bodyEmission, -, labelNested, blockIn⟩ :=
                  position.joinLabel blockEmission
                have widen := widenBy (extra := blockScope) (blockIn _ declarationsEmission)
                obtain ⟨placement, placement_eq⟩ :=
                  emitted.labelPlacement bodyEmission (nested.trans labelNested)
                    (fun _ rootEmission _ member => widen (rootIn _ rootEmission member))
                    (fun parameterMember => by
                      obtain ⟨surfaceType, typeEmission, -, declared⟩ :=
                        parameterIn parameterMember
                      exact ⟨surfaceType, typeEmission,
                        widen (List.mem_append_left _ (pointIn declared))⟩)
                have parameterData :
                    Nonempty
                      (ParameterVariableData (ScopedLocalOrigin emitted placement.scope)
                        joinDeclaration.params.toList) :=
                  ParameterVariableData.nonempty fun parameter parameterMember => by
                    obtain ⟨surfaceType, -, localEmission, declared⟩ := parameterIn parameterMember
                    rw [placement_eq]
                    exact ⟨.scopeDeclaration localEmission
                      (widen (List.mem_append_left _ (pointIn declared)))⟩
                refine ⟨?_, Or.inl ⟨block, declarations, statements, blockScope, blockEmission,
                  declarationsEmission, nested, .joinNext position, rootIn, ?_, nextReady,
                  ⟨variables.addJoin _ bodyReady fresh⟩, ?_⟩⟩
                · intro capture declared declares
                  rcases declares with ⟨rfl, rfl⟩ | declares
                  · refine ⟨placement, ⟨?_⟩, ⟨?_⟩⟩
                    · rw [placement_eq] at parameterData ⊢
                      exact (variables.map fun _ origin => origin.widen widen).addParams
                        (Classical.choice parameterData)
                    · rw [placement_eq]
                      exact fun _ found parameter parameterMember =>
                        (Classical.choice
                          (joinData (JoinHistory.declares_of_lookup history found).choose_spec
                            parameter parameterMember)).widen widen
                  · exact declaresIn declares
                · obtain ⟨rest, restEmission, restIn⟩ := declareVariables_jp_inversion pointEmission
                  exact ⟨rest, restEmission, fun _ member => pointIn (restIn _ member)⟩
                · intro capture declared declares parameter parameterMember
                  rcases declares with ⟨rfl, rfl⟩ | declares
                  · obtain ⟨_, -, localEmission, declared⟩ := parameterIn parameterMember
                    exact ⟨.scopeDeclaration localEmission
                      (List.mem_append_left _ (pointIn declared))⟩
                  · exact joinData declares parameter parameterMember
          · cases joinFree
      | @joinPointBody _ _ _ history joinDeclaration next _ ih =>
          intro anchor_eq
          obtain ⟨declaresIn, located⟩ := ih anchor_eq
          refine ⟨fun declares => declaresIn (JoinHistory.declares_addParams _ _ declares), ?_⟩
          rcases located with ⟨block, declarations, statements, blockScope, blockEmission,
            declarationsEmission, nested, position, rootIn,
            ⟨pointDeclarations, pointEmission, pointIn⟩, ready, ⟨variables⟩, joinData⟩ | joinFree
          · have parameterIn := @joinParameterIn _ _ _ ready pointEmission
            cases ready with
            | joinPoint _ bodyNamesReady _ =>
                obtain ⟨innerDeclarations, innerStatements, innerScope, innerEmission, innerNested,
                  innerBlockEmission, blockIn, -⟩ :=
                  (BlockPosition.joinBody position).emission blockEmission
                have widen :
                    declarations ++ blockScope ⊆
                      innerDeclarations ++ (innerScope ++ blockScope) := by
                  simpa only [List.append_assoc] using
                    widenBy (extra := blockScope) (blockIn _ declarationsEmission)
                have parameterData :
                    Nonempty
                      (ParameterVariableData
                        (ScopedLocalOrigin emitted
                          (innerDeclarations ++ (innerScope ++ blockScope)))
                        joinDeclaration.params.toList) :=
                  ParameterVariableData.nonempty fun parameter parameterMember => by
                    obtain ⟨_, -, localEmission, declared⟩ := parameterIn parameterMember
                    exact ⟨.scopeDeclaration localEmission
                      (widen (List.mem_append_left _ (pointIn declared)))⟩
                exact Or.inl ⟨joinDeclaration.value, innerDeclarations, innerStatements,
                  innerScope ++ blockScope, innerBlockEmission, innerEmission,
                  nested.trans innerNested, .root,
                  fun _ rootEmission _ member => widen (rootIn _ rootEmission member),
                  ⟨innerDeclarations, innerEmission, fun _ member => member⟩, bodyNamesReady,
                  ⟨(variables.map fun _ origin => origin.widen widen).addParams
                    (Classical.choice parameterData)⟩,
                  fun declares parameter parameterMember =>
                    (joinData (JoinHistory.declares_addParams _ _ declares) parameter
                      parameterMember).elim fun origin => ⟨origin.widen widen⟩⟩
          · cases joinFree
      | casesSelected _ selection ih =>
          intro anchor_eq
          obtain ⟨declaresIn, located⟩ := ih anchor_eq
          refine ⟨fun declares => declaresIn declares, ?_⟩
          rcases located with ⟨block, declarations, statements, blockScope, blockEmission,
            declarationsEmission, nested, position, rootIn, -, ready, ⟨variables⟩,
            joinData⟩ | joinFree
          · obtain ⟨alt, altMember, rfl⟩ := selectAlt?_mem selection
            cases ready with
            | cases alternatives =>
                obtain ⟨innerDeclarations, innerStatements, innerScope, innerEmission, innerNested,
                  innerBlockEmission, blockIn, -⟩ :=
                  (BlockPosition.alternative position altMember).emission blockEmission
                have widen :
                    declarations ++ blockScope ⊆
                      innerDeclarations ++ (innerScope ++ blockScope) := by
                  simpa only [List.append_assoc] using
                    widenBy (extra := blockScope) (blockIn _ declarationsEmission)
                have altReady : NameReadiness.CodeCNamesReady directContext alt.getCode := by
                  rcases alternatives alt altMember with ⟨altReady⟩ | ⟨altReady⟩ <;> exact altReady
                exact Or.inl ⟨alt.getCode, innerDeclarations, innerStatements,
                  innerScope ++ blockScope, innerBlockEmission, innerEmission,
                  nested.trans innerNested, .root,
                  fun _ rootEmission _ member => widen (rootIn _ rootEmission member),
                  ⟨innerDeclarations, innerEmission, fun _ member => member⟩, altReady,
                  ⟨variables.map fun _ origin => origin.widen widen⟩,
                  fun declares parameter parameterMember =>
                    (joinData declares parameter parameterMember).elim fun origin =>
                      ⟨origin.widen widen⟩⟩
          · exact Or.inr (joinFree.selected selection)
      | objectSetNext _ ih | usizeSetNext _ ih | scalarSetNext _ ih | setTagNext _ ih
      | incrementNext _ ih | decrementNext _ ih | deleteNext _ ih =>
          intro anchor_eq
          obtain ⟨declaresIn, located⟩ := ih anchor_eq
          refine ⟨fun declares => declaresIn declares, ?_⟩
          rcases located with ⟨block, declarations, statements, blockScope, blockEmission,
            declarationsEmission, nested, position, rootIn,
            ⟨pointDeclarations, pointEmission, pointIn⟩, ready, variables, joinData⟩ | joinFree
          · simp only [Direct.declareVariables] at pointEmission
            cases ready
            rename_i nextReady
            refine Or.inl ⟨block, declarations, statements, blockScope, blockEmission,
              declarationsEmission, nested, ?_, rootIn, ⟨pointDeclarations, pointEmission, pointIn⟩,
              nextReady, variables, joinData⟩
            first
              | exact .objectSetNext position
              | exact .usizeSetNext position
              | exact .scalarSetNext position
              | exact .setTagNext position
              | exact .incrementNext position
              | exact .decrementNext position
              | exact .deleteNext position
          · cases joinFree
            rename_i joinFree
            exact Or.inr joinFree
    exact (invariant spine rfl).1 declares

/--
**The nested join origins of a certified function whose parameters are not void.** For the emitted
function `emitted` of the declaration `declaration` of a certified function section (`certificate`,
`member`) whose entry is not boxed (`notBoxed`) and whose parameters are the parameters of the root
(`parameters_eq`) with non-void types (`nonvoid`): `ofCertifiedPresent`, as the parameters that are
not void are then all of them.
-/
theorem EmittedFunctionNestedJoinOrigins.ofCertified
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {output : String}
    (certificate :
      Pipeline.FunctionSectionCertificate resolved runtimeBoundary LP64ClightContext.context
        output)
    {model : ClightSemantics.Model} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction} {continuation : ClightSemantics.Continuation model}
    {root : LexicalRoot}
    {emitted :
      EmittedFunctionStartPlacement directContext root.body LP64ClightContext.context lowered
        continuation}
    {declaration : Decl .impure}
    (member : EmittedFunctionSectionMember resolved runtimeBoundary declaration emitted)
    (notBoxed :
      ¬((resolved.context runtimeBoundary).closureMaxArgs < declaration.params.size ∧
        member.info.boxedName = true))
    (parameters_eq : root.parameters = declaration.params.toList)
    (nonvoid : ∀ parameter ∈ declaration.params.toList, parameter.type.isVoid = false) :
    EmittedFunctionNestedJoinOrigins emitted root :=
  ofCertifiedPresent certificate member notBoxed
    (parameters_eq.trans (filter_nonvoid_of_nonvoid nonvoid).symm)

namespace JumpStructuralEnvironment

/--
**The structural jump environment of a generated function from the origins of its nested
joins.** For the emitted function `emitted` of the declaration `declaration` of a certified
function section (`certificate`, `member`) whose body has distinct labels, and whose joins
declared along the spine at `root` have nested origins (`origins`), every jump selected at a
lexical entry anchored at `root` has its structural setup, from
`AllocationJumpStructuralSetup.ofNestedJoin`.
-/
theorem ofNestedJoinOrigins {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary} {output : String}
    (certificate :
      Pipeline.FunctionSectionCertificate resolved runtimeBoundary LP64ClightContext.context
        output)
    {directContext : Direct.Context} {code : Code .impure} {lowered : ToClight.LoweredFunction}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {emitted :
      EmittedFunctionStartPlacement directContext code LP64ClightContext.context lowered
        functionContinuation}
    {declaration : Decl .impure}
    (member : EmittedFunctionSectionMember resolved runtimeBoundary declaration emitted)
    (nodup : lowered.function.body.declaredLabels.Nodup) {root : LexicalRoot}
    (origins : EmittedFunctionNestedJoinOrigins emitted root) :
    JumpStructuralEnvironment program runtime projectionIds directContext lowered
      functionContinuation (some root) where
  setup := by
    intro initialLoweringState executionContinuation _ _ _ _ _ _ fvarId _ target _ _ _
      lexicalEntry selected
    obtain ⟨placement, ⟨captureOrigins⟩, ⟨joinOrigins⟩⟩ :=
      origins.declares lexicalEntry.spine selected.declared
    exact
      ⟨AllocationJumpStructuralSetup.ofNestedJoin certificate member placement nodup
        captureOrigins joinOrigins⟩

/--
**The structural jump environment of every certified function, wherever its body declares its
joins.** For the emitted function `emitted` of the declaration `declaration` of a certified
function section (`certificate`, `member`) whose entry is not boxed and whose parameters that are
not void are the parameters of `root`, every jump selected at a lexical entry anchored
at `root` has its structural setup: the labels of the body are distinct
(`SingletonEmittedCodeLowering.rootRegion`) and the joins have nested origins
(`EmittedFunctionNestedJoinOrigins.ofCertifiedPresent`).
-/
theorem ofCertifiedPresent {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary} {output : String}
    (certificate :
      Pipeline.FunctionSectionCertificate resolved runtimeBoundary LP64ClightContext.context
        output)
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {root : LexicalRoot}
    {emitted :
      EmittedFunctionStartPlacement directContext root.body LP64ClightContext.context lowered
        functionContinuation}
    {declaration : Decl .impure}
    (member : EmittedFunctionSectionMember resolved runtimeBoundary declaration emitted)
    (notBoxed :
      ¬((resolved.context runtimeBoundary).closureMaxArgs < declaration.params.size ∧
        member.info.boxedName = true))
    (parameters_eq :
      root.parameters = declaration.params.toList.filter fun parameter => !parameter.type.isVoid) :
    JumpStructuralEnvironment program runtime projectionIds directContext lowered
      functionContinuation (some root) := by
  have labelsUnique :
      GeneratedLabelReadiness.Code.GeneratedLabelsUnique directContext root.body := by
    rw [member.context_eq]
    exact certificate.codeGeneratedLabelsUnique member.declarationMember member.value_eq
  obtain ⟨singleton⟩ :=
    SingletonEmittedCodeLowering.ofLowering emitted.bodyEmission emitted.bodyLowering
  exact ofNestedJoinOrigins certificate member
    (singleton.rootRegion emitted member.context_eq member.requireFunction_eq member.active
      member.value_eq member.emission labelsUnique
      LP64ClightContext.sourceIdentifiersInjective).functionLabelsNodup
    (EmittedFunctionNestedJoinOrigins.ofCertifiedPresent certificate member notBoxed
      parameters_eq)

/--
**The structural jump environment of every certified function whose parameters are not void,
wherever its body declares its joins.** For the emitted function `emitted` of the declaration
`declaration` of a certified function section (`certificate`, `member`) whose entry is not boxed,
whose parameters are the parameters of `root` and none of which is void: `ofCertifiedPresent`, as
the parameters that are not void are then all of them.
-/
theorem ofCertified {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary} {output : String}
    (certificate :
      Pipeline.FunctionSectionCertificate resolved runtimeBoundary LP64ClightContext.context
        output)
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {root : LexicalRoot}
    {emitted :
      EmittedFunctionStartPlacement directContext root.body LP64ClightContext.context lowered
        functionContinuation}
    {declaration : Decl .impure}
    (member : EmittedFunctionSectionMember resolved runtimeBoundary declaration emitted)
    (notBoxed :
      ¬((resolved.context runtimeBoundary).closureMaxArgs < declaration.params.size ∧
        member.info.boxedName = true))
    (parameters_eq : root.parameters = declaration.params.toList)
    (nonvoid : ∀ parameter ∈ declaration.params.toList, parameter.type.isVoid = false) :
    JumpStructuralEnvironment program runtime projectionIds directContext lowered
      functionContinuation (some root) :=
  ofCertifiedPresent certificate member notBoxed
    (parameters_eq.trans (filter_nonvoid_of_nonvoid nonvoid).symm)

end JumpStructuralEnvironment

/--
**The structural jump environment of a callee, wherever its body declares its joins.** For a
callee `callee` whose declaration is a member of a certified function section (`certificate`,
`member`) at the placement of the callee, whose entry is not boxed (`notBoxed`) and whose
parameters have non-void types (`nonvoid`), every jump selected at a lexical entry anchored at the
parameters and body of the callee has its structural setup: `JumpStructuralEnvironment.ofCertified`
at the root of the callee's parameters and body.
-/
theorem JoinedCallee.jumpStructural
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : JoinedCallee program runtime)
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {output : String}
    (certificate :
      Pipeline.FunctionSectionCertificate resolved runtimeBoundary LP64ClightContext.context
        output)
    (member :
      EmittedFunctionSectionMember resolved runtimeBoundary callee.declaration callee.placement)
    (notBoxed :
      ¬((resolved.context runtimeBoundary).closureMaxArgs < callee.declaration.params.size ∧
        member.info.boxedName = true))
    (nonvoid : ∀ parameter ∈ callee.declaration.params.toList, parameter.type.isVoid = false) :
    JumpStructuralEnvironment program runtime projectionIds callee.directContext callee.lowered
      .stop (some ⟨callee.declaration.params.toList, callee.code⟩) :=
  .ofCertified (root := ⟨callee.declaration.params.toList, callee.code⟩) certificate member
    notBoxed rfl nonvoid

section Checked

open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC.Clight1.ScalarBoxing
open CertiLean.EmitC.Clight1.ScalarBoxingExecution
open CertiLean.EmitC.RuntimeRefinement

/--
**The call of a callee whose checked body after a head declares join points, with continuation
`stop`, from one caller world.**

Let `callee` be a callee whose declaration is a member of a certified function section at the
placement of the callee (whose jumps have their structural setup at the root of its parameters
that are not void, the parameters of its C definition, by
`JumpStructuralEnvironment.ofCertifiedPresent`), `joins` a list of join declarations and `next` a
body such that `JoinBodyReady.check` accepts `joins.foldr .jp next` (the joins declared in order
before `next`) with no leaf and the extra `let` steps of `letCheck`, under the program environments
of erased `let`s and scalar literals and the box and `lean_unsigned_to_nat` headers of the program,
where `stepRecursive` simulates each such step at the framed roots of the callee that extend the
caller world `allocation`, at the blocks `kept` and the caller's memory `memory`. If `head` extends
every framed simulation of `next` under the join environment of `joins` at the root frame `⟨kept,
memory, _⟩` to a simulation of the body `callee.code` at the root frame `⟨reserved, memory, _⟩`
whose result relation is at the frame of `kept`, then the call of `callee.lowered.function` from
that world returns to `stop` as in `JoinedCallee.returning_keptAt`, in a memory that keeps the
`kept` blocks of `memory`, when the arguments that are not void are related to the C arguments. The
framed simulation of `next` is `JoinBodyReady.framedUnder_joinPoints` at the structural jump
environment at that root. At `joins := []`, `next := callee.code`, `kept := reserved` and the
identity `head` it is `JoinedCallee.returning_of_checkAt`; a head of once reads that write the slots
and cells of cold cells keeps the blocks of `reserved` outside them, and
`LocatedRecursiveWith.joinPoints` declares the joins before such a head.
-/
theorem JoinedCallee.returning_of_headCheckAt
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {functionDeclaration : Decl .impure}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {reserved kept : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value} {joins : List (FunDecl .impure)} {next : Code .impure}
    (callee : JoinedCallee program runtime)
    (sectionCertificate :
      Pipeline.FunctionSectionCertificate resolved runtimeBoundary LP64ClightContext.context
        output)
    (member :
      EmittedFunctionSectionMember resolved runtimeBoundary callee.declaration callee.placement)
    (notBoxed :
      ¬((resolved.context runtimeBoundary).closureMaxArgs < callee.declaration.params.size ∧
        member.info.boxedName = true))
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration callee.directContext callee.lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration callee.directContext)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {letCheck : LetDecl .impure → Bool} {letStep : LetDecl .impure → Prop}
    (letSound : ∀ declaration, letCheck declaration = true → letStep declaration)
    (stepRecursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
        ∀ ⦃declaration : LetDecl .impure⦄, letStep declaration →
        LetPreserves (fun _ => True) primitives declaration →
        ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
          ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
          ⦃clightTail : List Clight.Statement⦄,
          FramedLocatedRecursiveUnder (fun _ => True) program runtime primitives projectionIds
            callee.directContext callee.lowered .stop executionContinuation entryLocals
            rootAllocation kept memory callee.declaration.type env next clightTail
            (some ⟨(callee.declaration.params.toList.filter fun parameter =>
              !parameter.type.isVoid), callee.code⟩) →
          FramedLocatedRecursiveUnder (fun _ => True) program runtime primitives projectionIds
            callee.directContext callee.lowered .stop executionContinuation entryLocals
            rootAllocation kept memory callee.declaration.type env
            (.let declaration next) clightTail
            (some ⟨(callee.declaration.params.toList.filter fun parameter =>
              !parameter.type.isVoid), callee.code⟩))
    (checked :
      JoinBodyReady.check callee.directContext callee.declaration.type (fun _ => false)
        letCheck [] (joins.foldr .jp next) = true)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (head :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
        ∀ clightTail : List Clight.Statement,
          FramedLocatedRecursiveOn (fun _ => True) program runtime primitives projectionIds
            callee.directContext callee.lowered .stop .stop entryLocals rootAllocation kept
            memory callee.declaration.type (joins.foldl JoinEnv.insert JoinEnv.empty)
            (.returned result bodyState) next
            clightTail (some ⟨(callee.declaration.params.toList.filter fun parameter =>
              !parameter.type.isVoid), callee.code⟩) →
          LocatedRecursiveWith (some ⟨reserved, memory, callee.declaration.type⟩)
            (some fun _ => True) program runtime primitives projectionIds callee.directContext
            callee.lowered .stop .stop entryLocals rootAllocation JoinEnv.empty
            (.returned result bodyState)
            (RootFrame.resultRelation (some ⟨kept, memory, callee.declaration.type⟩)
              (ResultRelation program runtime primitives projectionIds
                (ClightSemantics.Continuation.stop).callContinuation entryLocals rootAllocation))
            callee.code clightTail (some ⟨(callee.declaration.params.toList.filter fun parameter =>
              !parameter.type.isVoid), callee.code⟩))
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (related :
      allocation.ArgumentsRelation (nonvoidEntries callee.declaration.params.toList arguments)
        argumentValues)
    (casted :
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues) :
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal callee.lowered.function) argumentValues .stop memory) traces
          (.returning resultValue .stop finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks kept finalMemory ∧
        AllocationStateRelation projectionIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result callee.declaration.type := by
  exact callee.returning_keptAt (invariant := some fun _ => True)
    (fun entryLocals _ rootAllocation extension clightTail =>
      head entryLocals rootAllocation extension clightTail
        ((JoinBodyReady.check_sound (primitives := primitives) (leaf := fun _ => False)
            (fun _ rejected => absurd rejected Bool.false_ne_true) letSound [] _
            checked).framedUnder_joinPoints argumentsEnvironment header literalHeader
          (JumpStructuralEnvironment.ofCertifiedPresent
            (root := ⟨(callee.declaration.params.toList.filter fun parameter =>
              !parameter.type.isVoid), callee.code⟩)
            sectionCertificate member notBoxed rfl)
          compatibility literalEnvironment literalRefinement
          (stepRecursive entryLocals rootAllocation extension) (executionContinuation := .stop)
          (clightTail := clightTail) FramedJoinBodies.empty (fun _ _ found => found) _))
    bound typed trivial execution relation reservedValid related casted

/--
**The call of a callee whose checked body declares join points, with continuation `stop`, from one
caller world.**

Let `callee` be a callee whose declaration is a member of a certified function section at the
placement of the callee (whose jumps have their structural setup by `jumpStructural`), whose
body `JoinBodyReady.check` accepts with no leaf and the extra `let` steps of `letCheck`, under the
program environments of erased `let`s and scalar literals and the box and `lean_unsigned_to_nat`
headers of the program, where `stepRecursive` simulates each such step at the framed roots of the
callee that extend the caller world `allocation`, at the caller's memory `memory`. Then the call
of `callee.lowered.function` from that world returns to `stop` as in
`JoinedCallee.returning_of_framedOnAt`: `JoinedCallee.returning_of_headCheckAt` at
`next := callee.code`, `kept := reserved` and the identity head.
-/
theorem JoinedCallee.returning_of_checkAt
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {functionDeclaration : Decl .impure}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    {argumentValues : List Value}
    (callee : JoinedCallee program runtime)
    (sectionCertificate :
      Pipeline.FunctionSectionCertificate resolved runtimeBoundary LP64ClightContext.context
        output)
    (member :
      EmittedFunctionSectionMember resolved runtimeBoundary callee.declaration callee.placement)
    (notBoxed :
      ¬((resolved.context runtimeBoundary).closureMaxArgs < callee.declaration.params.size ∧
        member.info.boxedName = true))
    (nonvoid : ∀ parameter ∈ callee.declaration.params.toList, parameter.type.isVoid = false)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration callee.directContext callee.lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration callee.directContext)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {letCheck : LetDecl .impure → Bool} {letStep : LetDecl .impure → Prop}
    (letSound : ∀ declaration, letCheck declaration = true → letStep declaration)
    (stepRecursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
        ∀ ⦃declaration : LetDecl .impure⦄, letStep declaration →
        LetPreserves (fun _ => True) primitives declaration →
        ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
          ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
          ⦃clightTail : List Clight.Statement⦄,
          FramedLocatedRecursiveUnder (fun _ => True) program runtime primitives projectionIds
            callee.directContext callee.lowered .stop executionContinuation entryLocals
            rootAllocation reserved memory callee.declaration.type env next clightTail
            (some ⟨callee.declaration.params.toList, callee.code⟩) →
          FramedLocatedRecursiveUnder (fun _ => True) program runtime primitives projectionIds
            callee.directContext callee.lowered .stop executionContinuation entryLocals
            rootAllocation reserved memory callee.declaration.type env
            (.let declaration next) clightTail
            (some ⟨callee.declaration.params.toList, callee.code⟩))
    (checked :
      JoinBodyReady.check callee.directContext callee.declaration.type (fun _ => false)
        letCheck [] callee.code = true)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (reservedValid : ∀ block, reserved block → memory.validBlock block)
    (related : allocation.ArgumentsRelation arguments argumentValues)
    (casted :
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues) :
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal callee.lowered.function) argumentValues .stop memory) traces
          (.returning resultValue .stop finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation projectionIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result callee.declaration.type :=
  have keep := filter_nonvoid_of_nonvoid nonvoid
  callee.returning_of_headCheckAt sectionCertificate member notBoxed
    argumentsEnvironment header literalHeader compatibility literalEnvironment literalRefinement
    letSound (by rw [keep]; exact stepRecursive) (joins := []) checked
    (fun _ _ _ _ framed => framed) bound typed execution relation reservedValid
    ((nonvoidEntries_of_nonvoid nonvoid).symm ▸ related) casted

/--
**The call of a callee whose checked body declares join points, with continuation `stop`.**
`JoinedCallee.returning_of_checkAt` at every caller world, where `stepRecursive` simulates each
step at every framed root of the callee.
-/
theorem JoinedCallee.returning_of_check
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {functionDeclaration : Decl .impure}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : JoinedCallee program runtime)
    (sectionCertificate :
      Pipeline.FunctionSectionCertificate resolved runtimeBoundary LP64ClightContext.context
        output)
    (member :
      EmittedFunctionSectionMember resolved runtimeBoundary callee.declaration callee.placement)
    (notBoxed :
      ¬((resolved.context runtimeBoundary).closureMaxArgs < callee.declaration.params.size ∧
        member.info.boxedName = true))
    (nonvoid : ∀ parameter ∈ callee.declaration.params.toList, parameter.type.isVoid = false)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration callee.directContext callee.lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (literalHeader :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (literalEnvironment :
      ScalarLiteralProgramEnvironment certified functionDeclaration callee.directContext)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {letCheck : LetDecl .impure → Bool} {letStep : LetDecl .impure → Prop}
    (letSound : ∀ declaration, letCheck declaration = true → letStep declaration)
    (stepRecursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State)
        ⦃declaration : LetDecl .impure⦄, letStep declaration →
        LetPreserves (fun _ => True) primitives declaration →
        ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
          ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
          ⦃clightTail : List Clight.Statement⦄,
          FramedLocatedRecursiveUnder (fun _ => True) program runtime primitives projectionIds
            callee.directContext callee.lowered .stop executionContinuation entryLocals
            rootAllocation reserved rootMemory callee.declaration.type env next clightTail
            (some ⟨callee.declaration.params.toList, callee.code⟩) →
          FramedLocatedRecursiveUnder (fun _ => True) program runtime primitives projectionIds
            callee.directContext callee.lowered .stop executionContinuation entryLocals
            rootAllocation reserved rootMemory callee.declaration.type env
            (.let declaration next) clightTail
            (some ⟨callee.declaration.params.toList, callee.code⟩))
    (checked :
      JoinBodyReady.check callee.directContext callee.declaration.type (fun _ => false)
        letCheck [] callee.code = true)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (argumentValues : List Value),
      AllocationStateRelation projectionIds reserved allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal callee.lowered.function) argumentValues .stop memory) traces
          (.returning resultValue .stop finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation projectionIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result callee.declaration.type :=
  fun reserved _ memory _ =>
    callee.returning_of_checkAt sectionCertificate member notBoxed nonvoid
      argumentsEnvironment header literalHeader compatibility literalEnvironment literalRefinement
      letSound (fun entryLocals rootAllocation _ => stepRecursive entryLocals rootAllocation
        reserved memory) checked bound typed execution

end Checked

end CertiLean.CompCert.V318.Concrete.Runtime
