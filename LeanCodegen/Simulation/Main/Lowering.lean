/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Program.Main.Certificate

/-!
# Lowering of the generated-main body

Proof-relevant inversions of the checked Clight lowering of Lean's generated `main`,
which turn the existential witnesses of lowering theorems into reusable semantic data.
The module starts with general shapes: `BlockSkipIfLowering`, `BlockBlockIfLowering`,
`BlockLowering` and the three-statement chain `GeneratedMain.StatementChain.three`.
`InitializationPrefixLoweringData` holds the exact lowering of the four-statement
initialization prefix and the retained three-statement suffix.

The post-initialization path is then lowered piece by piece. This covers the
`lean_io_result_is_ok(res)` condition with its fresh call temporary
(`ResultIsOkLoweringData`, `ResultIsOkLoweringWitness`), void runtime calls on `res`
(`ObjectVoidCallLowering`), the three-statement success block, and the assignment `res =
lean_run_main(&run_main, argc, argv)` (`RunMainAssignmentLowering`).
`RunAfterInitializationLoweringData` collects the complete success branch and names
its decrement, task and `lean_run_main` statements.
-/

namespace LeanCodegen.EmitC.GeneratedMainSimulation

open Lean

open LeanCodegen.CompCert.V318

open LeanCodegen.EmitC

/--
Successful checked lowering of the block/skip Surface conditional used by
generated `main` always retains a non-skip outer Clight sequence.
-/
theorem lowerBlockSkipIfThenElse_ne_skip
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {layout : Surface.IfStyle}
    {condition : Surface.Expr}
    {thenBody : List Surface.Statement}
    {statement : Clight.Statement}
    (hlowering :
      (ToClight.lowerStatement context
        (.ifThenElse layout condition
          (.block thenBody) .skip)).run
          initialState =
        .ok (statement, finalState)) :
    statement ≠ .skip := by
  rw [ToClight.lowerStatement, StateT.run_bind] at hlowering
  cases hcondition :
      (ToClight.lowerExpr context condition).run initialState with
  | error error =>
      rw [hcondition] at hlowering
      cases hlowering
  | ok conditionResult =>
      rcases conditionResult with ⟨conditionResult, conditionState⟩
      rw [hcondition] at hlowering
      simp only [Bind.bind, Except.bind] at hlowering
      unfold StateT.bind at hlowering
      simp only [StateT.run, Bind.bind, Pure.pure,
        Except.bind] at hlowering
      unfold StateT.pure at hlowering
      simp only [Pure.pure, Except.pure] at hlowering
      cases hthen :
          ToClight.lowerStatement context
            (.block thenBody) conditionState with
      | error error =>
          simp only [hthen] at hlowering
          cases hlowering
      | ok thenResult =>
          rcases thenResult with ⟨thenStatement, thenState⟩
          simp only [hthen] at hlowering
          cases helse :
              ToClight.lowerStatement context
                .skip thenState with
          | error error =>
              simp only [helse] at hlowering
              cases hlowering
          | ok elseResult =>
              rcases elseResult with ⟨elseStatement, elseState⟩
              simp only [helse] at hlowering
              cases hlowering
              intro hstatement
              cases hstatement

/--
Proof-relevant checked lowering for the block/skip conditional shape used by
generated `main`.
-/
structure BlockSkipIfLowering
    (context : ToClight.Context)
    (initialState finalState : ToClight.State)
    (condition : Surface.Expr)
    (thenBody : List Surface.Statement)
    (statement : Clight.Statement) where
  conditionResult : ToClight.LoweredExpr
  conditionState : ToClight.State
  thenStatement : Clight.Statement
  thenState : ToClight.State
  elseStatement : Clight.Statement
  conditionLowering :
    (ToClight.lowerExpr context condition).run initialState =
      .ok (conditionResult, conditionState)
  thenLowering :
    (ToClight.lowerStatement context
      (.block thenBody)).run conditionState =
      .ok (thenStatement, thenState)
  elseLowering :
    (ToClight.lowerStatement context .skip).run thenState =
      .ok (elseStatement, finalState)
  statement_eq :
    statement =
      .sequence
        (Clight.Statement.makeSeq conditionResult.setup)
        (.ifThenElse conditionResult.value thenStatement elseStatement)

/-- Invert a successful lowering of the compact Surface conditional `if (condition) { thenBody }` with a `skip` else
branch into its `BlockSkipIfLowering` data. -/
def BlockSkipIfLowering.ofLowering
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {condition : Surface.Expr}
    {thenBody : List Surface.Statement}
    {statement : Clight.Statement}
    (hlowering :
      (ToClight.lowerStatement context
        (.ifThenElse .compact condition
          (.block thenBody) .skip)).run initialState =
        .ok (statement, finalState)) :
    BlockSkipIfLowering context initialState finalState
      condition thenBody statement := by
  rw [ToClight.lowerStatement, StateT.run_bind] at hlowering
  cases hcondition :
      (ToClight.lowerExpr context condition).run initialState with
  | error error =>
      rw [hcondition] at hlowering
      cases hlowering
  | ok conditionResult =>
      rcases conditionResult with ⟨conditionResult, conditionState⟩
      rw [hcondition] at hlowering
      simp only [Bind.bind, Except.bind] at hlowering
      unfold StateT.bind at hlowering
      simp only [StateT.run, Bind.bind, Pure.pure,
        Except.bind] at hlowering
      unfold StateT.pure at hlowering
      simp only [Pure.pure, Except.pure] at hlowering
      cases hthen :
          ToClight.lowerStatement context
            (.block thenBody) conditionState with
      | error error =>
          simp only [hthen] at hlowering
          cases hlowering
      | ok thenResult =>
          rcases thenResult with ⟨thenStatement, thenState⟩
          simp only [hthen] at hlowering
          cases helse :
              ToClight.lowerStatement context .skip thenState with
          | error error =>
              simp only [helse] at hlowering
              cases hlowering
          | ok elseResult =>
              rcases elseResult with ⟨elseStatement, elseState⟩
              simp only [helse] at hlowering
              cases hlowering
              exact ⟨conditionResult, conditionState,
                thenStatement, thenState, elseStatement,
                hcondition, hthen, helse, rfl⟩

/-- The lowered else branch of a block/skip conditional is `skip`. -/
theorem BlockSkipIfLowering.elseStatement_eq_skip
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {condition : Surface.Expr}
    {thenBody : List Surface.Statement}
    {statement : Clight.Statement}
    (lowering :
      BlockSkipIfLowering context initialState finalState
        condition thenBody statement) :
    lowering.elseStatement = .skip := by
  have helse := lowering.elseLowering
  rw [ToClight.lowerStatement] at helse
  simp only [StateT.run_pure] at helse
  exact congrArg Prod.fst (Except.ok.inj helse) |>.symm

/-- The final lowering state of a block/skip conditional is the state after its then branch. -/
theorem BlockSkipIfLowering.finalState_eq_thenState
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {condition : Surface.Expr}
    {thenBody : List Surface.Statement}
    {statement : Clight.Statement}
    (lowering :
      BlockSkipIfLowering context initialState finalState
        condition thenBody statement) :
    finalState = lowering.thenState := by
  have helse := lowering.elseLowering
  rw [ToClight.lowerStatement] at helse
  simp only [StateT.run_pure] at helse
  exact congrArg Prod.snd (Except.ok.inj helse) |>.symm

/--
Proof-relevant checked lowering for a compact conditional with a block in
both branches.
-/
structure BlockBlockIfLowering
    (context : ToClight.Context)
    (initialState finalState : ToClight.State)
    (condition : Surface.Expr)
    (thenBody elseBody : List Surface.Statement)
    (statement : Clight.Statement) where
  conditionResult : ToClight.LoweredExpr
  conditionState : ToClight.State
  thenStatement : Clight.Statement
  thenState : ToClight.State
  elseStatement : Clight.Statement
  conditionLowering :
    (ToClight.lowerExpr context condition).run initialState =
      .ok (conditionResult, conditionState)
  thenLowering :
    (ToClight.lowerStatement context
      (.block thenBody)).run conditionState =
      .ok (thenStatement, thenState)
  elseLowering :
    (ToClight.lowerStatement context
      (.block elseBody)).run thenState =
      .ok (elseStatement, finalState)
  statement_eq :
    statement =
      .sequence
        (Clight.Statement.makeSeq conditionResult.setup)
        (.ifThenElse conditionResult.value
          thenStatement elseStatement)

/-- Invert a successful lowering of a compact Surface conditional with a block in both branches into its
`BlockBlockIfLowering` data. -/
def BlockBlockIfLowering.ofLowering
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {condition : Surface.Expr}
    {thenBody elseBody : List Surface.Statement}
    {statement : Clight.Statement}
    (lowering :
      (ToClight.lowerStatement context
        (.ifThenElse .compact condition
          (.block thenBody) (.block elseBody))).run initialState =
        .ok (statement, finalState)) :
    BlockBlockIfLowering context initialState finalState
      condition thenBody elseBody statement := by
  rw [ToClight.lowerStatement, StateT.run_bind] at lowering
  cases conditionLowering :
      (ToClight.lowerExpr context condition).run initialState with
  | error error =>
      rw [conditionLowering] at lowering
      cases lowering
  | ok conditionResult =>
      obtain ⟨conditionResult, conditionState⟩ := conditionResult
      rw [conditionLowering] at lowering
      simp only [Bind.bind, Except.bind] at lowering
      unfold StateT.bind at lowering
      simp only [StateT.run, Bind.bind, Pure.pure,
        Except.bind] at lowering
      unfold StateT.pure at lowering
      simp only [Pure.pure, Except.pure] at lowering
      cases thenLowering :
          ToClight.lowerStatement context
            (.block thenBody) conditionState with
      | error error =>
          simp only [thenLowering] at lowering
          cases lowering
      | ok thenResult =>
          rcases thenResult with ⟨thenStatement, thenState⟩
          simp only [thenLowering] at lowering
          cases elseLowering :
              ToClight.lowerStatement context
                (.block elseBody) thenState with
          | error error =>
              simp only [elseLowering] at lowering
              cases lowering
          | ok elseResult =>
              rcases elseResult with ⟨elseStatement, elseState⟩
              simp only [elseLowering] at lowering
              cases lowering
              exact ⟨conditionResult, conditionState,
                thenStatement, thenState, elseStatement,
                conditionLowering, thenLowering,
                elseLowering, rfl⟩

/-- Proof-relevant inversion of a successful Surface block lowering. -/
structure BlockLowering
    (context : ToClight.Context)
    (initialState finalState : ToClight.State)
    (body : List Surface.Statement)
    (statement : Clight.Statement) where
  bodyStatements : List Clight.Statement
  bodyState : ToClight.State
  bodyLowering :
    (ToClight.lowerStatements context body).run initialState =
      .ok (bodyStatements, bodyState)
  statement_eq :
    statement = Clight.Statement.sourceSeq bodyStatements
  finalState_eq :
    finalState = { bodyState with locals := initialState.locals }

/-- Invert a successful lowering of a Surface block `.block body` into its `BlockLowering` data. -/
def BlockLowering.ofLowering
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {body : List Surface.Statement}
    {statement : Clight.Statement}
    (lowering :
      (ToClight.lowerStatement context (.block body)).run
          initialState =
        .ok (statement, finalState)) :
    BlockLowering context initialState finalState body statement := by
  cases bodyLowering :
      (ToClight.lowerStatements context body).run initialState with
  | error error =>
      have impossible := lowering
      simp [ToClight.lowerStatement, getThe,
        MonadState.get, MonadStateOf.get, StateT.get,
        StateT.run, StateT.bind, Bind.bind,
        Pure.pure, Except.pure, Except.bind] at impossible
      change
        ToClight.lowerStatements context body initialState =
          .error error at bodyLowering
      rw [bodyLowering] at impossible
      cases impossible
  | ok bodyResult =>
      obtain ⟨bodyStatements, bodyState⟩ := bodyResult
      have loweringEq :=
        ToClight.lower_block bodyLowering
      rw [loweringEq] at lowering
      injection lowering with output_eq
      exact {
        bodyStatements := bodyStatements
        bodyState := bodyState
        bodyLowering := bodyLowering
        statement_eq :=
          (congrArg Prod.fst output_eq).symm
        finalState_eq :=
          (congrArg Prod.snd output_eq).symm
      }

/--
Invert a checked lowering chain of exactly three Surface statements.
-/
theorem GeneratedMain.StatementChain.three
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {first second third : Surface.Statement}
    {targets : List Clight.Statement}
    (chain :
      GeneratedMain.StatementChain context initialState
        [first, second, third] targets finalState) :
    ∃ afterFirst afterSecond : ToClight.State,
      ∃ firstTarget secondTarget thirdTarget : Clight.Statement,
        (ToClight.lowerStatement context first).run initialState =
          .ok (firstTarget, afterFirst) ∧
        (ToClight.lowerStatement context second).run afterFirst =
          .ok (secondTarget, afterSecond) ∧
        (ToClight.lowerStatement context third).run afterSecond =
          .ok (thirdTarget, finalState) ∧
        targets = [firstTarget, secondTarget, thirdTarget] := by
  cases chain with
  | cons firstLowering tail =>
      cases tail with
      | cons secondLowering tail =>
          cases tail with
          | cons thirdLowering tail =>
              cases tail with
              | nil =>
                  exact ⟨_, _, _, _, _,
                    firstLowering, secondLowering,
                    thirdLowering, rfl⟩

/--
Proof-relevant exact lowering data for the four-statement initialization
prefix and the retained three-statement suffix of generated `main`.
-/
structure InitializationPrefixLoweringData
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    (certificate : GeneratedMain.Certificate occurrence) where
  afterDeclaration : ToClight.State
  afterSetupArguments : ToClight.State
  afterInitializeModule : ToClight.State
  afterRunAfterInitialization : ToClight.State
  afterFinalizeTaskManager : ToClight.State
  setupStatement : Clight.Statement
  initializeModuleStatement : Clight.Statement
  markStatement : Clight.Statement
  runAfterInitializationStatement : Clight.Statement
  finalizeTaskManagerStatement : Clight.Statement
  returnResultStatement : Clight.Statement
  argcIdentifier : Clight.Ident
  argvIdentifier : Clight.Ident
  setupFunctionIdentifier : Clight.Ident
  setupResultTemporary : Clight.Ident
  resultIdentifier : Clight.Ident
  moduleFunctionIdentifier : Clight.Ident
  moduleResultTemporary : Clight.Ident
  markFunctionIdentifier : Clight.Ident
  declarationLowering :
    (ToClight.lowerStatement context
      GeneratedMain.resultDeclaration).run certificate.parameterState =
      .ok (.skip, afterDeclaration)
  setupLowering :
    (ToClight.lowerStatement context
      (GeneratedMain.setupArguments
        context.target.charSignedness)).run afterDeclaration =
      .ok (setupStatement, afterSetupArguments)
  initializeModuleLowering :
    (ToClight.lowerStatement context
      (GeneratedMain.initializeModule
        executable.entryPoint)).run afterSetupArguments =
      .ok (initializeModuleStatement, afterInitializeModule)
  markLowering :
    (ToClight.lowerStatement context
      GeneratedMain.markEndInitialization).run afterInitializeModule =
      .ok (markStatement, afterInitializeModule)
  runAfterInitializationLowering :
    (ToClight.lowerStatement context
      (GeneratedMain.runAfterInitialization
        context.target.charSignedness)).run afterInitializeModule =
      .ok
        (runAfterInitializationStatement,
          afterRunAfterInitialization)
  finalizeTaskManagerLowering :
    (ToClight.lowerStatement context
      GeneratedMain.finalizeTaskManager).run
        afterRunAfterInitialization =
      .ok
        (finalizeTaskManagerStatement,
          afterFinalizeTaskManager)
  returnResultLowering :
    (ToClight.lowerStatement context
      (GeneratedMain.returnResult executable.entryPoint)).run
        afterFinalizeTaskManager =
      .ok (returnResultStatement, certificate.finalState)
  argcIdentifier_eq :
    context.identifier "argc" = some argcIdentifier
  argvIdentifier_eq :
    context.identifier "argv" = some argvIdentifier
  setupFunctionIdentifier_eq :
    context.identifier "lean_setup_args" =
      some setupFunctionIdentifier
  setupFreshLowering :
    (ToClight.freshTemporary context
      (GeneratedMain.argumentVectorType
        context.target.charSignedness)).run afterDeclaration =
      .ok (setupResultTemporary, afterSetupArguments)
  setupStatement_eq :
    setupStatement =
      .sequence
        (.sequence .skip
          (.call (some setupResultTemporary)
            (GeneratedMain.setupArgumentsFunction
              context.target.charSignedness
              setupFunctionIdentifier)
            [GeneratedMain.argcExpression argcIdentifier,
              GeneratedMain.argvExpression
                context.target.charSignedness argvIdentifier]))
        (.assign
          (GeneratedMain.argvExpression
            context.target.charSignedness argvIdentifier)
          (.tempVariable setupResultTemporary
            (GeneratedMain.argumentVectorType
              context.target.charSignedness)))
  resultIdentifier_eq :
    context.identifier "res" = some resultIdentifier
  moduleFunctionIdentifier_eq :
    context.identifier
        executable.entryPoint.initializationFunction =
      some moduleFunctionIdentifier
  moduleFreshLowering :
    (ToClight.freshTemporary context
      (GeneratedMain.objectPointerType context)).run
        afterSetupArguments =
      .ok (moduleResultTemporary, afterInitializeModule)
  initializeModuleStatement_eq :
    initializeModuleStatement =
      .sequence
        (.sequence .skip
          (.call (some moduleResultTemporary)
            (GeneratedMain.initializationFunction context
              moduleFunctionIdentifier)
            [ScalarClight.one]))
        (.assign
          (GeneratedMain.resultExpression context resultIdentifier)
          (.tempVariable moduleResultTemporary
            (GeneratedMain.objectPointerType context)))
  markFunctionIdentifier_eq :
    context.identifier "lean_io_mark_end_initialization" =
      some markFunctionIdentifier
  markStatement_eq :
    markStatement =
      .sequence .skip
        (.call none
          (GeneratedMain.voidNoArgumentFunction
            markFunctionIdentifier) [])
  body_eq :
    certificate.body = [
      .skip,
      setupStatement,
      initializeModuleStatement,
      markStatement,
      runAfterInitializationStatement,
      finalizeTaskManagerStatement,
      returnResultStatement
    ]

/-- Every generated-main certificate has exact initialization-prefix lowering data. -/
theorem InitializationPrefixLoweringData.nonempty
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    (certificate : GeneratedMain.Certificate occurrence) :
    Nonempty (InitializationPrefixLoweringData certificate) := by
  obtain ⟨afterDeclaration, afterSetupArguments,
      afterInitializeModule,
      afterMarkEndInitialization, afterRunAfterInitialization,
      afterFinalizeTaskManager, declaration, setupStatement,
      initializeModuleStatement,
      markStatement, runAfterInitializationStatement,
      finalizeTaskManagerStatement, returnResultStatement,
      declarationLowering, setupLowering,
      initializeModuleLowering,
      markLowering, runAfterInitializationLowering,
      finalizeTaskManagerLowering, returnResultLowering, body_eq⟩ :=
    certificate.bodyLowering
  obtain ⟨entryState, entryDeclarationLowering, entryBindings⟩ :=
    certificate.entryBindings
  rw [entryDeclarationLowering] at declarationLowering
  injection declarationLowering with declarationOutput_eq
  have declaration_eq :
      declaration = .skip := by
    simpa using (congrArg Prod.fst declarationOutput_eq).symm
  have afterDeclaration_eq :
      afterDeclaration = entryState := by
    simpa using (congrArg Prod.snd declarationOutput_eq).symm
  subst declaration
  subst afterDeclaration
  have setup :
      GeneratedMain.SetupArgumentsLowering context
        context.target.charSignedness entryState
        setupStatement afterSetupArguments :=
    GeneratedMain.SetupArgumentsLowering.ofLowering
      entryBindings setupLowering
  obtain ⟨argcIdentifier, argvIdentifier,
      setupFunctionIdentifier, setupResultTemporary,
      argcIdentifier_eq, argvIdentifier_eq,
      setupFunctionIdentifier_eq, setupFreshLowering,
      setupStatement_eq⟩ :=
    setup
  obtain ⟨entryArgcIdentifier, entryArgvIdentifier,
      entryResultIdentifier, entryArgcIdentifier_eq,
      entryArgvIdentifier_eq, entryResultIdentifier_eq,
      argcLookup, argvLookup, resultLookup⟩ :=
    entryBindings
  have setupLocals_eq :
      afterSetupArguments.locals = entryState.locals :=
    ToClight.freshTemporary_preserves_locals context
      (GeneratedMain.argumentVectorType
        context.target.charSignedness)
      entryState afterSetupArguments setupResultTemporary
      setupFreshLowering
  have resultAfterSetup :
      ToClight.findLocal? "res" afterSetupArguments.locals =
        some {
          sourceName := "res"
          identifier := entryResultIdentifier
          type := GeneratedMain.objectPointerType context
          kind := .variable
        } := by
    rw [setupLocals_eq]
    exact resultLookup
  have module :
      GeneratedMain.InitializeModuleLowering context
        executable.entryPoint.initializationFunction
        afterSetupArguments initializeModuleStatement
        afterInitializeModule :=
    GeneratedMain.InitializeModuleLowering.ofLowering
      entryResultIdentifier_eq resultAfterSetup <| by
        simpa [GeneratedMain.initializeModule,
          GeneratedMain.initializationSurfaceArguments] using
          initializeModuleLowering
  obtain ⟨resultIdentifier, moduleFunctionIdentifier,
      moduleResultTemporary, resultIdentifier_eq,
      moduleFunctionIdentifier_eq, moduleFreshLowering,
      initializeModuleStatement_eq⟩ :=
    module
  have mark :
      GeneratedMain.VoidNoArgumentCallLowering context
        "lean_io_mark_end_initialization"
        afterInitializeModule markStatement
        afterMarkEndInitialization :=
    GeneratedMain.VoidNoArgumentCallLowering.ofLowering <| by
      simpa [GeneratedMain.markEndInitialization,
        Direct.runtimeCall,
        GeneratedMain.voidNoArgumentSurfaceFunction] using
        markLowering
  obtain ⟨markFunctionIdentifier, markFunctionIdentifier_eq,
      afterMarkEndInitialization_eq, markStatement_eq⟩ :=
    mark
  subst afterMarkEndInitialization
  exact ⟨{
    afterDeclaration := entryState
    afterSetupArguments := afterSetupArguments
    afterInitializeModule := afterInitializeModule
    afterRunAfterInitialization := afterRunAfterInitialization
    afterFinalizeTaskManager := afterFinalizeTaskManager
    setupStatement := setupStatement
    initializeModuleStatement := initializeModuleStatement
    markStatement := markStatement
    runAfterInitializationStatement :=
      runAfterInitializationStatement
    finalizeTaskManagerStatement := finalizeTaskManagerStatement
    returnResultStatement := returnResultStatement
    argcIdentifier := argcIdentifier
    argvIdentifier := argvIdentifier
    setupFunctionIdentifier := setupFunctionIdentifier
    setupResultTemporary := setupResultTemporary
    resultIdentifier := resultIdentifier
    moduleFunctionIdentifier := moduleFunctionIdentifier
    moduleResultTemporary := moduleResultTemporary
    markFunctionIdentifier := markFunctionIdentifier
    declarationLowering := entryDeclarationLowering
    setupLowering := setupLowering
    initializeModuleLowering := initializeModuleLowering
    markLowering := markLowering
    runAfterInitializationLowering :=
      runAfterInitializationLowering
    finalizeTaskManagerLowering := finalizeTaskManagerLowering
    returnResultLowering := returnResultLowering
    argcIdentifier_eq := argcIdentifier_eq
    argvIdentifier_eq := argvIdentifier_eq
    setupFunctionIdentifier_eq := setupFunctionIdentifier_eq
    setupFreshLowering := setupFreshLowering
    setupStatement_eq := setupStatement_eq
    resultIdentifier_eq := resultIdentifier_eq
    moduleFunctionIdentifier_eq := moduleFunctionIdentifier_eq
    moduleFreshLowering := moduleFreshLowering
    initializeModuleStatement_eq := initializeModuleStatement_eq
    markFunctionIdentifier_eq := markFunctionIdentifier_eq
    markStatement_eq := markStatement_eq
    body_eq := body_eq
  }⟩

/-- The initialization-prefix lowering data of a certificate, chosen from
`InitializationPrefixLoweringData.nonempty`. -/
noncomputable def InitializationPrefixLoweringData.select
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    (certificate : GeneratedMain.Certificate occurrence) :
    InitializationPrefixLoweringData certificate :=
  Classical.choice
    (InitializationPrefixLoweringData.nonempty certificate)

/-- The entry bindings of `argc`, `argv` and `res` (`GeneratedMain.EntryBindings`) hold in the lowering state after the
module-initializer call. -/
theorem InitializationPrefixLoweringData.entryBindings_afterInitializeModule
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) :
    GeneratedMain.EntryBindings context context.target.charSignedness
      data.afterInitializeModule := by
  obtain ⟨afterDeclaration, declarationLowering, entryBindings⟩ :=
    certificate.entryBindings
  rw [data.declarationLowering] at declarationLowering
  injection declarationLowering with declarationOutput_eq
  have afterDeclaration_eq :
      afterDeclaration = data.afterDeclaration := by
    simpa using (congrArg Prod.snd declarationOutput_eq).symm
  have setupLocals_eq :
      data.afterSetupArguments.locals =
        data.afterDeclaration.locals :=
    ToClight.freshTemporary_preserves_locals context
      (GeneratedMain.argumentVectorType
        context.target.charSignedness)
      data.afterDeclaration data.afterSetupArguments
      data.setupResultTemporary data.setupFreshLowering
  have moduleLocals_eq :
      data.afterInitializeModule.locals =
        data.afterSetupArguments.locals :=
    ToClight.freshTemporary_preserves_locals context
      (GeneratedMain.objectPointerType context)
      data.afterSetupArguments data.afterInitializeModule
      data.moduleResultTemporary data.moduleFreshLowering
  simpa only [GeneratedMain.EntryBindings, moduleLocals_eq,
    setupLocals_eq, ← afterDeclaration_eq] using entryBindings

/--
The first retained suffix statement has the exact block/skip conditional
lowering selected by Lean's generated process entry.
-/
def InitializationPrefixLoweringData.runAfterInitialization
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) :
    BlockSkipIfLowering context data.afterInitializeModule
      data.afterRunAfterInitialization GeneratedMain.resultIsOk
      [
        .expression <|
          Direct.runtimeCall "lean_dec_ref" .void
            [EntryPointClight.resultValue],
        .expression <|
          Direct.runtimeCall "lean_init_task_manager" .void [],
        .assign EntryPointClight.resultValue <|
          Direct.runtimeCall "lean_run_main"
            EntryPointClight.objectPointer [
              GeneratedMain.runMainPointer
                context.target.charSignedness,
              EntryPointClight.argcValue,
              EntryPointClight.argvValue
                context.target.charSignedness
            ]
      ]
      data.runAfterInitializationStatement :=
  BlockSkipIfLowering.ofLowering <| by
    simpa [GeneratedMain.runAfterInitialization] using
      data.runAfterInitializationLowering

/-- The Clight function type `bool (lean_object *)` of `lean_io_result_is_ok`. -/
def resultIsOkFunctionType
    (context : ToClight.Context) : Clight.CType :=
  .function [GeneratedMain.objectPointerType context]
    ScalarClight.boolType Clight.defaultCallingConvention

/-- The Clight function designator of `lean_io_result_is_ok`: the global `identifier` at `resultIsOkFunctionType`. -/
def resultIsOkFunction
    (context : ToClight.Context)
    (identifier : Clight.Ident) : Clight.Expr :=
  .variable identifier (resultIsOkFunctionType context)

/--
Checked lowering of the generated `lean_io_result_is_ok(res)`
condition, including the fresh boolean-valued call temporary.
-/
def ResultIsOkLoweringData
    (context : ToClight.Context)
    (initialState finalState : ToClight.State)
    (lowered : ToClight.LoweredExpr) : Prop :=
  ∃ resultIdentifier functionIdentifier resultTemporary :
      Clight.Ident,
    context.identifier "res" = some resultIdentifier ∧
    context.identifier "lean_io_result_is_ok" =
      some functionIdentifier ∧
    (ToClight.freshTemporary context ScalarClight.boolType).run
        initialState =
      .ok (resultTemporary, finalState) ∧
    lowered = {
      setup := [
        Clight.Statement.call (some resultTemporary)
          (resultIsOkFunction context functionIdentifier)
          [GeneratedMain.resultExpression context resultIdentifier]
      ]
      value := .tempVariable resultTemporary ScalarClight.boolType
    }

/-- Given the entry bindings in `initialState`, a successful lowering of the `lean_io_result_is_ok(res)` condition has
the exact shape `ResultIsOkLoweringData`. -/
theorem ResultIsOkLoweringData.ofLowering
    {context : ToClight.Context}
    {signedness : Surface.Signedness}
    {initialState finalState : ToClight.State}
    {lowered : ToClight.LoweredExpr}
    (bindings :
      GeneratedMain.EntryBindings context signedness initialState)
    (lowering :
      (ToClight.lowerExpr context GeneratedMain.resultIsOk).run
          initialState =
        .ok (lowered, finalState)) :
    ResultIsOkLoweringData context initialState finalState lowered := by
  obtain ⟨argcIdentifier, argvIdentifier, resultIdentifier,
      argcIdentifier_eq, argvIdentifier_eq, resultIdentifier_eq,
      argcLookup, argvLookup, resultLookup⟩ :=
    bindings
  have resultTypeLowering :
      ToClight.ofType context .bool = .ok ScalarClight.boolType := by
    simp [ToClight.ofType, ScalarClight.boolType,
      Pure.pure, Except.pure]
  have functionTypeLowering :
      ToClight.ofType context
          (.function .bool [EntryPointClight.objectPointer]) =
        .ok (resultIsOkFunctionType context) := by
    simp [ToClight.ofType, ToClight.ofTypes,
      EntryPointClight.objectPointer,
      Surface.CType.leanObjectPointer,
      GeneratedMain.objectPointerType,
      ToClight.pointerType, resultIsOkFunctionType,
      ScalarClight.boolType, Pure.pure, Except.pure,
      Bind.bind, Except.bind]
  lowering_cases lowering [GeneratedMain.resultIsOk, Direct.runtimeCall,
      Direct.runtimeFunction, EntryPointClight.resultValue,
      EntryPointClight.localExpr, ToClight.lowerExpr,
      ToClight.lowerExprList, ToClight.getLocal,
      ToClight.resolveIdentifier, resultLookup, resultTypeLowering]
    with functionIdentifier functionType ⟨resultTemporary, freshState⟩
  obtain rfl :=
    Except.ok.inj (hfunctionType.symm.trans functionTypeLowering)
  obtain ⟨rfl, rfl⟩ := lowering
  exact ⟨resultIdentifier, functionIdentifier, resultTemporary,
    resultIdentifier_eq, hfunctionIdentifier, hresultTemporary, rfl⟩

/-- The condition of the post-initialization conditional has the exact `lean_io_result_is_ok(res)` lowering
`ResultIsOkLoweringData`. -/
theorem InitializationPrefixLoweringData.resultIsOkLowering
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) :
    ResultIsOkLoweringData context data.afterInitializeModule
      data.runAfterInitialization.conditionState
      data.runAfterInitialization.conditionResult :=
  ResultIsOkLoweringData.ofLowering
    data.entryBindings_afterInitializeModule
    data.runAfterInitialization.conditionLowering

/-- The entry bindings of `argc`, `argv` and `res` still hold in the lowering state after the post-initialization
condition. -/
theorem InitializationPrefixLoweringData.entryBindings_conditionState
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) :
    GeneratedMain.EntryBindings context context.target.charSignedness
      data.runAfterInitialization.conditionState := by
  obtain ⟨resultIdentifier, functionIdentifier, resultTemporary,
      resultIdentifier_eq, functionIdentifier_eq,
      freshLowering, lowered_eq⟩ :=
    data.resultIsOkLowering
  have locals_eq :
      data.runAfterInitialization.conditionState.locals =
        data.afterInitializeModule.locals :=
    ToClight.freshTemporary_preserves_locals context
      ScalarClight.boolType data.afterInitializeModule
      data.runAfterInitialization.conditionState resultTemporary
      freshLowering
  simpa only [GeneratedMain.EntryBindings, locals_eq] using
    data.entryBindings_afterInitializeModule

/--
Proof-relevant selection of the exact generated result-test call. This turns
the lowering theorem's existential witnesses into reusable semantic data.
-/
structure ResultIsOkLoweringWitness
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) where
  resultIdentifier : Clight.Ident
  functionIdentifier : Clight.Ident
  resultTemporary : Clight.Ident
  resultIdentifier_eq :
    context.identifier "res" = some resultIdentifier
  functionIdentifier_eq :
    context.identifier "lean_io_result_is_ok" =
      some functionIdentifier
  freshLowering :
    (ToClight.freshTemporary context ScalarClight.boolType).run
        data.afterInitializeModule =
      .ok
        (resultTemporary,
          data.runAfterInitialization.conditionState)
  lowered_eq :
    data.runAfterInitialization.conditionResult = {
      setup := [
        Clight.Statement.call (some resultTemporary)
          (resultIsOkFunction context functionIdentifier)
          [GeneratedMain.resultExpression context resultIdentifier]
      ]
      value := .tempVariable resultTemporary ScalarClight.boolType
    }

/-- A `ResultIsOkLoweringWitness` exists for the post-initialization condition of `data`. -/
theorem
    InitializationPrefixLoweringData.resultIsOk_nonempty
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) :
    Nonempty (ResultIsOkLoweringWitness data) := by
  obtain ⟨resultIdentifier, functionIdentifier, resultTemporary,
      resultIdentifier_eq, functionIdentifier_eq,
      freshLowering, lowered_eq⟩ :=
    data.resultIsOkLowering
  exact ⟨⟨resultIdentifier, functionIdentifier, resultTemporary,
    resultIdentifier_eq, functionIdentifier_eq,
    freshLowering, lowered_eq⟩⟩

/-- The witness of the exact `lean_io_result_is_ok(res)` call lowering, chosen from `resultIsOk_nonempty`. -/
noncomputable def
    InitializationPrefixLoweringData.resultIsOk
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) :
    ResultIsOkLoweringWitness data :=
  Classical.choice data.resultIsOk_nonempty

/-- The Clight function type `void (lean_object *)` of a void runtime function taking one object pointer. -/
def voidObjectArgumentFunctionType
    (context : ToClight.Context) : Clight.CType :=
  .function [GeneratedMain.objectPointerType context]
    .void Clight.defaultCallingConvention

/-- The Clight function designator of a void runtime function taking one object pointer: the global `identifier` at
`voidObjectArgumentFunctionType`. -/
def voidObjectArgumentFunction
    (context : ToClight.Context)
    (identifier : Clight.Ident) : Clight.Expr :=
  .variable identifier (voidObjectArgumentFunctionType context)

/--
Lowering of a generated void runtime call with `res` as its sole
object-pointer argument.
-/
def ObjectVoidCallLowering
    (context : ToClight.Context)
    (name : String)
    (initialState : ToClight.State)
    (statement : Clight.Statement)
    (finalState : ToClight.State) : Prop :=
  ∃ resultIdentifier functionIdentifier : Clight.Ident,
    context.identifier "res" = some resultIdentifier ∧
    context.identifier name = some functionIdentifier ∧
    finalState = initialState ∧
    statement =
      .sequence .skip
        (.call none
          (voidObjectArgumentFunction context functionIdentifier)
          [GeneratedMain.resultExpression context resultIdentifier])

/-- Given the entry bindings in `initialState`, a successful lowering of the void runtime call `name(res)` has the exact
shape `ObjectVoidCallLowering`. -/
theorem ObjectVoidCallLowering.ofLowering
    {context : ToClight.Context}
    {signedness : Surface.Signedness}
    {name : String}
    {initialState finalState : ToClight.State}
    {statement : Clight.Statement}
    (bindings :
      GeneratedMain.EntryBindings context signedness initialState)
    (lowering :
      (ToClight.lowerStatement context
        (.expression <|
          Direct.runtimeCall name .void
            [EntryPointClight.resultValue])).run initialState =
        .ok (statement, finalState)) :
    ObjectVoidCallLowering context name
      initialState statement finalState := by
  obtain ⟨argcIdentifier, argvIdentifier, resultIdentifier,
      argcIdentifier_eq, argvIdentifier_eq, resultIdentifier_eq,
      argcLookup, argvLookup, resultLookup⟩ :=
    bindings
  have functionTypeLowering :
      ToClight.ofType context
          (.function .void [EntryPointClight.objectPointer]) =
        .ok (voidObjectArgumentFunctionType context) := by
    simp [ToClight.ofType, ToClight.ofTypes,
      EntryPointClight.objectPointer,
      Surface.CType.leanObjectPointer,
      GeneratedMain.objectPointerType,
      ToClight.pointerType,
      voidObjectArgumentFunctionType,
      Pure.pure, Except.pure,
      Bind.bind, Except.bind]
  lowering_cases lowering [Direct.runtimeCall, Direct.runtimeFunction,
      EntryPointClight.resultValue, EntryPointClight.localExpr,
      ToClight.lowerStatement, ToClight.lowerEffect, ToClight.lowerExpr,
      ToClight.lowerExprList, ToClight.getLocal,
      ToClight.resolveIdentifier, resultLookup]
    with functionIdentifier functionType
  obtain rfl :=
    Except.ok.inj (hfunctionType.symm.trans functionTypeLowering)
  obtain ⟨rfl, rfl⟩ := lowering
  exact ⟨resultIdentifier, functionIdentifier,
    resultIdentifier_eq, hfunctionIdentifier, rfl, rfl⟩

/--
Statement-by-statement lowering chain for the three-statement success
block after module initialization.
-/
def RunAfterInitializationBlockLoweringData
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) : Prop :=
  ∃ afterDecrement afterTaskManager afterRunMain :
      ToClight.State,
    ∃ decrementStatement taskManagerStatement
        runMainStatement : Clight.Statement,
      (ToClight.lowerStatement context
        (.expression <|
          Direct.runtimeCall "lean_dec_ref" .void
            [EntryPointClight.resultValue])).run
          data.runAfterInitialization.conditionState =
        .ok (decrementStatement, afterDecrement) ∧
      (ToClight.lowerStatement context
        (.expression <|
          Direct.runtimeCall
            "lean_init_task_manager" .void [])).run
          afterDecrement =
        .ok (taskManagerStatement, afterTaskManager) ∧
      (ToClight.lowerStatement context
        (.assign EntryPointClight.resultValue <|
          Direct.runtimeCall "lean_run_main"
            EntryPointClight.objectPointer [
              GeneratedMain.runMainPointer
                context.target.charSignedness,
              EntryPointClight.argcValue,
              EntryPointClight.argvValue
                context.target.charSignedness
            ])).run afterTaskManager =
        .ok (runMainStatement, afterRunMain) ∧
      data.runAfterInitialization.thenStatement =
        Clight.Statement.sourceSeq [
          decrementStatement,
          taskManagerStatement,
          runMainStatement
        ] ∧
      data.runAfterInitialization.thenState =
        { afterRunMain with
          locals :=
            data.runAfterInitialization.conditionState.locals }

/-- The then branch of the post-initialization conditional lowers statement by statement as recorded by
`RunAfterInitializationBlockLoweringData`. -/
theorem InitializationPrefixLoweringData.runAfterInitializationBlock
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) :
    RunAfterInitializationBlockLoweringData data := by
  let block :=
    BlockLowering.ofLowering
      data.runAfterInitialization.thenLowering
  have chain :=
    GeneratedMain.StatementChain.ofLowering block.bodyLowering
  obtain ⟨afterDecrement, afterTaskManager,
      decrementStatement, taskManagerStatement,
      runMainStatement, decrementLowering,
      taskManagerLowering, runMainLowering,
      bodyStatements_eq⟩ :=
    GeneratedMain.StatementChain.three chain
  refine ⟨afterDecrement, afterTaskManager, block.bodyState,
    decrementStatement, taskManagerStatement, runMainStatement,
    decrementLowering, taskManagerLowering, runMainLowering, ?_,
    block.finalState_eq⟩
  rw [block.statement_eq, bodyStatements_eq]

/--
The first two success-block statements are exact state-preserving runtime
calls; the remaining statement is the checked `lean_run_main` assignment.
-/
def RunAfterInitializationCallPrefixLoweringData
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) : Prop :=
  ∃ decrementFunctionIdentifier taskFunctionIdentifier :
      Clight.Ident,
    ∃ decrementStatement taskManagerStatement
        runMainStatement : Clight.Statement,
      ∃ afterRunMain : ToClight.State,
        context.identifier "lean_dec_ref" =
          some decrementFunctionIdentifier ∧
        context.identifier "lean_init_task_manager" =
          some taskFunctionIdentifier ∧
        decrementStatement =
          .sequence .skip
            (.call none
              (voidObjectArgumentFunction context
                decrementFunctionIdentifier)
              [GeneratedMain.resultExpression context
                data.resultIdentifier]) ∧
        taskManagerStatement =
          .sequence .skip
            (.call none
              (GeneratedMain.voidNoArgumentFunction
                taskFunctionIdentifier) []) ∧
        (ToClight.lowerStatement context
          (.assign EntryPointClight.resultValue <|
            Direct.runtimeCall "lean_run_main"
              EntryPointClight.objectPointer [
                GeneratedMain.runMainPointer
                  context.target.charSignedness,
                EntryPointClight.argcValue,
                EntryPointClight.argvValue
                  context.target.charSignedness
              ])).run
            data.runAfterInitialization.conditionState =
          .ok (runMainStatement, afterRunMain) ∧
        data.runAfterInitialization.thenStatement =
          Clight.Statement.sourceSeq [
            decrementStatement,
            taskManagerStatement,
            runMainStatement
          ] ∧
        data.runAfterInitialization.thenState =
          { afterRunMain with
            locals :=
              data.runAfterInitialization.conditionState.locals }

/-- The success block after module initialization starts with the exact `lean_dec_ref(res)` and
`lean_init_task_manager()` calls, as recorded by `RunAfterInitializationCallPrefixLoweringData`. -/
theorem
    InitializationPrefixLoweringData.runAfterInitializationCallPrefix
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) :
    RunAfterInitializationCallPrefixLoweringData data := by
  obtain ⟨afterDecrement, afterTaskManager, afterRunMain,
      decrementStatement, taskManagerStatement, runMainStatement,
      decrementLowering, taskManagerLowering, runMainLowering,
      thenStatement_eq, thenState_eq⟩ :=
    data.runAfterInitializationBlock
  have decrement :
      ObjectVoidCallLowering context "lean_dec_ref"
        data.runAfterInitialization.conditionState
        decrementStatement afterDecrement :=
    ObjectVoidCallLowering.ofLowering
      data.entryBindings_conditionState decrementLowering
  obtain ⟨resultIdentifier, decrementFunctionIdentifier,
      resultIdentifier_eq, decrementFunctionIdentifier_eq,
      afterDecrement_eq, decrementStatement_eq⟩ :=
    decrement
  rw [data.resultIdentifier_eq] at resultIdentifier_eq
  injection resultIdentifier_eq with resultIdentifier_eq'
  subst resultIdentifier
  subst afterDecrement
  have taskManager :
      GeneratedMain.VoidNoArgumentCallLowering context
        "lean_init_task_manager"
        data.runAfterInitialization.conditionState
        taskManagerStatement afterTaskManager :=
    GeneratedMain.VoidNoArgumentCallLowering.ofLowering <| by
      simpa [Direct.runtimeCall,
        GeneratedMain.voidNoArgumentSurfaceFunction] using
        taskManagerLowering
  obtain ⟨taskFunctionIdentifier, taskFunctionIdentifier_eq,
      afterTaskManager_eq, taskManagerStatement_eq⟩ :=
    taskManager
  subst afterTaskManager
  exact ⟨decrementFunctionIdentifier, taskFunctionIdentifier,
    decrementStatement, taskManagerStatement, runMainStatement,
    afterRunMain, decrementFunctionIdentifier_eq,
    taskFunctionIdentifier_eq, decrementStatement_eq,
    taskManagerStatement_eq, runMainLowering,
    thenStatement_eq, thenState_eq⟩

/-- The Clight function type `lean_object * (int, char **)` of the generated `run_main` callback. -/
def runMainFunctionType
    (context : ToClight.Context)
    (signedness : Surface.Signedness) : Clight.CType :=
  .function
    [EntryAdapter.signedIntType,
      GeneratedMain.argumentVectorType signedness]
    (GeneratedMain.objectPointerType context)
    Clight.defaultCallingConvention

/-- The Clight pointer type to `runMainFunctionType`. -/
def runMainPointerType
    (context : ToClight.Context)
    (signedness : Surface.Signedness) : Clight.CType :=
  ToClight.pointerType (runMainFunctionType context signedness)

/-- The Clight expression `&run_main` for the global `identifier`, at `runMainPointerType`. -/
def runMainPointerExpression
    (context : ToClight.Context)
    (signedness : Surface.Signedness)
    (identifier : Clight.Ident) : Clight.Expr :=
  .addressOf
    (.variable identifier (runMainFunctionType context signedness))
    (runMainPointerType context signedness)

/-- The Clight function type `lean_object * (lean_object * (*)(int, char **), int, char **)` of `lean_run_main`. -/
def leanRunMainFunctionType
    (context : ToClight.Context)
    (signedness : Surface.Signedness) : Clight.CType :=
  .function
    [runMainPointerType context signedness,
      EntryAdapter.signedIntType,
      GeneratedMain.argumentVectorType signedness]
    (GeneratedMain.objectPointerType context)
    Clight.defaultCallingConvention

/-- The Clight function designator of `lean_run_main`: the global `identifier` at `leanRunMainFunctionType`. -/
def leanRunMainFunction
    (context : ToClight.Context)
    (signedness : Surface.Signedness)
    (identifier : Clight.Ident) : Clight.Expr :=
  .variable identifier (leanRunMainFunctionType context signedness)

/-- The Surface-C arguments `&run_main`, `argc` and `argv` of the generated `lean_run_main` call. -/
def runMainSurfaceArguments
    (signedness : Surface.Signedness) : List Surface.Expr :=
  [
    GeneratedMain.runMainPointer signedness,
    EntryPointClight.argcValue,
    EntryPointClight.argvValue signedness
  ]

/-- The Surface-C runtime function `lean_run_main` returning `lean_object *` at the types of
`runMainSurfaceArguments`. -/
def leanRunMainSurfaceFunction
    (signedness : Surface.Signedness) : Surface.Expr :=
  Direct.runtimeFunction "lean_run_main"
    EntryPointClight.objectPointer
    (runMainSurfaceArguments signedness)

/-- The Surface-C statement `res = lean_run_main(&run_main, argc, argv)`. -/
def runMainAssignment
    (signedness : Surface.Signedness) : Surface.Statement :=
  .assign EntryPointClight.resultValue <|
    .call (leanRunMainSurfaceFunction signedness)
      (runMainSurfaceArguments signedness)
      EntryPointClight.objectPointer

/--
The exact checked-Clight shape of generated
`res = lean_run_main(&run_main, argc, argv)`.
-/
def RunMainAssignmentLowering
    (context : ToClight.Context)
    (signedness : Surface.Signedness)
    (initialState : ToClight.State)
    (statement : Clight.Statement)
    (finalState : ToClight.State) : Prop :=
  ∃ resultIdentifier argcIdentifier argvIdentifier
      runMainIdentifier functionIdentifier resultTemporary :
      Clight.Ident,
    context.identifier "res" = some resultIdentifier ∧
    context.identifier "argc" = some argcIdentifier ∧
    context.identifier "argv" = some argvIdentifier ∧
    context.identifier "run_main" = some runMainIdentifier ∧
    context.identifier "lean_run_main" =
      some functionIdentifier ∧
    (ToClight.freshTemporary context
      (GeneratedMain.objectPointerType context)).run initialState =
        .ok (resultTemporary, finalState) ∧
    statement =
      .sequence
        (.sequence .skip
          (.call (some resultTemporary)
            (leanRunMainFunction context signedness
              functionIdentifier)
            [
              runMainPointerExpression context signedness
                runMainIdentifier,
              GeneratedMain.argcExpression argcIdentifier,
              GeneratedMain.argvExpression signedness argvIdentifier
            ]))
        (.assign
          (GeneratedMain.resultExpression context resultIdentifier)
          (.tempVariable resultTemporary
            (GeneratedMain.objectPointerType context)))

/-- Given the entry bindings in `initialState`, a successful lowering of `runMainAssignment` has the exact shape
`RunMainAssignmentLowering`. -/
theorem RunMainAssignmentLowering.ofLowering
    {context : ToClight.Context}
    {signedness : Surface.Signedness}
    {initialState finalState : ToClight.State}
    {statement : Clight.Statement}
    (bindings :
      GeneratedMain.EntryBindings context signedness initialState)
    (lowering :
      (ToClight.lowerStatement context
        (runMainAssignment signedness)).run initialState =
          .ok (statement, finalState)) :
    RunMainAssignmentLowering context signedness initialState
      statement finalState := by
  obtain ⟨argcIdentifier, argvIdentifier, resultIdentifier,
      argcIdentifier_eq, argvIdentifier_eq, resultIdentifier_eq,
      argcLookup, argvLookup, resultLookup⟩ :=
    bindings
  have objectPointerTypeLowering :
      ToClight.ofType context EntryPointClight.objectPointer =
        .ok (GeneratedMain.objectPointerType context) := by
    simp [EntryPointClight.objectPointer,
      Surface.CType.leanObjectPointer, ToClight.ofType,
      GeneratedMain.objectPointerType, ToClight.pointerType,
      Pure.pure, Except.pure, Bind.bind, Except.bind]
  have runMainTypeLowering :
      ToClight.ofType context
          (EntryPointClight.runMainType signedness) =
        .ok (runMainFunctionType context signedness) := by
    simp [EntryPointClight.runMainType,
      EntryPointClight.signedInt,
      EntryPointClight.argumentVector,
      EntryPointClight.charPointer,
      EntryPointClight.objectPointer,
      Surface.CType.leanObjectPointer,
      ToClight.ofType, ToClight.ofTypes,
      ToClight.intType, ToClight.charType,
      ToClight.ofSignedness, ToClight.pointerType,
      GeneratedMain.argumentVectorType,
      GeneratedMain.objectPointerType,
      runMainFunctionType, EntryAdapter.signedIntType,
      Pure.pure, Except.pure, Bind.bind, Except.bind]
  have runMainPointerTypeLowering :
      ToClight.ofType context
          (.pointer (EntryPointClight.runMainType signedness)) =
        .ok (runMainPointerType context signedness) := by
    simp [ToClight.ofType, runMainPointerType,
      runMainTypeLowering, Pure.pure, Except.pure,
      Bind.bind, Except.bind]
  have functionTypeLowering :
      ToClight.ofType context
          (.function EntryPointClight.objectPointer [
            .pointer
              (EntryPointClight.runMainType signedness),
            EntryPointClight.signedInt,
            EntryPointClight.argumentVector signedness
          ]) =
        .ok (leanRunMainFunctionType context signedness) := by
    simp [EntryPointClight.runMainType,
      EntryPointClight.signedInt,
      EntryPointClight.argumentVector,
      EntryPointClight.charPointer,
      EntryPointClight.objectPointer,
      Surface.CType.leanObjectPointer,
      ToClight.ofType, ToClight.ofTypes,
      ToClight.intType, ToClight.charType,
      ToClight.ofSignedness, ToClight.pointerType,
      GeneratedMain.argumentVectorType,
      GeneratedMain.objectPointerType,
      runMainFunctionType, runMainPointerType,
      leanRunMainFunctionType, EntryAdapter.signedIntType,
      Pure.pure, Except.pure, Bind.bind, Except.bind]
  lowering_cases lowering [runMainAssignment, runMainSurfaceArguments,
      leanRunMainSurfaceFunction, GeneratedMain.runMainPointer,
      Direct.runtimeFunction, EntryPointClight.global,
      EntryPointClight.resultValue, EntryPointClight.argcValue,
      EntryPointClight.argvValue, EntryPointClight.localExpr,
      ToClight.lowerStatement, ToClight.lowerLValue, ToClight.lowerExpr,
      ToClight.lowerExprList, ToClight.getLocal, ToClight.resolveIdentifier,
      argcLookup, argvLookup, resultLookup, GeneratedMain.objectPointer_ne_void,
      objectPointerTypeLowering, runMainTypeLowering,
      runMainPointerTypeLowering]
    with functionIdentifier functionType runMainIdentifier
      ⟨resultTemporary, freshState⟩
  obtain rfl :=
    Except.ok.inj (hfunctionType.symm.trans functionTypeLowering)
  obtain ⟨rfl, rfl⟩ := lowering
  exact ⟨resultIdentifier, argcIdentifier, argvIdentifier,
    runMainIdentifier, functionIdentifier, resultTemporary,
    resultIdentifier_eq, argcIdentifier_eq, argvIdentifier_eq,
    hrunMainIdentifier, hfunctionIdentifier, hresultTemporary, rfl⟩

/--
The complete exact success branch selected after module initialization.
The branch-local scope restoration is definitionally inert because the only
state change in the branch is allocation of the call-result temporary.
-/
structure RunAfterInitializationLoweringData
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) where
  resultIdentifier : Clight.Ident
  argcIdentifier : Clight.Ident
  argvIdentifier : Clight.Ident
  decrementFunctionIdentifier : Clight.Ident
  taskFunctionIdentifier : Clight.Ident
  runMainIdentifier : Clight.Ident
  runMainFunctionIdentifier : Clight.Ident
  resultTemporary : Clight.Ident
  afterRunMain : ToClight.State
  resultIdentifier_eq :
    context.identifier "res" = some resultIdentifier
  argcIdentifier_eq :
    context.identifier "argc" = some argcIdentifier
  argvIdentifier_eq :
    context.identifier "argv" = some argvIdentifier
  decrementFunctionIdentifier_eq :
    context.identifier "lean_dec_ref" =
      some decrementFunctionIdentifier
  taskFunctionIdentifier_eq :
    context.identifier "lean_init_task_manager" =
      some taskFunctionIdentifier
  runMainIdentifier_eq :
    context.identifier "run_main" = some runMainIdentifier
  runMainFunctionIdentifier_eq :
    context.identifier "lean_run_main" =
      some runMainFunctionIdentifier
  freshLowering :
    (ToClight.freshTemporary context
      (GeneratedMain.objectPointerType context)).run
        data.runAfterInitialization.conditionState =
      .ok (resultTemporary, afterRunMain)
  thenStatement_eq :
    data.runAfterInitialization.thenStatement =
      Clight.Statement.sourceSeq [
        .sequence .skip
          (.call none
            (voidObjectArgumentFunction context
              decrementFunctionIdentifier)
            [GeneratedMain.resultExpression context
              resultIdentifier]),
        .sequence .skip
          (.call none
            (GeneratedMain.voidNoArgumentFunction
              taskFunctionIdentifier) []),
        .sequence
          (.sequence .skip
            (.call (some resultTemporary)
              (leanRunMainFunction context
                context.target.charSignedness
                runMainFunctionIdentifier)
              [
                runMainPointerExpression context
                  context.target.charSignedness runMainIdentifier,
                GeneratedMain.argcExpression argcIdentifier,
                GeneratedMain.argvExpression
                  context.target.charSignedness argvIdentifier
              ]))
          (.assign
            (GeneratedMain.resultExpression context
              resultIdentifier)
            (.tempVariable resultTemporary
              (GeneratedMain.objectPointerType context)))
      ]
  thenState_eq :
    data.runAfterInitialization.thenState = afterRunMain

/-- Exact success-branch lowering data `RunAfterInitializationLoweringData` exists for `data`. -/
theorem
    InitializationPrefixLoweringData.runAfterInitializationLoweringData_nonempty
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) :
    Nonempty (RunAfterInitializationLoweringData data) := by
  obtain ⟨decrementFunctionIdentifier, taskFunctionIdentifier,
      decrementStatement, taskManagerStatement, runMainStatement,
      afterRunMain, decrementFunctionIdentifier_eq,
      taskFunctionIdentifier_eq, decrementStatement_eq,
      taskManagerStatement_eq, runMainLowering,
      thenStatement_eq, thenState_eq⟩ :=
    data.runAfterInitializationCallPrefix
  have runMain :
      RunMainAssignmentLowering context
        context.target.charSignedness
        data.runAfterInitialization.conditionState
        runMainStatement afterRunMain :=
    RunMainAssignmentLowering.ofLowering
      data.entryBindings_conditionState <| by
        simpa [runMainAssignment, leanRunMainSurfaceFunction,
          runMainSurfaceArguments, Direct.runtimeCall] using
          runMainLowering
  obtain ⟨resultIdentifier, argcIdentifier, argvIdentifier,
      runMainIdentifier, runMainFunctionIdentifier,
      resultTemporary, resultIdentifier_eq, argcIdentifier_eq,
      argvIdentifier_eq, runMainIdentifier_eq,
      runMainFunctionIdentifier_eq, freshLowering,
      runMainStatement_eq⟩ :=
    runMain
  rw [data.resultIdentifier_eq] at resultIdentifier_eq
  injection resultIdentifier_eq with resultIdentifier_eq'
  subst resultIdentifier
  have locals_eq :
      afterRunMain.locals =
        data.runAfterInitialization.conditionState.locals :=
    ToClight.freshTemporary_preserves_locals context
      (GeneratedMain.objectPointerType context)
      data.runAfterInitialization.conditionState afterRunMain
      resultTemporary freshLowering
  have thenState_eq' :
      data.runAfterInitialization.thenState = afterRunMain := by
    rw [← locals_eq] at thenState_eq
    simpa using thenState_eq
  exact ⟨⟨data.resultIdentifier, argcIdentifier, argvIdentifier,
    decrementFunctionIdentifier, taskFunctionIdentifier,
    runMainIdentifier, runMainFunctionIdentifier,
    resultTemporary, afterRunMain, data.resultIdentifier_eq,
    argcIdentifier_eq, argvIdentifier_eq,
    decrementFunctionIdentifier_eq, taskFunctionIdentifier_eq,
    runMainIdentifier_eq, runMainFunctionIdentifier_eq,
    freshLowering, by
      rw [thenStatement_eq, decrementStatement_eq,
        taskManagerStatement_eq, runMainStatement_eq],
    thenState_eq'⟩⟩

/-- The exact success-branch lowering data, chosen from `runAfterInitializationLoweringData_nonempty`. -/
noncomputable def
    InitializationPrefixLoweringData.runAfterInitializationLoweringData
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) :
    RunAfterInitializationLoweringData data :=
  Classical.choice data.runAfterInitializationLoweringData_nonempty

/-- The lowered statement `lean_dec_ref(res)` of the success branch. -/
def RunAfterInitializationLoweringData.decrementStatement
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    (exact : RunAfterInitializationLoweringData data) :
    Clight.Statement :=
  .sequence .skip
    (.call none
      (voidObjectArgumentFunction context
        exact.decrementFunctionIdentifier)
      [GeneratedMain.resultExpression context
        exact.resultIdentifier])

/-- The lowered statement `lean_init_task_manager()` of the success branch. -/
def RunAfterInitializationLoweringData.taskStatement
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    (exact : RunAfterInitializationLoweringData data) :
    Clight.Statement :=
  .sequence .skip
    (.call none
      (GeneratedMain.voidNoArgumentFunction
        exact.taskFunctionIdentifier) [])

/-- The lowered assignment `res = lean_run_main(&run_main, argc, argv)` of the success branch: the call into the fresh
temporary `resultTemporary`, then its assignment to `res`. -/
def RunAfterInitializationLoweringData.runMainStatement
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    (exact : RunAfterInitializationLoweringData data) :
    Clight.Statement :=
  .sequence
    (.sequence .skip
      (.call (some exact.resultTemporary)
        (leanRunMainFunction context
          context.target.charSignedness
          exact.runMainFunctionIdentifier)
        [
          runMainPointerExpression context
            context.target.charSignedness exact.runMainIdentifier,
          GeneratedMain.argcExpression exact.argcIdentifier,
          GeneratedMain.argvExpression
            context.target.charSignedness exact.argvIdentifier
        ]))
    (.assign
      (GeneratedMain.resultExpression context exact.resultIdentifier)
      (.tempVariable exact.resultTemporary
        (GeneratedMain.objectPointerType context)))

/-- The lowered then branch of the post-initialization conditional is `sourceSeq` of `decrementStatement`,
`taskStatement` and `runMainStatement`. -/
theorem RunAfterInitializationLoweringData.thenStatement_eq_named
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    {data : InitializationPrefixLoweringData certificate}
    (exact : RunAfterInitializationLoweringData data) :
    data.runAfterInitialization.thenStatement =
      Clight.Statement.sourceSeq [
        exact.decrementStatement,
        exact.taskStatement,
        exact.runMainStatement
      ] := by
  simpa [RunAfterInitializationLoweringData.decrementStatement,
    RunAfterInitializationLoweringData.taskStatement,
    RunAfterInitializationLoweringData.runMainStatement] using
    exact.thenStatement_eq

/-- `sourceSeq` of the post-initialization, task-manager finalization and result statements is not `skip`. -/
theorem InitializationPrefixLoweringData.suffix_ne_skip
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    {executable :
      Program.ExecutableCertificate moduleName declarationNames
        output resolved runtime context header main}
    {occurrence : EntryAdapter.MainOccurrence executable}
    {certificate : GeneratedMain.Certificate occurrence}
    (data : InitializationPrefixLoweringData certificate) :
    Clight.Statement.sourceSeq [
      data.runAfterInitializationStatement,
      data.finalizeTaskManagerStatement,
      data.returnResultStatement
    ] ≠ .skip :=
  Clight.Statement.sourceSeq_cons_ne_skip_of_head
    data.runAfterInitializationStatement
    [data.finalizeTaskManagerStatement,
      data.returnResultStatement] <| by
      apply lowerBlockSkipIfThenElse_ne_skip
      simpa [GeneratedMain.runAfterInitialization] using
        data.runAfterInitializationLowering

end LeanCodegen.EmitC.GeneratedMainSimulation

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] LeanCodegen.EmitC.GeneratedMainSimulation.resultIsOkFunction
  LeanCodegen.EmitC.GeneratedMainSimulation.voidObjectArgumentFunction
