/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.Adapter
public import CertiLean.Runtime.Header.Inline.BoxDefinitions
public import CertiLean.ToClight.Emitted

/-!
# The statements of generated `main`

The seven Surface-C statements of the generated process entry, `resultDeclaration`,
`setupArguments`, `initializeModule`, `markEndInitialization`, `runAfterInitialization`,
`finalizeTaskManager` and `returnResult`, assembled as `sourceBody`, which is
definitionally the body built by `EntryPointClight.mainDefinition`.

`StatementChain` records a checked lowering statement by statement with every
intermediate state, and `BodyLowering` names its seven links. The module fixes the exact
Clight produced from the individual statements: the erased `res` declaration
(`ResultDeclarationLowering`) and the resulting `EntryBindings`, the `lean_setup_args`
assignment (`SetupArgumentsLowering`), no-argument void runtime calls
(`VoidNoArgumentCallLowering`) and the module-initializer assignment
(`InitializeModuleLowering`), each derived from any successful lowering. It ends with
the lowering of the `argc` and `argv` parameters (`ParameterLowering`) and a generic
inversion of whole-function lowering (`lowerFunction_decompose`).
-/

@[expose] public section

namespace CertiLean.EmitC.GeneratedMain

open Lean

open CertiLean.CompCert.V318

open CertiLean.EmitC
open CertiLean.EmitC.InitializationHeaderClight (objectPointerType)

/-- The first statement of generated `main`: the automatic declaration `lean_object* res;`, with no
initializer. -/
def resultDeclaration : Surface.Statement :=
  .declare .automatic EntryPointClight.objectPointer "res" none

/-- The statement `argv = lean_setup_args(argc, argv);` of generated `main`, for the given
signedness of `char`. -/
def setupArguments
    (signedness : Clight.Signedness) :
    Surface.Statement :=
  .assign (EntryPointClight.argvValue signedness) <|
    Direct.runtimeCall "lean_setup_args"
      (EntryPointClight.argumentVector signedness)
      [EntryPointClight.argcValue,
        EntryPointClight.argvValue signedness]

/-- The statement `res = initializer(1);` of generated `main`: the call of the module initializer
`program.initializationFunction` (`EntryPointClight.moduleInitializationCall`), assigned to
`res`. -/
def initializeModule
    (program : EntryPointClight.Program) :
    Surface.Statement :=
  .assign EntryPointClight.resultValue <|
    EntryPointClight.moduleInitializationCall
      program.initializationFunction

/-- The statement `lean_io_mark_end_initialization();` of generated `main`. -/
def markEndInitialization : Surface.Statement :=
  .expression <|
    Direct.runtimeCall "lean_io_mark_end_initialization" .void []

/-- The condition `lean_io_result_is_ok(res)` of generated `main`, of type `bool`. -/
def resultIsOk : Surface.Expr :=
  Direct.runtimeCall "lean_io_result_is_ok" .bool
    [EntryPointClight.resultValue]

/-- The address `&run_main` of the function `run_main` (of type `EntryPointClight.runMainType`), for
the given signedness of `char`. -/
def runMainPointer
    (signedness : Clight.Signedness) :
    Surface.Expr :=
  .addressOf
    (EntryPointClight.global "run_main"
      (EntryPointClight.runMainType signedness))
    (.pointer (EntryPointClight.runMainType signedness))

/-- The statement of generated `main` that runs the program after a successful initialization: when
`lean_io_result_is_ok(res)`, it calls `lean_dec_ref(res)` and `lean_init_task_manager()` and assigns
`lean_run_main(&run_main, argc, argv)` to `res`; otherwise it does nothing (`skip`). -/
def runAfterInitialization
    (signedness : Clight.Signedness) :
    Surface.Statement :=
  .ifThenElse .compact resultIsOk
    (.block [
      .expression <|
        Direct.runtimeCall "lean_dec_ref" .void
          [EntryPointClight.resultValue],
      .expression <|
        Direct.runtimeCall "lean_init_task_manager" .void [],
      .assign EntryPointClight.resultValue <|
        Direct.runtimeCall "lean_run_main"
          EntryPointClight.objectPointer [
            runMainPointer signedness,
            EntryPointClight.argcValue,
            EntryPointClight.argvValue signedness
          ]
    ])
    .skip

/-- The statement `lean_finalize_task_manager();` of generated `main`. -/
def finalizeTaskManager : Surface.Statement :=
  .expression <|
    Direct.runtimeCall "lean_finalize_task_manager" .void []

/-- The exit code of generated `main` on success: `lean_unbox_uint32(lean_io_result_get_value(res))`
when `program.hasExitCode`, and `0` otherwise. -/
def successfulReturn
    (program : EntryPointClight.Program) :
    Surface.Expr :=
  if program.hasExitCode then
    Direct.runtimeCall "lean_unbox_uint32" .uint32 [
      Direct.runtimeCall "lean_io_result_get_value"
        EntryPointClight.objectPointer
        [EntryPointClight.resultValue]
    ]
  else
    EntryPointClight.integer 0

/-- The last statement of generated `main`: when `lean_io_result_is_ok(res)`, it declares `int ret`
with the value `successfulReturn program`, calls `lean_dec_ref(res)` and returns `ret`; otherwise it
calls `lean_io_result_show_error(res)` and `lean_dec_ref(res)` and returns `1`. -/
def returnResult
    (program : EntryPointClight.Program) :
    Surface.Statement :=
  .ifThenElse .compact resultIsOk
    (.block [
      .declare .automatic EntryPointClight.signedInt "ret" <|
        some (.expression (successfulReturn program)),
      .expression <|
        Direct.runtimeCall "lean_dec_ref" .void
          [EntryPointClight.resultValue],
      .return <| some <|
        EntryPointClight.localExpr "ret" EntryPointClight.signedInt
    ])
    (.block [
      .expression <|
        Direct.runtimeCall "lean_io_result_show_error" .void
          [EntryPointClight.resultValue],
      .expression <|
        Direct.runtimeCall "lean_dec_ref" .void
          [EntryPointClight.resultValue],
      .return <| some <| EntryPointClight.integer 1
    ])

/-- The seven statements of the body of generated `main`, in order: `resultDeclaration`,
`setupArguments`, `initializeModule`, `markEndInitialization`, `runAfterInitialization`,
`finalizeTaskManager` and `returnResult`. -/
def sourceBody
    (program : EntryPointClight.Program)
    (signedness : Clight.Signedness) :
    List Surface.Statement :=
  [
    resultDeclaration,
    setupArguments signedness,
    initializeModule program,
    markEndInitialization,
    runAfterInitialization signedness,
    finalizeTaskManager,
    returnResult program
  ]

/--
The named source list is definitionally the body constructed by Lean's
entry-point model.
-/
theorem sourceBody_eq_mainDefinition
    (program : EntryPointClight.Program)
    (signedness : Clight.Signedness) :
    sourceBody program signedness =
      (EntryPointClight.mainDefinition program signedness).body := by
  rfl

/--
A lowering chain records every intermediate lowering state and the exact
Clight statement produced from each Surface-C statement.
-/
inductive StatementChain
    (context : ToClight.Context) :
    ToClight.State →
      List Surface.Statement →
      List Clight.Statement →
      ToClight.State →
      Prop where
  | nil (state : ToClight.State) :
      StatementChain context state [] [] state
  | cons
      {initialState middleState finalState : ToClight.State}
      {source : Surface.Statement}
      {sources : List Surface.Statement}
      {target : Clight.Statement}
      {targets : List Clight.Statement}
      (head :
        (ToClight.lowerStatement context source).run initialState =
          .ok (target, middleState))
      (tail :
        StatementChain context middleState sources targets finalState) :
      StatementChain context initialState
        (source :: sources) (target :: targets) finalState

/-- A successful `ToClight.lowerStatements` of a list of Surface-C statements gives its
`StatementChain`. -/
theorem StatementChain.ofLowering
    {context : ToClight.Context} :
    ∀ {sources : List Surface.Statement}
      {initialState finalState : ToClight.State}
      {targets : List Clight.Statement},
      (ToClight.lowerStatements context sources).run initialState =
        .ok (targets, finalState) →
      StatementChain context initialState sources targets finalState
  | [], initialState, finalState, targets, lowering => by
      simp only [ToClight.lowerStatements, Pure.pure] at lowering
      cases lowering
      exact .nil initialState
  | source :: sources, initialState, finalState, targets, lowering => by
      lowering_cases lowering [ToClight.lowerStatements]
        with ⟨target, middleState⟩ ⟨tail, tailState⟩
      obtain ⟨rfl, rfl⟩ := lowering
      exact .cons htarget (StatementChain.ofLowering htail)

/-- A `StatementChain` gives the successful `ToClight.lowerStatements` of its statements, the
converse of `StatementChain.ofLowering`. -/
theorem StatementChain.lowering
    {context : ToClight.Context} :
    ∀ {initialState finalState : ToClight.State}
      {sources : List Surface.Statement}
      {targets : List Clight.Statement},
      StatementChain context initialState sources targets finalState →
      (ToClight.lowerStatements context sources).run initialState =
        .ok (targets, finalState)
  | _, _, _, _, .nil state => by
      rw [ToClight.lowerStatements]
      rfl
  | _, _, _, _, .cons head tail => by
      exact ToClight.lowerStatements_cons context _ _ _ _ _ _ _
        head (StatementChain.lowering tail)

/--
Named existential view of the seven concrete lowering links in generated
`main`.
-/
def BodyLowering
    (context : ToClight.Context)
    (program : EntryPointClight.Program)
    (signedness : Clight.Signedness)
    (initialState : ToClight.State)
    (body : List Clight.Statement)
    (finalState : ToClight.State) : Prop :=
  ∃ afterDeclaration
      afterSetupArguments
      afterInitializeModule
      afterMarkEndInitialization
      afterRunAfterInitialization
      afterFinalizeTaskManager : ToClight.State,
    ∃ declaration
        setupArguments
        initializeModule
        markEndInitialization
        runAfterInitialization
        finalizeTaskManager
        returnResult : Clight.Statement,
      (ToClight.lowerStatement context resultDeclaration).run
          initialState =
        .ok (declaration, afterDeclaration) ∧
      (ToClight.lowerStatement context
        (GeneratedMain.setupArguments signedness)).run
          afterDeclaration =
        .ok (setupArguments, afterSetupArguments) ∧
      (ToClight.lowerStatement context
        (GeneratedMain.initializeModule program)).run
          afterSetupArguments =
        .ok (initializeModule, afterInitializeModule) ∧
      (ToClight.lowerStatement context
        GeneratedMain.markEndInitialization).run
          afterInitializeModule =
        .ok (markEndInitialization, afterMarkEndInitialization) ∧
      (ToClight.lowerStatement context
        (GeneratedMain.runAfterInitialization signedness)).run
          afterMarkEndInitialization =
        .ok (runAfterInitialization, afterRunAfterInitialization) ∧
      (ToClight.lowerStatement context
        GeneratedMain.finalizeTaskManager).run
          afterRunAfterInitialization =
        .ok (finalizeTaskManager, afterFinalizeTaskManager) ∧
      (ToClight.lowerStatement context
        (GeneratedMain.returnResult program)).run
          afterFinalizeTaskManager =
        .ok (returnResult, finalState) ∧
      body = [
        declaration,
        setupArguments,
        initializeModule,
        markEndInitialization,
        runAfterInitialization,
        finalizeTaskManager,
        returnResult
      ]

/-- A `StatementChain` of `sourceBody` gives its seven links (`BodyLowering`). -/
theorem BodyLowering.ofChain
    {context : ToClight.Context}
    {program : EntryPointClight.Program}
    {signedness : Clight.Signedness}
    {initialState finalState : ToClight.State}
    {body : List Clight.Statement}
    (chain :
      StatementChain context initialState
        (sourceBody program signedness) body finalState) :
    BodyLowering context program signedness
      initialState body finalState := by
  change
    StatementChain context initialState [
      resultDeclaration,
      GeneratedMain.setupArguments signedness,
      GeneratedMain.initializeModule program,
      GeneratedMain.markEndInitialization,
      GeneratedMain.runAfterInitialization signedness,
      GeneratedMain.finalizeTaskManager,
      GeneratedMain.returnResult program
    ] body finalState at chain
  cases chain with
  | cons declarationLowering chain =>
      cases chain with
      | cons setupArgumentsLowering chain =>
          cases chain with
          | cons initializeModuleLowering chain =>
              cases chain with
              | cons markEndInitializationLowering chain =>
                  cases chain with
                  | cons runAfterInitializationLowering chain =>
                      cases chain with
                      | cons finalizeTaskManagerLowering chain =>
                          cases chain with
                          | cons returnResultLowering chain =>
                              cases chain with
                              | nil =>
                                  exact ⟨_, _, _, _, _, _,
                                    _, _, _, _, _, _, _,
                                    declarationLowering,
                                    setupArgumentsLowering,
                                    initializeModuleLowering,
                                    markEndInitializationLowering,
                                    runAfterInitializationLowering,
                                    finalizeTaskManagerLowering,
                                    returnResultLowering,
                                    rfl⟩

/-- The Clight type `char **` of `argv`, for the given signedness of `char`. -/
def argumentVectorType
    (signedness : Clight.Signedness) :
    Clight.CType :=
  ToClight.pointerType <|
    ToClight.pointerType <|
      ToClight.charType signedness

/--
Checked-lowering result of the first declaration in generated `main`.
The declaration allocates the identifier and local binding for
`res`, while its executable Clight contribution is erased to `skip`.
-/
def ResultDeclarationLowering
    (context : ToClight.Context)
    (_initialState : ToClight.State)
    (statement : Clight.Statement)
    (finalState : ToClight.State) : Prop :=
  ∃ resultIdentifier : Clight.Ident,
    context.identifier "res" = some resultIdentifier ∧
    statement = .skip ∧
    ToClight.findLocal? "res" finalState.locals =
      some {
        sourceName := "res"
        identifier := resultIdentifier
        type := objectPointerType context
        kind := .variable
      }

/-- Every successful lowering of `resultDeclaration` is a `ResultDeclarationLowering`: `res` has an
identifier, the statement is `skip`, and the final state binds `res` as a variable of the
object-pointer type. -/
theorem ResultDeclarationLowering.ofLowering
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {statement : Clight.Statement}
    (lowering :
      (ToClight.lowerStatement context resultDeclaration).run
          initialState =
        .ok (statement, finalState)) :
    ResultDeclarationLowering context initialState statement finalState := by
  have statement_eq :
      statement = .skip :=
    ToClight.lower_declaration_without_initializer_output lowering
  cases identifier_eq : context.identifier "res" with
  | none =>
      simp [resultDeclaration, ToClight.lowerStatement,
        ToClight.declarationType, EntryPointClight.objectPointer,
        Surface.CType.leanObjectPointer, ToClight.ofType,
        ToClight.resolveIdentifier, identifier_eq,
        StateT.bind, StateT.lift, StateT.run, liftM,
        MonadLiftT.monadLift, MonadLift.monadLift,
        Bind.bind, Except.bind, MonadExcept.throw,
        MonadExceptOf.throw, throwThe, Pure.pure,
        Except.pure] at lowering
  | some resultIdentifier =>
      refine ⟨resultIdentifier, identifier_eq, statement_eq, ?_⟩
      exact
        ToClight.lower_declaration_without_initializer_resolves_eq
          identifier_eq
          (by
            simp [EntryPointClight.objectPointer,
              Surface.CType.leanObjectPointer, ToClight.ofType,
              objectPointerType, ToClight.pointerType,
              Pure.pure, Except.pure, Bind.bind, Except.bind])
          lowering

/--
The lowering-state environment immediately after the first declaration in
generated `main`: both parameters remain available, and `res` has
the exact object-pointer binding selected by the immutable identifier table.
-/
def EntryBindings
    (context : ToClight.Context)
    (signedness : Clight.Signedness)
    (state : ToClight.State) : Prop :=
  ∃ argcIdentifier argvIdentifier resultIdentifier : Clight.Ident,
    context.identifier "argc" = some argcIdentifier ∧
    context.identifier "argv" = some argvIdentifier ∧
    context.identifier "res" = some resultIdentifier ∧
    ToClight.findLocal? "argc" state.locals =
      some {
        sourceName := "argc"
        identifier := argcIdentifier
        type := EntryAdapter.signedIntType
        kind := .variable
      } ∧
    ToClight.findLocal? "argv" state.locals =
      some {
        sourceName := "argv"
        identifier := argvIdentifier
        type := argumentVectorType signedness
        kind := .variable
      } ∧
    ToClight.findLocal? "res" state.locals =
      some {
        sourceName := "res"
        identifier := resultIdentifier
        type := objectPointerType context
        kind := .variable
      }

/-- The Clight variable `argc` at the identifier `identifier`, of type `int`. -/
def argcExpression (identifier : Clight.Ident) : Clight.Expr :=
  .variable identifier EntryAdapter.signedIntType

/-- The Clight variable `argv` at the identifier `identifier`, of type `char **`
(`argumentVectorType`). -/
def argvExpression
    (signedness : Clight.Signedness)
    (identifier : Clight.Ident) : Clight.Expr :=
  .variable identifier (argumentVectorType signedness)

/-- The Clight function type `char **(int, char **)` of `lean_setup_args`, with the default calling
convention. -/
def setupArgumentsFunctionType
    (signedness : Clight.Signedness) : Clight.CType :=
  .function
    [EntryAdapter.signedIntType, argumentVectorType signedness]
    (argumentVectorType signedness)
    Clight.defaultCallingConvention

/-- The global `identifier` as a callee of type `setupArgumentsFunctionType`, the callee
`lean_setup_args`. -/
def setupArgumentsFunction
    (signedness : Clight.Signedness)
    (identifier : Clight.Ident) : Clight.Expr :=
  .variable identifier (setupArgumentsFunctionType signedness)

/-- The generated argument-vector type is not `void`. -/
theorem argumentVector_ne_void (signedness : Clight.Signedness) :
    EntryPointClight.argumentVector signedness ≠ .void := by
  simp [EntryPointClight.argumentVector]

/-- The generated object-pointer type is not `void`. -/
theorem objectPointer_ne_void : EntryPointClight.objectPointer ≠ .void := by
  simp [EntryPointClight.objectPointer, Surface.CType.leanObjectPointer]

/--
The emitted Clight shape of the generated `lean_setup_args` assignment.
-/
def SetupArgumentsLowering
    (context : ToClight.Context)
    (signedness : Clight.Signedness)
    (initialState : ToClight.State)
    (statement : Clight.Statement)
    (finalState : ToClight.State) : Prop :=
  ∃ argcIdentifier argvIdentifier functionIdentifier resultTemporary :
      Clight.Ident,
    context.identifier "argc" = some argcIdentifier ∧
    context.identifier "argv" = some argvIdentifier ∧
    context.identifier "lean_setup_args" =
      some functionIdentifier ∧
    (ToClight.freshTemporary context
      (argumentVectorType signedness)).run initialState =
        .ok (resultTemporary, finalState) ∧
    statement =
      .sequence
        (.sequence .skip
          (.call (some resultTemporary)
            (setupArgumentsFunction signedness functionIdentifier)
            [argcExpression argcIdentifier,
              argvExpression signedness argvIdentifier]))
        (.assign
          (argvExpression signedness argvIdentifier)
          (.tempVariable resultTemporary
            (argumentVectorType signedness)))

/--
Any successful checked lowering of the exact integer argument emitted by
generated `main` fixes the singleton Clight argument list to signed integer
constant `1`. The successful lowering itself supplies the literal
type agreement for the abstract target model.
-/
theorem lowerIntegerOneArgument_ofLowering
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {statements : List Clight.Statement}
    {expressions : List Clight.Expr}
    (lowering :
      (ToClight.lowerExprList context
        [EntryPointClight.integer 1]).run initialState =
      .ok ((statements, expressions), finalState)) :
    statements = [] ∧
      expressions = [ScalarClight.one] ∧
      finalState = initialState := by
  cases result_eq :
      ToClight.integerExprResult context 1 .none
        EntryPointClight.signedInt with
  | error error =>
      simp [ToClight.lowerExprList, ToClight.lowerExpr,
        ToClight.integerExpr, EntryPointClight.integer,
        result_eq, StateT.bind, StateT.lift, StateT.run,
        Bind.bind, Except.bind] at lowering
  | ok expression =>
      have expression_eq :
          expression = ScalarClight.one := by
        unfold ToClight.integerExprResult at result_eq
        split at result_eq <;>
          simp_all [EntryPointClight.signedInt,
            ToClight.ofType, ToClight.intType,
            ScalarClight.one,
            EntryAdapter.signedIntType, Bind.bind, Except.bind,
            MonadExcept.throw, MonadExceptOf.throw, throwThe,
            Pure.pure, Except.pure] <;>
          split at result_eq <;>
          simp_all <;>
          split at result_eq <;>
          simp_all
        all_goals
          subst_vars
          simp
      subst expression
      simp [ToClight.lowerExprList, ToClight.lowerExpr,
        ToClight.integerExpr, EntryPointClight.integer,
        result_eq] at lowering
      cases lowering
      exact ⟨rfl, rfl, rfl⟩

/-- When the initial state has the bindings `EntryBindings` of `argc`, `argv` and `res`, every
successful lowering of `setupArguments` is a `SetupArgumentsLowering`: the call of `lean_setup_args`
on `argc` and `argv` into a fresh temporary, then the assignment of that temporary to `argv`. -/
theorem SetupArgumentsLowering.ofLowering
    {context : ToClight.Context}
    {signedness : Clight.Signedness}
    {initialState finalState : ToClight.State}
    {statement : Clight.Statement}
    (bindings :
      EntryBindings context signedness initialState)
    (lowering :
      (ToClight.lowerStatement context
        (setupArguments signedness)).run initialState =
          .ok (statement, finalState)) :
    SetupArgumentsLowering context signedness
      initialState statement finalState := by
  obtain ⟨argcIdentifier, argvIdentifier, resultIdentifier,
      argcIdentifier_eq, argvIdentifier_eq, resultIdentifier_eq,
      argcLookup, argvLookup, resultLookup⟩ :=
    bindings
  have resultTypeLowering :
      ToClight.ofType context
          (EntryPointClight.argumentVector signedness) =
        .ok (argumentVectorType signedness) := by
    simp [EntryPointClight.argumentVector,
      EntryPointClight.charPointer, ToClight.ofType,
      ToClight.pointerType, ToClight.charType,
      argumentVectorType,
      Pure.pure, Except.pure, Bind.bind, Except.bind]
  have functionTypeLowering :
      ToClight.ofType context
          (.function
            (EntryPointClight.argumentVector signedness)
            [EntryPointClight.signedInt,
              EntryPointClight.argumentVector signedness]) =
        .ok (setupArgumentsFunctionType signedness) := by
    simp [EntryPointClight.argumentVector,
      EntryPointClight.charPointer, EntryPointClight.signedInt,
      ToClight.ofType, ToClight.ofTypes,
      ToClight.pointerType, ToClight.charType,
      ToClight.intType,
      setupArgumentsFunctionType, argumentVectorType,
      EntryAdapter.signedIntType, Pure.pure, Except.pure,
      Bind.bind, Except.bind]
  lowering_cases lowering [setupArguments, Direct.runtimeCall,
      Direct.runtimeFunction, EntryPointClight.argcValue,
      EntryPointClight.argvValue, EntryPointClight.localExpr,
      ToClight.lowerStatement, ToClight.lowerLValue, ToClight.lowerExpr,
      ToClight.lowerExprList, ToClight.getLocal, ToClight.indexedLocal?_eq,
      ToClight.resolveIdentifier,
      argcLookup, argvLookup, argumentVector_ne_void, resultTypeLowering]
    with functionIdentifier functionType ⟨resultTemporary, freshState⟩
  obtain rfl :=
    Except.ok.inj (hfunctionType.symm.trans functionTypeLowering)
  obtain ⟨rfl, rfl⟩ := lowering
  exact ⟨argcIdentifier, argvIdentifier, functionIdentifier,
    resultTemporary, argcIdentifier_eq, argvIdentifier_eq,
    hfunctionIdentifier, hresultTemporary, rfl⟩

/-- The Clight type of a prototyped function with no parameter and the result type `void`, with the
default calling convention. -/
def voidNoArgumentFunctionType : Clight.CType :=
  .function [] .void Clight.defaultCallingConvention

/-- The global `identifier` as a callee of type `voidNoArgumentFunctionType`. -/
def voidNoArgumentFunction
    (identifier : Clight.Ident) : Clight.Expr :=
  .variable identifier voidNoArgumentFunctionType

/-- The Surface-C runtime function `name` with no parameter and the result type `void`
(`Direct.runtimeFunction`). -/
def voidNoArgumentSurfaceFunction
    (name : String) : Surface.Expr :=
  Direct.runtimeFunction name .void []

/--
Lowering of one generated no-argument, void-valued runtime call.
-/
def VoidNoArgumentCallLowering
    (context : ToClight.Context)
    (name : String)
    (initialState : ToClight.State)
    (statement : Clight.Statement)
    (finalState : ToClight.State) : Prop :=
  ∃ functionIdentifier : Clight.Ident,
    context.identifier name = some functionIdentifier ∧
    finalState = initialState ∧
    statement =
      .sequence .skip
        (.call none
          (voidNoArgumentFunction functionIdentifier) [])

/-- Every successful lowering of the statement `name();`, a call of the no-argument void runtime
function `name`, is a `VoidNoArgumentCallLowering`: the call of the identifier of `name` at
`voidNoArgumentFunctionType` after a `skip`, with the state unchanged. -/
theorem VoidNoArgumentCallLowering.ofLowering
    {context : ToClight.Context}
    {name : String}
    {initialState finalState : ToClight.State}
    {statement : Clight.Statement}
    (lowering :
      (ToClight.lowerStatement context
        (.expression
          (.call (voidNoArgumentSurfaceFunction name)
            [] .void))).run initialState =
        .ok (statement, finalState)) :
    VoidNoArgumentCallLowering context name
      initialState statement finalState := by
  have functionTypeLowering :
      ToClight.ofType context (.function .void []) =
        .ok voidNoArgumentFunctionType := by
    simp [ToClight.ofType, ToClight.ofTypes,
      voidNoArgumentFunctionType, Pure.pure,
      Except.pure, Bind.bind, Except.bind]
  lowering_cases lowering [voidNoArgumentSurfaceFunction,
      Direct.runtimeFunction, ToClight.lowerStatement,
      ToClight.lowerEffect, ToClight.lowerExpr, ToClight.lowerExprList,
      ToClight.resolveIdentifier]
    with functionIdentifier functionType
  obtain rfl :=
    Except.ok.inj (hfunctionType.symm.trans functionTypeLowering)
  obtain ⟨rfl, rfl⟩ := lowering
  exact ⟨functionIdentifier, hfunctionIdentifier, rfl, rfl⟩

/-- The Clight type `void ()` of a void function declared without a prototype. -/
def unprototypedVoidFunctionType : Clight.CType :=
  .function [] .void ToClight.unprototypedCallingConvention

/-- The global `identifier` as a callee of type `void ()` (`unprototypedVoidFunctionType`). -/
def unprototypedVoidFunction
    (identifier : Clight.Ident) : Clight.Expr :=
  .variable identifier unprototypedVoidFunctionType

/-- The callee `name` of type `void ()`: a void function declared without a prototype. -/
def unprototypedVoidSurfaceFunction
    (name : String) : Surface.Expr :=
  .global name (.unprototypedFunction .void)

/--
Lowering of a call `name();` of a void function declared without a prototype, such as
the runtime initializer `lean_initialize()` of a module initializer.
-/
def UnprototypedVoidCallLowering
    (context : ToClight.Context)
    (name : String)
    (initialState : ToClight.State)
    (statement : Clight.Statement)
    (finalState : ToClight.State) : Prop :=
  ∃ functionIdentifier : Clight.Ident,
    context.identifier name = some functionIdentifier ∧
    finalState = initialState ∧
    statement =
      .sequence .skip
        (.call none
          (unprototypedVoidFunction functionIdentifier) [])

/--
If the lowering of the statement `name();`, whose callee `name` has the Surface type
`void ()`, succeeds with `statement` and `finalState`, then `statement` is the call of the
identifier of `name` at the Clight type `void ()` (cc_unproto) after a skip, and `finalState`
is the initial state (`UnprototypedVoidCallLowering`).
-/
theorem UnprototypedVoidCallLowering.ofLowering
    {context : ToClight.Context}
    {name : String}
    {initialState finalState : ToClight.State}
    {statement : Clight.Statement}
    (lowering :
      (ToClight.lowerStatement context
        (.expression
          (.call (unprototypedVoidSurfaceFunction name)
            [] .void))).run initialState =
        .ok (statement, finalState)) :
    UnprototypedVoidCallLowering context name
      initialState statement finalState := by
  have functionTypeLowering :
      ToClight.ofType context (.unprototypedFunction .void) =
        .ok unprototypedVoidFunctionType := by
    simp [ToClight.ofType, unprototypedVoidFunctionType, Pure.pure,
      Except.pure, Bind.bind, Except.bind]
  lowering_cases lowering [unprototypedVoidSurfaceFunction,
      ToClight.lowerStatement,
      ToClight.lowerEffect, ToClight.lowerExpr, ToClight.lowerExprList,
      ToClight.resolveIdentifier]
    with functionIdentifier functionType
  obtain rfl :=
    Except.ok.inj (hfunctionType.symm.trans functionTypeLowering)
  obtain ⟨rfl, rfl⟩ := lowering
  exact ⟨functionIdentifier, hfunctionIdentifier, rfl, rfl⟩

/-- The Clight variable `res` at the identifier `identifier`, of the object-pointer type. -/
def resultExpression
    (context : ToClight.Context)
    (identifier : Clight.Ident) : Clight.Expr :=
  .variable identifier (objectPointerType context)

/-- The Clight function type `lean_object *(uint8_t)` of a module initializer, with the default
calling convention. -/
def initializationFunctionType
    (context : ToClight.Context) : Clight.CType :=
  .function [ScalarClight.uint8Type]
    (objectPointerType context)
    Clight.defaultCallingConvention

/-- The global `identifier` as a callee of type `initializationFunctionType`. -/
def initializationFunction
    (context : ToClight.Context)
    (identifier : Clight.Ident) : Clight.Expr :=
  .variable identifier (initializationFunctionType context)

/-- The Surface-C arguments of the module-initializer call: the integer literal `1`. -/
def initializationSurfaceArguments : List Surface.Expr :=
  [EntryPointClight.integer 1]

/--
The emitted Clight shape of the generated module-initializer assignment.
The initializer is called with signed integer constant `1`; its object result
is first stored in the fresh call temporary and then assigned to `res`.
-/
def InitializeModuleLowering
    (context : ToClight.Context)
    (name : String)
    (initialState : ToClight.State)
    (statement : Clight.Statement)
    (finalState : ToClight.State) : Prop :=
  ∃ resultIdentifier functionIdentifier resultTemporary : Clight.Ident,
    context.identifier "res" = some resultIdentifier ∧
    context.identifier name = some functionIdentifier ∧
    (ToClight.freshTemporary context
      (objectPointerType context)).run initialState =
        .ok (resultTemporary, finalState) ∧
    statement =
      .sequence
        (.sequence .skip
          (.call (some resultTemporary)
            (initializationFunction context functionIdentifier)
            [ScalarClight.one]))
        (.assign
          (resultExpression context resultIdentifier)
          (.tempVariable resultTemporary
            (objectPointerType context)))

/-- When `res` has the identifier `resultIdentifier` and the initial state binds it as a variable of
the object-pointer type, every successful lowering of the statement `res = name(1);` is an
`InitializeModuleLowering`. -/
theorem InitializeModuleLowering.ofLowering
    {context : ToClight.Context}
    {name : String}
    {initialState finalState : ToClight.State}
    {statement : Clight.Statement}
    {resultIdentifier : Clight.Ident}
    (resultIdentifier_eq :
      context.identifier "res" = some resultIdentifier)
    (resultLookup :
      ToClight.findLocal? "res" initialState.locals =
        some {
          sourceName := "res"
          identifier := resultIdentifier
          type := objectPointerType context
          kind := .variable
        })
    (lowering :
      (ToClight.lowerStatement context
        (.assign EntryPointClight.resultValue <|
          EntryPointClight.moduleInitializationCall name)).run
            initialState =
        .ok (statement, finalState)) :
    InitializeModuleLowering context name
      initialState statement finalState := by
  have resultTypeLowering :
      ToClight.ofType context EntryPointClight.objectPointer =
        .ok (objectPointerType context) := by
    simp [EntryPointClight.objectPointer,
      Surface.CType.leanObjectPointer, ToClight.ofType,
      objectPointerType, ToClight.pointerType,
      Pure.pure, Except.pure, Bind.bind, Except.bind]
  have functionTypeLowering :
      ToClight.ofType context
          (.function EntryPointClight.objectPointer [.uint8]) =
        .ok (initializationFunctionType context) := by
    simp [EntryPointClight.objectPointer,
      Surface.CType.leanObjectPointer, ToClight.ofType,
      ToClight.ofTypes, objectPointerType, ToClight.pointerType,
      initializationFunctionType, ScalarClight.uint8Type,
      Pure.pure, Except.pure, Bind.bind, Except.bind]
  lowering_cases lowering [EntryPointClight.moduleInitializationCall,
      EntryPointClight.moduleInitializationFunction,
      EntryPointClight.resultValue, EntryPointClight.localExpr,
      ToClight.lowerStatement, ToClight.lowerLValue, ToClight.lowerExpr,
      ToClight.getLocal, ToClight.indexedLocal?_eq, ToClight.resolveIdentifier, resultLookup,
      objectPointer_ne_void, resultTypeLowering]
    with functionIdentifier functionType ⟨arguments, argumentState⟩
      ⟨resultTemporary, freshState⟩
  obtain rfl :=
    Except.ok.inj (hfunctionType.symm.trans functionTypeLowering)
  obtain ⟨setup_eq, values_eq, rfl⟩ :=
    lowerIntegerOneArgument_ofLowering harguments
  obtain ⟨rfl, rfl⟩ := lowering
  refine ⟨resultIdentifier, functionIdentifier, resultTemporary,
    resultIdentifier_eq, hfunctionIdentifier, hresultTemporary, ?_⟩
  rw [setup_eq, values_eq]
  rfl

/-- A successful `ToClight.addParameter` of a parameter with the name `name` gives the identifier of
`name` and the lowering of the parameter type, and its result is that pair. -/
theorem addParameter_decompose
    {context : ToClight.Context}
    {parameter : Surface.Parameter}
    {name : String}
    {initialState finalState : ToClight.State}
    {result : Clight.Ident × Clight.CType}
    (name_eq : parameter.name = some name)
    (lowering :
      (ToClight.addParameter context parameter).run initialState =
        .ok (result, finalState)) :
    ∃ identifier clightType,
      context.identifier name = some identifier ∧
      ToClight.ofType context parameter.type = .ok clightType ∧
      result = (identifier, clightType) := by
  lowering_cases lowering [ToClight.addParameter, name_eq,
      ToClight.resolveIdentifier]
    with identifier clightType _
  exact ⟨identifier, clightType, hidentifier, hclightType, lowering.1.symm⟩

/-- A successful lowering of two parameters (`mapM` of `ToClight.addParameter`) is the lowering of
the first followed by that of the second, and its results are the two results. -/
theorem lowerParameters_two_decompose
    {context : ToClight.Context}
    {first second : Surface.Parameter}
    {initialState finalState : ToClight.State}
    {results : List (Clight.Ident × Clight.CType)}
    (lowering :
      ([first, second].mapM
        (ToClight.addParameter context)).run initialState =
          .ok (results, finalState)) :
    ∃ firstResult middleState secondResult,
      (ToClight.addParameter context first).run initialState =
        .ok (firstResult, middleState) ∧
      (ToClight.addParameter context second).run middleState =
        .ok (secondResult, finalState) ∧
      results = [firstResult, secondResult] := by
  lowering_cases lowering
    with ⟨firstResult, middleState⟩ ⟨secondResult, secondState⟩
  obtain ⟨rfl, rfl⟩ := lowering
  exact ⟨firstResult, middleState, secondResult, hfirstResult,
    hsecondResult, rfl⟩

/--
Checked identifiers, types, and state transition for the generated
`argc` and `argv` parameters.
-/
def ParameterLowering
    (context : ToClight.Context)
    (signedness : Clight.Signedness)
    (inputStringTable : ToClight.StringTable)
    (parameters : List (Clight.Ident × Clight.CType))
    (finalState : ToClight.State) : Prop :=
  ∃ argcIdentifier argvIdentifier : Clight.Ident,
    ∃ afterArgc : ToClight.State,
      context.identifier "argc" = some argcIdentifier ∧
      context.identifier "argv" = some argvIdentifier ∧
      (ToClight.addParameter context
        { type := EntryPointClight.signedInt
          name := some "argc" }).run
          { stringTable := inputStringTable } =
        .ok
          ((argcIdentifier, EntryAdapter.signedIntType),
            afterArgc) ∧
      (ToClight.addParameter context
        { type :=
            EntryPointClight.argumentVector signedness
          name := some "argv" }).run afterArgc =
        .ok
          ((argvIdentifier, argumentVectorType signedness),
            finalState) ∧
      parameters = [
        (argcIdentifier, EntryAdapter.signedIntType),
        (argvIdentifier, argumentVectorType signedness)
      ]

/--
Generic inversion of a successful whole-function lowering.
-/
theorem lowerFunction_decompose
    {context : ToClight.Context}
    {definition : Surface.FunctionDefinition}
    {inputStringTable : ToClight.StringTable}
    {lowered : ToClight.LoweredFunction}
    (lowering :
      ToClight.lowerFunction context definition inputStringTable =
        .ok lowered) :
    ∃ parameters parameterState body finalState resultType,
      (definition.parameters.mapM
        (ToClight.addParameter context)).run
          { stringTable := inputStringTable } =
        .ok (parameters, parameterState) ∧
      (ToClight.lowerStatements context definition.body).run
          parameterState =
        .ok (body, finalState) ∧
      ToClight.ofType context definition.result =
        .ok resultType ∧
      lowered = {
        function := {
          returnType := resultType
          callingConvention := Clight.defaultCallingConvention
          parameters := parameters
          variables := finalState.variables.reverse
          temporaries := finalState.temporaries
          body := Clight.Statement.sourceSeq body
        }
        stringTable := finalState.stringTable
        stringGlobals :=
          finalState.newStrings.reverse.map fun (value, identifier) =>
            ToClight.stringGlobal context identifier value
      } := by
  lowering_cases lowering [ToClight.lowerFunction]
    with ⟨parameters, parameterState⟩ ⟨body, finalState⟩ resultType
  subst lowering
  exact ⟨parameters, parameterState, body, finalState, resultType,
    hparameters, hbody, hresultType, rfl⟩

end CertiLean.EmitC.GeneratedMain

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] CertiLean.EmitC.GeneratedMain.resultExpression
