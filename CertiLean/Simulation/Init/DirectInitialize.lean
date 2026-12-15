/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EmitC.Init
import CertiLean.ToClight.Decl
import CertiLean.CompCert.V318.Semantics.Call
import CertiLean.Simulation.Block.Prefix

/-!
# The lowering of a direct initialization

`InitializationClight.directInitialize name type initializer` is the statement
`name = initializer();` of a module initializer (`InitializationClight.declarationStatements`, the
branch of a declaration without parameters and without an `[init]` function). For every name,
type and initializer that the Clight context resolves, `directInitialize_lowering` gives its Clight
lowering: the call of the initializer into the next fresh temporary, then the assignment of that
temporary to the global (`directInitializeClight`). `directInitializeClight_steps` runs that
statement in every Clight model: the call of the resolved initializer, its run (a hypothesis, for
every caller continuation), then the store of its result into the global;
`directInitializeClight_run` runs it to `skip` under every continuation, and
`directInitializePrefix` is the statement prefix `[name = initializer();]` before every Clight
suffix (`SemanticBridge.StatementPrefixExecution`), its lowering and its run together.
-/

namespace CertiLean.EmitC.InitializationClight

open CertiLean.CompCert.V318

/-- The Clight statement of `name = initializer();`: the call of the initializer `initIdentifier`
(of the Clight type `clightType (*)(void)`) into the temporary `temporary`, then the assignment of
`temporary` to the global `identifier` of type `clightType`. -/
def directInitializeClight (identifier initIdentifier temporary : Clight.Ident)
    (clightType : Clight.CType) : Clight.Statement :=
  .sequence
    (.sequence .skip
      (.call (some temporary)
        (.variable initIdentifier (.function [] clightType Clight.defaultCallingConvention)) []))
    (.assign (.variable identifier clightType) (.tempVariable temporary clightType))

/-- The lowering state after `directInitializeClight`: the temporary `temporary` of type
`clightType` allocated. -/
def afterDirectInitialize (state : ToClight.State) (temporary : Clight.Ident)
    (clightType : Clight.CType) : ToClight.State :=
  { state with
    nextFresh := state.nextFresh + 1
    temporaries := (temporary, clightType) :: state.temporaries }

/-- For every global `name` and initializer `initializer` that the Clight context resolves, and
every non-void Surface-C type that it translates, `ToClight` lowers `name = initializer();` to
`directInitializeClight`, allocating the next fresh temporary. -/
theorem directInitialize_lowering (context : ToClight.Context) (state : ToClight.State)
    {name initializer : String} {type : SType}
    {identifier initIdentifier temporary : Clight.Ident} {clightType : Clight.CType}
    (nonvoid : type ≠ .void)
    (nameIdentifier : context.identifier name = some identifier)
    (initializerIdentifier : context.identifier initializer = some initIdentifier)
    (typeTranslation : ToClight.ofType context type = .ok clightType)
    (fresh : context.freshIdentifier state.nextFresh = some temporary) :
    (ToClight.lowerStatement context (directInitialize name type initializer).toSurface).run
        state =
      .ok (directInitializeClight identifier initIdentifier temporary clightType,
        afterDirectInitialize state temporary clightType) := by
  have functionType :
      ToClight.ofType context (.function type []) =
        .ok (.function [] clightType Clight.defaultCallingConvention) := by
    simp [ToClight.ofType, ToClight.ofTypes, typeTranslation, Pure.pure, Except.pure, Bind.bind,
      Except.bind]
  have freshRun :
      (ToClight.freshTemporary context clightType).run state =
        .ok (temporary, afterDirectInitialize state temporary clightType) := by
    simp [ToClight.freshTemporary, fresh, afterDirectInitialize, Bind.bind, Pure.pure,
      StateT.bind, StateT.pure, StateT.run, get, set, getThe, MonadStateOf.get, MonadStateOf.set,
      StateT.get, StateT.set, Except.bind, Except.pure]
  exact ToClight.lower_assignment_call_no_setup context state state state state _ _ _ [] type
    (.variable (.variable identifier clightType))
    (.variable initIdentifier (.function [] clightType Clight.defaultCallingConvention)) []
    clightType
    temporary nonvoid
    (ToClight.lower_global_lvalue context state _ _ _ _ nameIdentifier typeTranslation)
    (ToClight.lower_global_expression context state _ _ initIdentifier _ initializerIdentifier
      functionType)
    (by rw [ToClight.lowerExprList]; rfl) typeTranslation freshRun

open CertiLean.CompCert.V318.ClightSemantics in
/-- In every Clight model, `directInitializeClight identifier initIdentifier temporary clightType`
followed by `suffix` runs to `suffix`: the call of the initializer resolved by `target`, the run of
its body to the return of `word` in `called` (`run`, at every caller continuation), then the
assignment of the temporary to the global `identifier`, whose l-value is `block` at `offset`, with
the cast of `word` to `clightType` stored in `called` to give `stored`. The traces are those of
the run of the initializer, after five empty traces and before three. -/
theorem directInitializeClight_steps {model : Model} {functionEntry : FunctionEntry model}
    {caller : Clight.Function} {continuation : Continuation model}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {memory called stored : model.Memory} {identifier initIdentifier temporary : Clight.Ident}
    {clightType : Clight.CType} {block : model.Block} {offset : model.Offset}
    {bitfield : model.Bitfield} {word converted : model.Value} {initTraces : List model.Trace}
    (target : GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps memory
      initIdentifier [] clightType Clight.defaultCallingConvention)
    (run : ∀ continuation : Continuation model,
      Steps model functionEntry
        (.calling target.calledFunction []
          (.call (some temporary) caller locals temps continuation) memory)
        initTraces
        (.executing caller .skip continuation locals (temps.set temporary word) called))
    (lvalue : EvalLValue model locals (temps.set temporary word) called
      (.variable identifier clightType) block offset bitfield)
    (cast : model.cast word clightType clightType called = some converted)
    (assign : model.assign clightType called block offset bitfield converted stored)
    (suffix : Clight.Statement) :
    Steps model functionEntry
      (.executing caller
        (.sequence (directInitializeClight identifier initIdentifier temporary clightType) suffix)
        continuation locals temps memory)
      (List.replicate 5 model.emptyTrace ++ initTraces ++ List.replicate 3 model.emptyTrace)
      (.executing caller suffix continuation locals (temps.set temporary word) stored) :=
  .cons .sequence <| .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
    .cons (.call target.classify target.evaluateFunction .nil target.findFunction
      target.functionType) <|
    (run _).trans <| .cons .skipSequence <|
    .cons (.assign lvalue Tactic.ClightSteps.EvalExpr.temp_set_self cast assign) <|
    .cons .skipSequence (.refl _)

open CertiLean.CompCert.V318.ClightSemantics in
/-- In every Clight model, `directInitializeClight identifier initIdentifier temporary clightType`
runs to `skip` under every continuation, from the same hypotheses as
`directInitializeClight_steps`: the call of the initializer resolved by `target`, the run of its
body (`run`), then the assignment of the temporary to the global. The traces are those of the run
of the initializer, after four empty traces and before two. -/
theorem directInitializeClight_run {model : Model} {functionEntry : FunctionEntry model}
    {caller : Clight.Function} {continuation : Continuation model}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {memory called stored : model.Memory} {identifier initIdentifier temporary : Clight.Ident}
    {clightType : Clight.CType} {block : model.Block} {offset : model.Offset}
    {bitfield : model.Bitfield} {word converted : model.Value} {initTraces : List model.Trace}
    (target : GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps memory
      initIdentifier [] clightType Clight.defaultCallingConvention)
    (run : ∀ continuation : Continuation model,
      Steps model functionEntry
        (.calling target.calledFunction []
          (.call (some temporary) caller locals temps continuation) memory)
        initTraces
        (.executing caller .skip continuation locals (temps.set temporary word) called))
    (lvalue : EvalLValue model locals (temps.set temporary word) called
      (.variable identifier clightType) block offset bitfield)
    (cast : model.cast word clightType clightType called = some converted)
    (assign : model.assign clightType called block offset bitfield converted stored) :
    Steps model functionEntry
      (.executing caller (directInitializeClight identifier initIdentifier temporary clightType)
        continuation locals temps memory)
      (List.replicate 4 model.emptyTrace ++ initTraces ++ List.replicate 2 model.emptyTrace)
      (.executing caller .skip continuation locals (temps.set temporary word) stored) :=
  .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
    .cons (.call target.classify target.evaluateFunction .nil target.findFunction
      target.functionType) <|
    (run _).trans <| .cons .skipSequence <|
    .cons (.assign lvalue Tactic.ClightSteps.EvalExpr.temp_set_self cast assign) (.refl _)

open CertiLean.CompCert.V318.ClightSemantics in
/-- The statement prefix `[name = initializer();]` (`directInitialize`) before every Clight suffix
that is not `skip`, in every Clight model and lowering state: it lowers by
`directInitialize_lowering` (the global `name`, the initializer and the type resolved, the next
fresh temporary) and runs by `directInitializeClight_run`, to the temporaries with `temporary` set
to the result `word` and to the memory `stored`. -/
def directInitializePrefix {model : Model} {functionEntry : FunctionEntry model}
    {clightContext : ToClight.Context} {state : ToClight.State}
    {caller : Clight.Function} {continuation : Continuation model}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {memory called stored : model.Memory} {name initializer : String} {type : SType}
    {identifier initIdentifier temporary : Clight.Ident}
    {clightType : Clight.CType} {block : model.Block} {offset : model.Offset}
    {bitfield : model.Bitfield} {word converted : model.Value} {initTraces : List model.Trace}
    {suffix : List Clight.Statement}
    (nonvoid : type ≠ .void)
    (nameIdentifier : clightContext.identifier name = some identifier)
    (initializerIdentifier : clightContext.identifier initializer = some initIdentifier)
    (typeTranslation : ToClight.ofType clightContext type = .ok clightType)
    (fresh : clightContext.freshIdentifier state.nextFresh = some temporary)
    (target : GeneratedMainSimulation.ResolvedGlobalCallTarget model locals temps memory
      initIdentifier [] clightType Clight.defaultCallingConvention)
    (run : ∀ continuation : Continuation model,
      Steps model functionEntry
        (.calling target.calledFunction []
          (.call (some temporary) caller locals temps continuation) memory)
        initTraces
        (.executing caller .skip continuation locals (temps.set temporary word) called))
    (lvalue : EvalLValue model locals (temps.set temporary word) called
      (.variable identifier clightType) block offset bitfield)
    (cast : model.cast word clightType clightType called = some converted)
    (assign : model.assign clightType called block offset bitfield converted stored)
    (suffixNotSkip : Clight.Statement.sourceSeq suffix ≠ .skip) :
    SemanticBridge.StatementPrefixExecution model clightContext state
      (afterDirectInitialize state temporary clightType) functionEntry caller continuation
      locals temps memory locals (temps.set temporary word) stored
      (statementsToSurface [directInitialize name type initializer]) suffix :=
  .cons
    (.nil clightContext _ functionEntry caller continuation locals (temps.set temporary word)
      stored suffix)
    (directInitialize_lowering clightContext state nonvoid nameIdentifier initializerIdentifier
      typeTranslation fresh)
    (directInitializeClight_run target run lvalue cast assign)
    (by simp [directInitializeClight]) suffixNotSkip

end CertiLean.EmitC.InitializationClight
