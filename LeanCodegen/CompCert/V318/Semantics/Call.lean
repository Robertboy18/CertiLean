/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.ClightSteps

/-!
# Calls in the Clight semantics

Resolution and execution of callees over an abstract `ClightSemantics.Model`. The module
starts with the resolution of a global internal function shared by every internal call
(`InternalFunctionExecution.Resolution`), then global fundef and variable resolutions and the
program global-environment certificates (`ProgramGlobalEnvironment`,
`ProgramGlobalEnvironmentLaws`) that derive every lookup from membership in one
assembled CompCert program input, accounting for CompCert keeping the last definition of
a repeated name. On top of these it builds resolved direct global call targets and the
step resources of void calls, of calls whose result is kept in a fresh temporary or
assigned through a generated l-value, and of the nested `makeseq` sequences of such
calls.

The remaining sections give reusable internal callee executions, the neutral resolution
interface for external functions, the three memory points of a Clight1
internal call (caller, body, after cleanup) with executions of unary returns and of
call-return helpers at every argument list (`CallReturnExecution.steps`, with the unary and
binary helpers as instances), and the resolution of internal functions from an assembled
program.
-/

/-!
### Resolution of internal Clight functions

The target-model resources shared by every call to an internal Clight
function: global-symbol lookup, function-value loading, and recovery of the
exact internal fundef. `LeanObjectTagClight.ProgramGlobalEnvironment` derives
them from program membership; domain-specific execution modules add argument
evaluation and body execution on top of this neutral boundary.
-/

namespace LeanCodegen.EmitC.InternalFunctionExecution

open LeanCodegen.CompCert.V318

/-- One global internal-function resolution at a fixed memory state. -/
structure Resolution
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (memory : model.Memory)
    (identifier : Clight.Ident)
    (type : Clight.CType)
    (function : Clight.Function) : Type where
  block : model.Block
  value : model.Value
  localAbsent :
    locals identifier = none
  symbol :
    model.findSymbol identifier = some block
  dereference :
    model.dereference type memory block model.zeroOffset
      model.fullBitfield value
  findFunction :
    model.findFunction value = some (.internal function)

theorem Resolution.evaluation
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {memory : model.Memory}
    {identifier : Clight.Ident}
    {type : Clight.CType}
    {function : Clight.Function}
    (resolution :
      Resolution model locals memory identifier type function)
    (temps : ClightSemantics.TempEnvironment model) :
    ClightSemantics.EvalExpr model locals temps memory
      (.variable identifier type) resolution.value :=
  .lvalue
    (.global resolution.localAbsent resolution.symbol)
    resolution.dereference

end LeanCodegen.EmitC.InternalFunctionExecution

namespace LeanCodegen.EmitC.LeanObjectTagClight

open LeanCodegen.CompCert.V318

/--
One global function-definition resolution, uniform across internal functions
and external declarations.
-/
structure GlobalFundefResolution
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (memory : model.Memory)
    (identifier : Clight.Ident)
    (function : Clight.Fundef) : Type where
  block : model.Block
  value : model.Value
  localAbsent :
    locals identifier = none
  symbol :
    model.findSymbol identifier = some block
  dereference :
    model.dereference (ClightSemantics.fundefType function)
      memory block model.zeroOffset model.fullBitfield value
  findFunction :
    model.findFunction value = some function

theorem GlobalFundefResolution.evaluation
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {memory : model.Memory}
    {identifier : Clight.Ident}
    {function : Clight.Fundef}
    (resolution :
      GlobalFundefResolution model locals memory identifier function)
    (temps : ClightSemantics.TempEnvironment model) :
    ClightSemantics.EvalExpr model locals temps memory
      (.variable identifier (ClightSemantics.fundefType function))
      resolution.value := by
  exact
    .lvalue
      (.global resolution.localAbsent resolution.symbol)
      resolution.dereference

/--
The semantic global environment corresponds to internal function definitions
present in one assembled CompCert program input.

Constructing this certificate from CompCert's `Genv` is the explicit
Rocq-to-Lean transport obligation. Once supplied, every function lookup below
is derived from program membership rather than introduced independently.
-/
structure ProgramGlobalEnvironment
    (model : ClightSemantics.Model)
    (program : Clight.ProgramInput)
    (memory : model.Memory) : Type where
  resolveInternal :
    (locals : ClightSemantics.LocalEnvironment model) →
    (identifier : Clight.Ident) →
    (type : Clight.CType) →
    (function : Clight.Function) →
    locals identifier = none →
    ClightSemantics.functionType function = type →
    (identifier, .function (.internal function)) ∈
      program.definitions →
    InternalFunctionExecution.Resolution model locals memory identifier
      type function
  resolveFunction :
    (locals : ClightSemantics.LocalEnvironment model) →
    (identifier : Clight.Ident) →
    (function : Clight.Fundef) →
    locals identifier = none →
    (identifier, .function function) ∈ program.definitions →
    GlobalFundefResolution model locals memory identifier function

/--
A concrete global block together with the two CompCert lookup equations
obtained from one internal program definition.
-/
structure InternalDefinitionResolution
    (model : ClightSemantics.Model)
    (identifier : Clight.Ident)
    (function : Clight.Function) : Type where
  block : model.Block
  symbol :
    model.findSymbol identifier = some block
  functionPointer :
    model.findFunctionPointer block = some (.internal function)

/--
The exact CompCert symbol and function-pointer equations obtained from any
function definition in the assembled program, including an external
declaration.
-/
structure FunctionDefinitionResolution
    (model : ClightSemantics.Model)
    (identifier : Clight.Ident)
    (function : Clight.Fundef) : Type where
  block : model.Block
  symbol :
    model.findSymbol identifier = some block
  functionPointer :
    model.findFunctionPointer block = some function

/--
The exact CompCert symbol and variable-information equations obtained from a
global-variable definition in the assembled program.
-/
structure VariableDefinitionResolution
    (model : ClightSemantics.Model)
    (identifier : Clight.Ident)
    (globalDefinition : Clight.GlobVar Clight.CType) : Type where
  block : model.Block
  symbol :
    model.findSymbol identifier = some block
  variableInfo :
    model.findVariableInfo block = some globalDefinition

/--
One assembled global variable resolved through the concrete CompCert global
environment and a caller-local environment.
-/
structure GlobalVariableResolution
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (identifier : Clight.Ident)
    (globalDefinition : Clight.GlobVar Clight.CType) : Type where
  block : model.Block
  localAbsent :
    locals identifier = none
  symbol :
    model.findSymbol identifier = some block
  variableInfo :
    model.findVariableInfo block = some globalDefinition

theorem GlobalVariableResolution.lvalue
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {identifier : Clight.Ident}
    {globalDefinition : Clight.GlobVar Clight.CType}
    (resolution :
      GlobalVariableResolution model locals identifier globalDefinition)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) :
    ClightSemantics.EvalLValue model locals temps memory
      (.variable identifier globalDefinition.info)
      resolution.block model.zeroOffset model.fullBitfield := by
  exact .global resolution.localAbsent resolution.symbol

/--
One assembled function member resolved through the concrete CompCert global
environment, before choosing a caller-local environment.
-/
structure ProgramFundefResolution
    (model : ClightSemantics.Model)
    (memory : model.Memory)
    (identifier : Clight.Ident)
    (function : Clight.Fundef) : Type where
  block : model.Block
  value : model.Value
  symbol :
    model.findSymbol identifier = some block
  dereference :
    model.dereference (ClightSemantics.fundefType function)
      memory block model.zeroOffset model.fullBitfield value
  findFunction :
    model.findFunction value = some function

def ProgramFundefResolution.withLocals
    {model : ClightSemantics.Model}
    {memory : model.Memory}
    {identifier : Clight.Ident}
    {function : Clight.Fundef}
    (resolution :
      ProgramFundefResolution model memory identifier function)
    (locals : ClightSemantics.LocalEnvironment model)
    (localAbsent : locals identifier = none) :
    GlobalFundefResolution model locals memory identifier function where
  block := resolution.block
  value := resolution.value
  localAbsent := localAbsent
  symbol := resolution.symbol
  dereference := resolution.dereference
  findFunction := resolution.findFunction

/--
The exact CompCert operations needed to resolve assembled global-variable
definitions. The metadata equation is the Lean counterpart of
`Genv.find_var_info`.
-/
structure ProgramGlobalVariableEnvironmentLaws
    (model : ClightSemantics.Model)
    (program : Clight.ProgramInput) : Type where
  variableDefinitionResolution :
    (program.definitions.map Prod.fst).Nodup →
    ∀ identifier
        (globalDefinition : Clight.GlobVar Clight.CType),
      (identifier, .variable globalDefinition) ∈
        program.definitions →
      VariableDefinitionResolution model identifier globalDefinition

def ProgramGlobalVariableEnvironmentLaws.resolveVariableMember
    {model : ClightSemantics.Model}
    {program : Clight.ProgramInput}
    (laws : ProgramGlobalVariableEnvironmentLaws model program)
    (definitionNamesNodup :
      (program.definitions.map Prod.fst).Nodup)
    {identifier : Clight.Ident}
    {globalDefinition : Clight.GlobVar Clight.CType}
    (member :
      (identifier, .variable globalDefinition) ∈
        program.definitions)
    (locals : ClightSemantics.LocalEnvironment model)
    (localAbsent : locals identifier = none) :
    GlobalVariableResolution model locals identifier
      globalDefinition := by
  let resolution :=
    laws.variableDefinitionResolution definitionNamesNodup
      identifier globalDefinition member
  exact
    { block := resolution.block
      localAbsent
      symbol := resolution.symbol
      variableInfo := resolution.variableInfo }

/--
The exact CompCert operations needed to construct an assembled-program global
environment certificate.

The definition-name condition is essential: CompCert's program definition map
keeps the last definition when a name occurs more than once, so list membership
alone does not determine the global lookup.
-/
structure ProgramGlobalEnvironmentLaws
    (model : ClightSemantics.Model)
    (program : Clight.ProgramInput)
    (memory : model.Memory) : Type where
  functionDefinitionResolution :
    (program.definitions.map Prod.fst).Nodup →
    ∀ identifier (function : Clight.Fundef),
      (identifier, .function function) ∈
        program.definitions →
      FunctionDefinitionResolution model identifier function
  fundefDereference :
    ∀ (function : Clight.Fundef) block,
      model.dereference
        (ClightSemantics.fundefType function)
        memory block model.zeroOffset model.fullBitfield
        (model.pointerValue block model.zeroOffset)
  findFunctionAtZero :
    ∀ block,
      model.findFunction (model.pointerValue block model.zeroOffset) =
        model.findFunctionPointer block

/--
The memory-uniform form of the concrete CompCert global-environment laws.
Global symbol and function-pointer lookup are program properties, and
function designators dereference by reference in every memory state.
-/
structure ProgramGlobalEnvironmentLawsAtEveryMemory
    (model : ClightSemantics.Model)
    (program : Clight.ProgramInput) : Type where
  atMemory :
    ∀ memory : model.Memory,
      ProgramGlobalEnvironmentLaws model program memory

def ProgramGlobalEnvironmentLaws.internalDefinitionResolution
    {model : ClightSemantics.Model}
    {program : Clight.ProgramInput}
    {memory : model.Memory}
    (laws : ProgramGlobalEnvironmentLaws model program memory)
    (definitionNamesNodup :
      (program.definitions.map Prod.fst).Nodup)
    (identifier : Clight.Ident)
    (function : Clight.Function)
    (member :
      (identifier, .function (.internal function)) ∈
        program.definitions) :
    InternalDefinitionResolution model identifier function := by
  let resolution :=
    laws.functionDefinitionResolution definitionNamesNodup
      identifier (.internal function) member
  exact
    { block := resolution.block
      symbol := resolution.symbol
      functionPointer := resolution.functionPointer }

end LeanCodegen.EmitC.LeanObjectTagClight

namespace LeanCodegen.EmitC.GeneratedMainSimulation

open Lean

open LeanCodegen.CompCert.V318


/--
The program-derived semantic facts shared by every direct global call in
generated `main`.
-/
structure ResolvedGlobalCallTarget
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (identifier : Clight.Ident)
    (argumentTypes : List Clight.CType)
    (resultType : Clight.CType)
    (convention : Clight.CallingConvention) where
  calledFunction : Clight.Fundef
  functionValue : model.Value
  classify :
    model.classifyFunction
        (.function argumentTypes resultType convention) =
      some (argumentTypes, resultType, convention)
  evaluateFunction :
    ClightSemantics.EvalExpr model locals temps memory
      (.variable identifier
        (.function argumentTypes resultType convention))
      functionValue
  findFunction :
    model.findFunction functionValue = some calledFunction
  functionType :
    ClightSemantics.fundefType calledFunction =
      .function argumentTypes resultType convention

/--
CompCert 3.18 classifies every Clight function type by exposing its argument
types, result type, and calling convention unchanged.
-/
structure CompCertV318FunctionClassificationLaws
    (model : ClightSemantics.Model) : Prop where
  classifyFunctionType :
    ∀ argumentTypes resultType convention,
      model.classifyFunction
          (.function argumentTypes resultType convention) =
        some (argumentTypes, resultType, convention)

/--
Exact assembled-program resolution, local-name absence, and structural
function classification construct a resolved direct global call target.
-/
def ResolvedGlobalCallTarget.ofProgramResolution
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {identifier : Clight.Ident}
    {function : Clight.Fundef}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    (resolution :
      LeanObjectTagClight.ProgramFundefResolution
        model memory identifier function)
    (localAbsent :
      locals identifier = none)
    (functionType :
      ClightSemantics.fundefType function =
        .function argumentTypes resultType convention)
    (classify :
      model.classifyFunction
          (.function argumentTypes resultType convention) =
        some (argumentTypes, resultType, convention)) :
    ResolvedGlobalCallTarget model locals temps memory identifier
      argumentTypes resultType convention where
  calledFunction := function
  functionValue := resolution.value
  classify := classify
  evaluateFunction := by
    simpa only [
      LeanObjectTagClight.ProgramFundefResolution.withLocals,
      functionType
    ] using
      (resolution.withLocals locals localAbsent).evaluation temps
  findFunction := resolution.findFunction
  functionType := functionType

/--
Semantic resources for one resolved non-void call whose result is retained in
the fresh temporary generated by expression lowering.
-/
structure ResolvedCallResultResources
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory)
    (result : Clight.Ident)
    (functionExpression : Clight.Expr)
    (arguments : List Clight.Expr)
    (argumentTypes : List Clight.CType)
    (resultType : Clight.CType)
    (convention : Clight.CallingConvention) where
  calledFunction : Clight.Fundef
  functionValue : model.Value
  resultValue : model.Value
  argumentValues : List model.Value
  calleeTraces : List model.Trace
  classify :
    model.classifyFunction functionExpression.typeOf =
      some (argumentTypes, resultType, convention)
  evaluateFunction :
    ClightSemantics.EvalExpr model locals temps initialMemory
      functionExpression functionValue
  evaluateArguments :
    ClightSemantics.EvalExprList model locals temps initialMemory
      arguments argumentTypes argumentValues
  findFunction :
    model.findFunction functionValue = some calledFunction
  functionType :
    ClightSemantics.fundefType calledFunction =
      .function argumentTypes resultType convention
  executeCallee :
    ClightSemantics.Steps model functionEntry
      (.calling calledFunction argumentValues
        (.call (some result) caller locals temps continuation)
        initialMemory)
      calleeTraces
      (.executing caller .skip continuation locals
        (temps.set result resultValue) finalMemory)

theorem ResolvedCallResultResources.steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {result : Clight.Ident}
    {functionExpression : Clight.Expr}
    {arguments : List Clight.Expr}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    (resources :
      ResolvedCallResultResources model functionEntry caller
        continuation locals temps initialMemory finalMemory result
        functionExpression arguments argumentTypes resultType
        convention) :
    ClightSemantics.Steps model functionEntry
      (.executing caller
        (Clight.Statement.makeSeq
          [.call (some result) functionExpression arguments])
        continuation locals temps initialMemory)
      ([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
        resources.calleeTraces)
      (.executing caller .skip continuation locals
        (temps.set result resources.resultValue) finalMemory) := by
  clight_steps [resources.classify, resources.evaluateFunction,
    resources.evaluateArguments, resources.findFunction,
    resources.functionType, resources.executeCallee]

/--
Semantic resources for one resolved void call whose lowering has no extracted
argument or function-expression setup statements.
-/
structure ResolvedVoidCallResources
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory)
    (functionExpression : Clight.Expr)
    (arguments : List Clight.Expr)
    (argumentTypes : List Clight.CType)
    (resultType : Clight.CType)
    (convention : Clight.CallingConvention) where
  calledFunction : Clight.Fundef
  functionValue : model.Value
  argumentValues : List model.Value
  calleeTraces : List model.Trace
  classify :
    model.classifyFunction functionExpression.typeOf =
      some (argumentTypes, resultType, convention)
  evaluateFunction :
    ClightSemantics.EvalExpr model locals temps initialMemory
      functionExpression functionValue
  evaluateArguments :
    ClightSemantics.EvalExprList model locals temps initialMemory
      arguments argumentTypes argumentValues
  findFunction :
    model.findFunction functionValue = some calledFunction
  functionType :
    ClightSemantics.fundefType calledFunction =
      .function argumentTypes resultType convention
  executeCallee :
    ClightSemantics.Steps model functionEntry
      (.calling calledFunction argumentValues
        (.call none caller locals temps continuation)
        initialMemory)
      calleeTraces
      (.executing caller .skip continuation
        locals temps finalMemory)

/--
A resolved direct global target supplies every program-lookup and
function-classification field of a void-call resource package.
-/
def ResolvedVoidCallResources.ofGlobalTarget
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {identifier : Clight.Ident}
    {arguments : List Clight.Expr}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    (target :
      ResolvedGlobalCallTarget model locals temps initialMemory identifier
        argumentTypes resultType convention)
    (argumentValues : List model.Value)
    (calleeTraces : List model.Trace)
    (evaluateArguments :
      ClightSemantics.EvalExprList model locals temps initialMemory
        arguments argumentTypes argumentValues)
    (executeCallee :
      ClightSemantics.Steps model functionEntry
        (.calling target.calledFunction argumentValues
          (.call none caller locals temps continuation)
          initialMemory)
        calleeTraces
        (.executing caller .skip continuation
          locals temps finalMemory)) :
    ResolvedVoidCallResources model functionEntry caller continuation
      locals temps initialMemory finalMemory
      (.variable identifier
        (.function argumentTypes resultType convention))
      arguments argumentTypes resultType convention where
  calledFunction := target.calledFunction
  functionValue := target.functionValue
  argumentValues := argumentValues
  calleeTraces := calleeTraces
  classify := target.classify
  evaluateFunction := target.evaluateFunction
  evaluateArguments := evaluateArguments
  findFunction := target.findFunction
  functionType := target.functionType
  executeCallee := executeCallee

theorem ResolvedVoidCallResources.steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {functionExpression : Clight.Expr}
    {arguments : List Clight.Expr}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    (resources :
      ResolvedVoidCallResources model functionEntry caller
        continuation locals temps initialMemory finalMemory
        functionExpression arguments argumentTypes resultType
        convention) :
    ClightSemantics.Steps model functionEntry
      (.executing caller
        (.sequence .skip
          (.call none functionExpression arguments))
        continuation locals temps initialMemory)
      ([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
        resources.calleeTraces)
      (.executing caller .skip continuation
        locals temps finalMemory) := by
  clight_steps [resources.classify, resources.evaluateFunction,
    resources.evaluateArguments, resources.findFunction,
    resources.functionType, resources.executeCallee]

/--
Semantic resources for one resolved non-void call whose result is placed in a
fresh temporary and then assigned through the exact generated l-value.
-/
structure ResolvedCallAssignmentResources
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (initialMemory callMemory finalMemory : model.Memory)
    (result : Clight.Ident)
    (functionExpression : Clight.Expr)
    (arguments : List Clight.Expr)
    (argumentTypes : List Clight.CType)
    (resultType : Clight.CType)
    (convention : Clight.CallingConvention)
    (left : Clight.Expr) where
  calledFunction : Clight.Fundef
  functionValue : model.Value
  resultValue : model.Value
  convertedValue : model.Value
  argumentValues : List model.Value
  calleeTraces : List model.Trace
  block : model.Block
  offset : model.Offset
  bitfield : model.Bitfield
  classify :
    model.classifyFunction functionExpression.typeOf =
      some (argumentTypes, resultType, convention)
  evaluateFunction :
    ClightSemantics.EvalExpr model locals temps initialMemory
      functionExpression functionValue
  evaluateArguments :
    ClightSemantics.EvalExprList model locals temps initialMemory
      arguments argumentTypes argumentValues
  findFunction :
    model.findFunction functionValue = some calledFunction
  functionType :
    ClightSemantics.fundefType calledFunction =
      .function argumentTypes resultType convention
  executeCallee :
    ClightSemantics.Steps model functionEntry
      (.calling calledFunction argumentValues
        (.call (some result) caller locals temps
          (.sequence
            (.assign left (.tempVariable result resultType))
            continuation))
        initialMemory)
      calleeTraces
      (.executing caller .skip
        (.sequence
          (.assign left (.tempVariable result resultType))
          continuation)
        locals (temps.set result resultValue) callMemory)
  evaluateLeft :
    ClightSemantics.EvalLValue model locals
      (temps.set result resultValue) callMemory
      left block offset bitfield
  castResult :
    model.cast resultValue resultType left.typeOf callMemory =
      some convertedValue
  assignResult :
    model.assign left.typeOf callMemory block offset bitfield
      convertedValue finalMemory

/--
A resolved direct global target supplies every program-lookup and
function-classification field of an assignment-call resource package.
-/
def ResolvedCallAssignmentResources.ofGlobalTarget
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory callMemory finalMemory : model.Memory}
    {identifier result : Clight.Ident}
    {arguments : List Clight.Expr}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {left : Clight.Expr}
    (target :
      ResolvedGlobalCallTarget model locals temps initialMemory identifier
        argumentTypes resultType convention)
    (resultValue convertedValue : model.Value)
    (argumentValues : List model.Value)
    (calleeTraces : List model.Trace)
    (block : model.Block)
    (offset : model.Offset)
    (bitfield : model.Bitfield)
    (evaluateArguments :
      ClightSemantics.EvalExprList model locals temps initialMemory
        arguments argumentTypes argumentValues)
    (executeCallee :
      ClightSemantics.Steps model functionEntry
        (.calling target.calledFunction argumentValues
          (.call (some result) caller locals temps
            (.sequence
              (.assign left (.tempVariable result resultType))
              continuation))
          initialMemory)
        calleeTraces
        (.executing caller .skip
          (.sequence
            (.assign left (.tempVariable result resultType))
            continuation)
          locals (temps.set result resultValue) callMemory))
    (evaluateLeft :
      ClightSemantics.EvalLValue model locals
        (temps.set result resultValue) callMemory
        left block offset bitfield)
    (castResult :
      model.cast resultValue resultType left.typeOf callMemory =
        some convertedValue)
    (assignResult :
      model.assign left.typeOf callMemory block offset bitfield
        convertedValue finalMemory) :
    ResolvedCallAssignmentResources model functionEntry caller
      continuation locals temps initialMemory callMemory finalMemory
      result
      (.variable identifier
        (.function argumentTypes resultType convention))
      arguments argumentTypes resultType convention left where
  calledFunction := target.calledFunction
  functionValue := target.functionValue
  resultValue := resultValue
  convertedValue := convertedValue
  argumentValues := argumentValues
  calleeTraces := calleeTraces
  block := block
  offset := offset
  bitfield := bitfield
  classify := target.classify
  evaluateFunction := target.evaluateFunction
  evaluateArguments := evaluateArguments
  findFunction := target.findFunction
  functionType := target.functionType
  executeCallee := executeCallee
  evaluateLeft := evaluateLeft
  castResult := castResult
  assignResult := assignResult

theorem ResolvedCallAssignmentResources.steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory callMemory finalMemory : model.Memory}
    {result : Clight.Ident}
    {functionExpression : Clight.Expr}
    {arguments : List Clight.Expr}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {left : Clight.Expr}
    (resources :
      ResolvedCallAssignmentResources model functionEntry caller
        continuation locals temps initialMemory callMemory finalMemory
        result functionExpression arguments argumentTypes resultType
        convention left) :
    ClightSemantics.Steps model functionEntry
      (.executing caller
        (.sequence
          (.sequence .skip
            (.call (some result) functionExpression arguments))
          (.assign left (.tempVariable result resultType)))
        continuation locals temps initialMemory)
      (model.emptyTrace ::
        ([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
          resources.calleeTraces) ++
        [model.emptyTrace, model.emptyTrace])
      (.executing caller .skip continuation locals
        (temps.set result resources.resultValue) finalMemory) := by
  clight_steps [resources.classify, resources.evaluateFunction,
    resources.evaluateArguments, resources.findFunction,
    resources.functionType, resources.executeCallee,
    resources.evaluateLeft, resources.castResult, resources.assignResult]

/--
Semantic resources for the left-associated `makeseq` produced by a nested
non-void call whose outer result is assigned through a generated l-value.
-/
structure ResolvedSequentialCallAssignmentResources
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (caller : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (initialMemory firstMemory secondCallMemory finalMemory : model.Memory)
    (firstResult : Clight.Ident)
    (firstFunction : Clight.Expr)
    (firstArguments : List Clight.Expr)
    (firstArgumentTypes : List Clight.CType)
    (firstResultType : Clight.CType)
    (firstConvention : Clight.CallingConvention)
    (secondResult : Clight.Ident)
    (secondFunction : Clight.Expr)
    (secondArguments : List Clight.Expr)
    (secondArgumentTypes : List Clight.CType)
    (secondResultType : Clight.CType)
    (secondConvention : Clight.CallingConvention)
    (left : Clight.Expr) where
  first :
    ResolvedCallResultResources model functionEntry caller
      (.sequence
        (.call (some secondResult) secondFunction secondArguments)
        (.sequence
          (.assign left (.tempVariable secondResult secondResultType))
          continuation))
      locals temps initialMemory firstMemory firstResult
      firstFunction firstArguments firstArgumentTypes firstResultType
      firstConvention
  second :
    ResolvedCallAssignmentResources model functionEntry caller
      continuation locals
      (temps.set firstResult first.resultValue)
      firstMemory secondCallMemory finalMemory secondResult
      secondFunction secondArguments secondArgumentTypes secondResultType
      secondConvention left

def ResolvedSequentialCallAssignmentResources.traces
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory firstMemory secondCallMemory finalMemory : model.Memory}
    {firstResult : Clight.Ident}
    {firstFunction : Clight.Expr}
    {firstArguments : List Clight.Expr}
    {firstArgumentTypes : List Clight.CType}
    {firstResultType : Clight.CType}
    {firstConvention : Clight.CallingConvention}
    {secondResult : Clight.Ident}
    {secondFunction : Clight.Expr}
    {secondArguments : List Clight.Expr}
    {secondArgumentTypes : List Clight.CType}
    {secondResultType : Clight.CType}
    {secondConvention : Clight.CallingConvention}
    {left : Clight.Expr}
    (resources :
      ResolvedSequentialCallAssignmentResources model functionEntry caller
        continuation locals temps initialMemory firstMemory secondCallMemory
        finalMemory firstResult firstFunction firstArguments
        firstArgumentTypes firstResultType firstConvention secondResult
        secondFunction secondArguments secondArgumentTypes secondResultType
        secondConvention left) :
    List model.Trace :=
  [model.emptyTrace, model.emptyTrace] ++
    ([model.emptyTrace, model.emptyTrace, model.emptyTrace] ++
      resources.first.calleeTraces) ++
    [model.emptyTrace, model.emptyTrace] ++
      resources.second.calleeTraces ++
    [model.emptyTrace, model.emptyTrace]

theorem ResolvedSequentialCallAssignmentResources.steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {caller : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {initialMemory firstMemory secondCallMemory finalMemory : model.Memory}
    {firstResult : Clight.Ident}
    {firstFunction : Clight.Expr}
    {firstArguments : List Clight.Expr}
    {firstArgumentTypes : List Clight.CType}
    {firstResultType : Clight.CType}
    {firstConvention : Clight.CallingConvention}
    {secondResult : Clight.Ident}
    {secondFunction : Clight.Expr}
    {secondArguments : List Clight.Expr}
    {secondArgumentTypes : List Clight.CType}
    {secondResultType : Clight.CType}
    {secondConvention : Clight.CallingConvention}
    {left : Clight.Expr}
    (resources :
      ResolvedSequentialCallAssignmentResources model functionEntry caller
        continuation locals temps initialMemory firstMemory secondCallMemory
        finalMemory firstResult firstFunction firstArguments
        firstArgumentTypes firstResultType firstConvention secondResult
        secondFunction secondArguments secondArgumentTypes secondResultType
        secondConvention left) :
    ClightSemantics.Steps model functionEntry
      (.executing caller
        (Clight.Statement.makeSeq [
          .call (some firstResult) firstFunction firstArguments,
          .call (some secondResult) secondFunction secondArguments,
          .assign left (.tempVariable secondResult secondResultType)
        ])
        continuation locals temps initialMemory)
      resources.traces
      (.executing caller .skip continuation locals
        ((temps.set firstResult resources.first.resultValue).set
          secondResult resources.second.resultValue)
        finalMemory) := by
  clight_steps [resources.first.steps, resources.second.classify,
    resources.second.evaluateFunction, resources.second.evaluateArguments,
    resources.second.findFunction, resources.second.functionType,
    resources.second.executeCallee, resources.second.evaluateLeft,
    resources.second.castResult, resources.second.assignResult]

end LeanCodegen.EmitC.GeneratedMainSimulation

namespace LeanCodegen.EmitC.RuntimeRefinement

open LeanCodegen.CompCert.V318


/--
One complete execution of an internal Clight callee, reusable for every
generated caller function and continuation.
-/
structure InternalCalleeExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (headerFunction : Clight.Function)
    (targetValue resultValue : model.Value)
    (result : Clight.Ident)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (targetMemory resultMemory : model.Memory) : Type where
  traces : List model.Trace
  execute :
    ∀ (caller : Clight.Function)
      (continuation : ClightSemantics.Continuation model),
      ClightSemantics.Steps model functionEntry
        (.calling (.internal headerFunction) [targetValue]
          (.call (some result) caller targetLocals targetTemps
            continuation)
          targetMemory)
        traces
        (.executing caller .skip continuation targetLocals
          (targetTemps.set result resultValue) resultMemory)

universe u

end LeanCodegen.EmitC.RuntimeRefinement

/-!
### Resolution of external Clight functions

This module contains the target-model resources shared by direct calls to
external functions: global-symbol lookup, function-value loading, and
recovery of the exact external fundef.
-/

namespace LeanCodegen.EmitC.ExternalFunctionExecution

open LeanCodegen.CompCert.V318

/-- One global external-function resolution at a fixed memory state. -/
structure Resolution
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (memory : model.Memory)
    (identifier : Clight.Ident)
    (argumentTypes : List Clight.CType)
    (resultType : Clight.CType)
    (convention : Clight.CallingConvention)
    (external : Clight.ExternalFunction) : Type where
  block : model.Block
  value : model.Value
  localAbsent :
    locals identifier = none
  symbol :
    model.findSymbol identifier = some block
  dereference :
    model.dereference
      (.function argumentTypes resultType convention)
      memory block model.zeroOffset model.fullBitfield value
  findFunction :
    model.findFunction value =
      some (.external external argumentTypes resultType convention)

theorem Resolution.evaluation
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {memory : model.Memory}
    {identifier : Clight.Ident}
    {argumentTypes : List Clight.CType}
    {resultType : Clight.CType}
    {convention : Clight.CallingConvention}
    {external : Clight.ExternalFunction}
    (resolution :
      Resolution model locals memory identifier argumentTypes
        resultType convention external)
    (temps : ClightSemantics.TempEnvironment model) :
    ClightSemantics.EvalExpr model locals temps memory
      (.variable identifier
        (.function argumentTypes resultType convention))
      resolution.value :=
  .lvalue
    (.global resolution.localAbsent resolution.symbol)
    resolution.dereference

end LeanCodegen.EmitC.ExternalFunctionExecution

/-!
### Internal Clight1 function execution

Clight1 allocates parameters and source locals in memory. Consequently an
internal call has three distinct memory points:

* caller memory before function entry;
* body memory after allocation and parameter stores;
* caller memory after local blocks are freed.

The post-`SimplLocals` helper proofs can collapse these points because their
parameters are temporaries. This module retains them explicitly and provides
the common single-return and call-then-return control-flow proofs needed by
source-stage runtime-header functions.
-/

namespace LeanCodegen.EmitC.Clight1.InternalExecution

open LeanCodegen.CompCert.V318

abbrev InternalFunctionResolution :=
  InternalFunctionExecution.Resolution

/-- A parameter or source local read from its exact Clight1 memory block. -/
structure LocalRead
    (model : ClightSemantics.Model)
    (locals : ClightSemantics.LocalEnvironment model)
    (memory : model.Memory)
    (identifier : Clight.Ident)
    (type : Clight.CType)
    (value : model.Value) : Type where
  block : model.Block
  lookup :
    locals identifier = some (block, type)
  dereference :
    model.dereference type memory block model.zeroOffset
      model.fullBitfield value

theorem LocalRead.evaluation
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {identifier : Clight.Ident}
    {type : Clight.CType}
    {value : model.Value}
    (read : LocalRead model locals memory identifier type value) :
    ClightSemantics.EvalExpr model locals temps memory
      (.variable identifier type) value :=
  .lvalue (.local read.lookup) read.dereference

/-- One memory-bound parameter evaluated as a singleton call argument. -/
theorem LocalRead.singletonArgument
    {model : ClightSemantics.Model}
    {locals : ClightSemantics.LocalEnvironment model}
    {temps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {identifier : Clight.Ident}
    {type : Clight.CType}
    {value castValue : model.Value}
    (read : LocalRead model locals memory identifier type value)
    (cast :
      model.cast value type type memory = some castValue) :
    ClightSemantics.EvalExprList model locals temps memory
      [.variable identifier type] [type] [castValue] :=
  .cons read.evaluation cast .nil

/--
Execution of a source-stage internal function whose body is one value return.
-/
structure UnaryReturnExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (expression : Clight.Expr)
    (argument expressionValue returnValue : model.Value)
    (initialMemory bodyMemory finalMemory : model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  entry :
    functionEntry function [argument] initialMemory
      locals temps bodyMemory
  evaluation :
    ClightSemantics.EvalExpr model locals temps bodyMemory
      expression expressionValue
  returnCast :
    model.cast expressionValue expression.typeOf function.returnType
        bodyMemory =
      some returnValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals)
      bodyMemory finalMemory

section UnaryReturn

/-! The steps and callee of one `UnaryReturnExecution` share its arguments. -/

variable
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {expression : Clight.Expr}
    {argument expressionValue returnValue : model.Value}
    {initialMemory bodyMemory finalMemory : model.Memory}
    (execution :
      UnaryReturnExecution model functionEntry function expression
        argument expressionValue returnValue initialMemory bodyMemory
        finalMemory)
    (body : function.body = .return (some expression))
    (caller : Clight.Function) (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)

include execution body in
theorem UnaryReturnExecution.steps (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal function) [argument]
        (.call (some result) caller callerLocals callerTemps continuation)
        initialMemory)
      [model.emptyTrace, model.emptyTrace, model.emptyTrace]
      (.executing caller .skip continuation callerLocals
        (callerTemps.set result returnValue) finalMemory) := by
  clight_steps [execution.entry, body, execution.evaluation,
    execution.returnCast, execution.freeLocals]

include execution body in
/-- Package a source-stage unary return independently of its caller. -/
def UnaryReturnExecution.callee :
    RuntimeRefinement.InternalCalleeExecution model functionEntry function
      argument returnValue result callerLocals callerTemps initialMemory
      finalMemory where
  traces := [model.emptyTrace, model.emptyTrace, model.emptyTrace]
  execute := fun caller continuation =>
    execution.steps body caller result callerLocals callerTemps continuation

end UnaryReturn

/--
One source-stage function entered with the argument list `arguments` whose body calls an
internal function, stores the result in a compiler temporary, and returns an expression over
that temporary. `BinaryCallReturnExecution` is the case of two arguments.
-/
structure CallReturnExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function calleeFunction : Clight.Function)
    (arguments callArgumentValues : List model.Value)
    (calleeResult resultValue : model.Value)
    (resultTemporary : Clight.Ident)
    (functionExpression : Clight.Expr)
    (argumentExpressions : List Clight.Expr)
    (argumentTypes : List Clight.CType)
    (calleeResultType : Clight.CType)
    (returnExpression : Clight.Expr)
    (initialMemory bodyMemory callMemory finalMemory : model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  entry :
    functionEntry function arguments initialMemory
      locals temps bodyMemory
  classify :
    model.classifyFunction functionExpression.typeOf =
      some
        (argumentTypes, calleeResultType,
          Clight.defaultCallingConvention)
  functionValue : model.Value
  evaluateFunction :
    ClightSemantics.EvalExpr model locals temps bodyMemory
      functionExpression functionValue
  evaluateArguments :
    ClightSemantics.EvalExprList model locals temps bodyMemory
      argumentExpressions argumentTypes callArgumentValues
  findFunction :
    model.findFunction functionValue =
      some (.internal calleeFunction)
  functionType :
    ClightSemantics.functionType calleeFunction =
      .function argumentTypes calleeResultType
        Clight.defaultCallingConvention
  calleeTraces : List model.Trace
  executeCallee :
    ∀ (continuation : ClightSemantics.Continuation model),
      ClightSemantics.Steps model functionEntry
        (.calling (.internal calleeFunction) callArgumentValues
          (.call (some resultTemporary) function locals temps continuation)
          bodyMemory)
        calleeTraces
        (.executing function .skip continuation locals
          (temps.set resultTemporary calleeResult) callMemory)
  returnExpressionValue : model.Value
  returnEvaluation :
    ClightSemantics.EvalExpr model locals
      (temps.set resultTemporary calleeResult) callMemory
      returnExpression returnExpressionValue
  returnCast :
    model.cast returnExpressionValue returnExpression.typeOf
        function.returnType callMemory =
      some resultValue
  freeLocals :
    model.freeLocals (model.blocksOfLocals locals)
      callMemory finalMemory

section CallReturn

/-! The traces, steps and callee of one `CallReturnExecution` share its arguments. -/

variable
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function calleeFunction : Clight.Function}
    {arguments callArgumentValues : List model.Value}
    {calleeResult resultValue : model.Value}
    {resultTemporary : Clight.Ident}
    {functionExpression : Clight.Expr}
    {argumentExpressions : List Clight.Expr}
    {argumentTypes : List Clight.CType}
    {calleeResultType : Clight.CType}
    {returnExpression : Clight.Expr}
    {initialMemory bodyMemory callMemory finalMemory : model.Memory}
    (execution :
      CallReturnExecution model functionEntry function calleeFunction
        arguments callArgumentValues calleeResult resultValue
        resultTemporary functionExpression argumentExpressions argumentTypes
        calleeResultType returnExpression initialMemory bodyMemory
        callMemory finalMemory)

def CallReturnExecution.traces :
    List model.Trace :=
  model.emptyTrace ::
    model.emptyTrace ::
      ((model.emptyTrace :: execution.calleeTraces) ++
        model.emptyTrace :: [model.emptyTrace, model.emptyTrace])

variable
    (body :
      function.body =
        .sequence
          (.call (some resultTemporary) functionExpression argumentExpressions)
          (.return (some returnExpression)))
    (caller : Clight.Function) (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)

include body in
/-- The steps of a `CallReturnExecution`, for every argument list `arguments`: from the call of
its function to the return of the result `resultValue` to the caller. -/
theorem CallReturnExecution.steps (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal function) arguments
        (.call (some result) caller callerLocals callerTemps continuation)
        initialMemory)
      execution.traces
      (.executing caller .skip continuation callerLocals
        (callerTemps.set result resultValue) finalMemory) := by
  clight_steps [execution.entry, body, execution.classify,
    execution.evaluateFunction, execution.evaluateArguments,
    execution.findFunction, execution.functionType,
    execution.executeCallee, execution.returnEvaluation,
    execution.returnCast, execution.freeLocals]

/-- Package a source-stage call-return helper of one argument `outerArgument` independently of
its caller. -/
def CallReturnExecution.callee {outerArgument : model.Value}
    (execution :
      CallReturnExecution model functionEntry function calleeFunction
        [outerArgument] callArgumentValues calleeResult resultValue
        resultTemporary functionExpression argumentExpressions argumentTypes
        calleeResultType returnExpression initialMemory bodyMemory
        callMemory finalMemory)
    (body :
      function.body =
        .sequence
          (.call (some resultTemporary) functionExpression argumentExpressions)
          (.return (some returnExpression)))
    (result : Clight.Ident) (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model) :
    RuntimeRefinement.InternalCalleeExecution model functionEntry function
      outerArgument resultValue result callerLocals callerTemps initialMemory
      finalMemory where
  traces := execution.traces
  execute := fun caller continuation =>
    execution.steps body caller result callerLocals callerTemps continuation

end CallReturn

/-- One complete execution of a two-argument internal Clight1 function. -/
structure BinaryInternalCalleeExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (firstValue secondValue resultValue : model.Value)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory) : Type where
  traces : List model.Trace
  execute :
    ∀ (caller : Clight.Function)
      (continuation : ClightSemantics.Continuation model),
      ClightSemantics.Steps model functionEntry
        (.calling (.internal function) [firstValue, secondValue]
          (.call (some result) caller callerLocals callerTemps
            continuation)
          initialMemory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set result resultValue) finalMemory)

/--
A source-stage binary function that calls one internal function, stores its
result in a compiler temporary, and returns an expression over that result: the
`CallReturnExecution` at the arguments `[firstArgument, secondArgument]`.
-/
abbrev BinaryCallReturnExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function calleeFunction : Clight.Function)
    (firstArgument secondArgument : model.Value)
    (callArgumentValues : List model.Value)
    (calleeResult resultValue : model.Value)
    (resultTemporary : Clight.Ident)
    (functionExpression : Clight.Expr)
    (argumentExpressions : List Clight.Expr)
    (argumentTypes : List Clight.CType)
    (calleeResultType : Clight.CType)
    (returnExpression : Clight.Expr)
    (initialMemory bodyMemory callMemory finalMemory : model.Memory) : Type :=
  CallReturnExecution model functionEntry function calleeFunction
    [firstArgument, secondArgument] callArgumentValues calleeResult resultValue
    resultTemporary functionExpression argumentExpressions argumentTypes calleeResultType
    returnExpression initialMemory bodyMemory callMemory finalMemory

section BinaryCallReturn

/-! The callee of one `BinaryCallReturnExecution`, from `CallReturnExecution.traces` and
`CallReturnExecution.steps`. -/

variable
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function calleeFunction : Clight.Function}
    {firstArgument secondArgument : model.Value}
    {callArgumentValues : List model.Value}
    {calleeResult resultValue : model.Value}
    {resultTemporary : Clight.Ident}
    {functionExpression : Clight.Expr}
    {argumentExpressions : List Clight.Expr}
    {argumentTypes : List Clight.CType}
    {calleeResultType : Clight.CType}
    {returnExpression : Clight.Expr}
    {initialMemory bodyMemory callMemory finalMemory : model.Memory}
    (execution :
      BinaryCallReturnExecution model functionEntry function calleeFunction
        firstArgument secondArgument callArgumentValues calleeResult
        resultValue resultTemporary functionExpression argumentExpressions
        argumentTypes calleeResultType returnExpression initialMemory
        bodyMemory callMemory finalMemory)

variable
    (body :
      function.body =
        .sequence
          (.call (some resultTemporary) functionExpression argumentExpressions)
          (.return (some returnExpression)))
    (caller : Clight.Function) (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)

include body in
/-- Package a binary source-stage helper independently of its caller. -/
def BinaryCallReturnExecution.callee :
    BinaryInternalCalleeExecution model functionEntry function
      firstArgument secondArgument resultValue result callerLocals
      callerTemps initialMemory finalMemory where
  traces := execution.traces
  execute := fun caller continuation =>
    execution.steps body caller result callerLocals callerTemps continuation

end BinaryCallReturn

end LeanCodegen.EmitC.Clight1.InternalExecution

/-!
### Assembled-program resolution of internal functions

This module connects the shared assembled CompCert global-environment
certificate to the neutral internal-function execution interface. Runtime
domains only need to provide membership of their exact function definition in
the assembled program.
-/

namespace LeanCodegen.EmitC.InternalFunctionProgram

open LeanCodegen.CompCert.V318

/-- Resolve any certified assembled internal function. -/
def resolveInternal
    {model : ClightSemantics.Model}
    {program : Clight.ProgramInput}
    {memory : model.Memory}
    (environment :
      LeanObjectTagClight.ProgramGlobalEnvironment model program memory)
    {identifier : Clight.Ident}
    {type : Clight.CType}
    {function : Clight.Function}
    (functionType :
      ClightSemantics.functionType function = type)
    (member :
      (identifier, .function (.internal function)) ∈
        program.definitions)
    (locals : ClightSemantics.LocalEnvironment model)
    (localAbsent : locals identifier = none) :
    InternalFunctionExecution.Resolution model locals memory identifier
      type function :=
  environment.resolveInternal locals identifier type function
    localAbsent functionType member

end LeanCodegen.EmitC.InternalFunctionProgram
