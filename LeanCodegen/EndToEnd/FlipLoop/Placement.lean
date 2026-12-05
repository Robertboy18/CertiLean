/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.LoopParameters
import LeanCodegen.EndToEnd.FlipLoop.Certificate
import LeanCodegen.Simulation.Concrete.SelfTail.Let
import LeanCodegen.EndToEnd.Target

/-!
# The emitted placement of `flipLoop` and its self tail call

`function.declaration`, the internalized declaration of `flipLoop` that the pipeline run
`evaluation` records, has the body `code` (`value_eq`, checked by the kernel):

```
cases b : UInt8
| Bool.false => return x
| Bool.true => let _x.3 := 0; let _x.4 := flipLoop _x.3 x; return _x.4
```

* `placement` places that body in its lowered C function `lowered`: nothing precedes `_start`,
  as both parameters are ordinary C parameters.
* `site` is the `SelfTailSite` of the call `flipLoop _x.3 x`: the emitter selects
  it as a self tail call, assigns only `b` (the second argument is `x` itself), and takes the
  branch without temporaries. Every field is computed by the kernel.
* `programEnvironment` is the complete-program environment of the generated function.
-/

namespace LeanCodegen.EndToEnd.FlipLoop

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EndToEnd.LoopParameters

noncomputable section

/-! ## The body of `flipLoop` -/

/-- The internalized declaration of `flipLoop`. -/
abbrev declaration : Decl .impure :=
  function.declaration

/-- The internalized `let` of the literal `_x.3 := 0`. -/
abbrev literalLet : LetDecl .impure where
  fvarId := uniqFVarId 3
  binderName := .num `_x 3
  type := uint8
  value := .lit (.uint8 0)

/-- The arguments `_x.3` and `x` of the self call. -/
abbrev tailArguments : Array (Arg .impure) :=
  #[.fvar (uniqFVarId 3), .fvar (uniqFVarId 2)]

/-- The internalized `let` of the self call `_x.4 := flipLoop _x.3 x`. -/
abbrev tailLet : LetDecl .impure where
  fvarId := uniqFVarId 4
  binderName := .num `_x 4
  type := uint8
  value := .fap ``flipLoop tailArguments

/-- The arm of `true`: the literal, the self call, and the return of its result. -/
abbrev trueArm : Code .impure :=
  .let literalLet (.let tailLet (.return (uniqFVarId 4)))

/-- The impure LCNF body of `flipLoop`. -/
abbrev code : Code .impure :=
  .cases
    (.mk ``UInt8 uint8 (uniqFVarId 1)
      ⟨[.ctorAlt (constructor ``Bool.false 0) (.return (uniqFVarId 2)),
        .ctorAlt (constructor ``Bool.true 1) trueArm]⟩)

codegen_certificate value_eq (declaration := declaration)

/-- The emitter context inside `flipLoop`. -/
abbrev directContext : Direct.Context :=
  FunctionContext.forDeclaration (resolved.context runtime) declaration

/-- The C names and modes the emitter resolves for `flipLoop`. -/
def information : Direct.FunctionInfo :=
  okValue (Direct.requireFunction (resolved.context runtime) declaration.name)
    (by decide +kernel)

codegen_certificate requireFunction_eq (declaration := declaration)

codegen_certificate definition_eq (declaration := declaration)
    (definition := function.definition)

codegen_certificate declaration_mem (declaration := declaration) (function := function)

codegen_certificate lowered_eq (function := function)

/-! ## The emitted placement -/

/-- The lowering of `flipLoop`'s parameter list from the string table it is lowered with. -/
def parameterLowering : List (Clight.Ident × Clight.CType) × ToClight.State :=
  okValue
    ((function.definition.parameters.mapM (ToClight.addParameter clightContext)).run
      { stringTable := function.stringTable })
    (by decide +kernel)

/-- The lowering state at `_start` of `flipLoop`: the two parameters are the only locals. -/
abbrev startState : ToClight.State :=
  parameterLowering.2

/-- The Surface-C body the emitter produces for `flipLoop`. -/
def emittedBody : Surface.Statement :=
  okValue (Direct.emitCode directContext code) (by decide +kernel)

/-- The checked Clight lowering of `flipLoop`'s body at `_start`. -/
def bodyLowering : List Clight.Statement × ToClight.State :=
  okValue ((ToClight.lowerStatements clightContext [emittedBody]).run startState)
    (by decide +kernel)

/-- The emitted placement of `flipLoop`'s body inside its lowered C function: nothing precedes
`_start`, as both parameters are ordinary C parameters. -/
def placement {model : ClightSemantics.Model}
    (continuation : ClightSemantics.Continuation model) :
    EmittedFunctionStartPlacement directContext code clightContext lowered
      continuation where
  definition := function.definition
  stringTable := function.stringTable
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

/-- The emitted function of `flipLoop`, with the emission and placement data from which its
separation from runtime helper names is derived. -/
def functionNames
    (runtime : Concrete.Runtime.Interface)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel checked runtime)
      (clightContext := LP64ClightContext.context)
      directContext lowered.function where
  code := code
  lowered := lowered
  continuation := continuation
  placement := placement continuation
  function_eq := rfl
  baseContext := resolved.context FlipLoop.runtime
  declaration := declaration
  info := information
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := requireFunction_eq
  active := by decide +kernel
  value_eq := value_eq
  emission := definition_eq

/--
The complete-program environment of `flipLoop`'s generated function: `checked` is the program
of `programCertificate`, the emitter context is the one of `declaration`, and `functionNames`.
-/
def programEnvironment
    (runtime : Concrete.Runtime.Interface)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
    ErasedLetProgramEnvironment programCertificate checked
      runtime declaration directContext lowered.function :=
  ⟨checked_input, rfl, functionNames runtime continuation⟩

/-! ## The self tail call -/

/-- The emitter assigns only `b`, to `_x.3`: the second argument of the call is `x` itself. -/
theorem selfTailAssignedPairs_eq :
    selfTailAssignedPairs directContext tailArguments = [(bParameter, .fvar (uniqFVarId 3))] := by
  kernel_rfl

/--
**The self tail call of `flipLoop`.** The emitter selects `let _x.4 := flipLoop _x.3 x;
return _x.4` as a self tail call, assigns `b` to `_x.3` without a temporary, and jumps to
`_start`.
-/
def site : SelfTailSite directContext tailLet (.return (uniqFVarId 4)) where
  argumentArray := tailArguments
  value_eq := by kernel_rfl
  selected := by decide +kernel
  noOverwrite := by decide +kernel
  stable := by
    rw [selfTailAssignedPairs_eq]
    exact
      ((NameReadiness.certifyJumpCNamesStable directContext [bParameter]
        [.fvar (uniqFVarId 3)]).get (by decide +kernel)).down
  typesReady := by
    rw [selfTailAssignedPairs_eq]
    exact .fvar uint8 .uint8 (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) .nil

end

end LeanCodegen.EndToEnd.FlipLoop
