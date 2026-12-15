/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.LoopParameters
import CertiLean.EndToEnd.ShiftLoop.Certificate
import CertiLean.EndToEnd.Target
import CertiLean.Simulation.Concrete.SelfTail.Let

/-!
# The emitted placement of `shiftLoop` and its self tail call

`function.declaration`, the internalized declaration of `shiftLoop` that the pipeline run
`evaluation` records, has the body `code` (`value_eq`, checked by the kernel):

```
cases b : UInt8
| Bool.false => return x
| Bool.true => let _x.4 := 0; let _x.5 := shiftLoop _x.4 y y; return _x.5
```

* `placement` places that body in its lowered C function `lowered`: nothing precedes `_start`,
  as the three parameters are ordinary C parameters.
* `site` is the `SelfTailSite` of the call `shiftLoop _x.4 y y`: the emitter
  selects it as a self tail call, assigns `b` and `x` (the third argument is `y` itself), and
  takes the branch without temporaries, as no assignment overwrites a parameter that a later
  argument reads. Every field is computed by the kernel.
* `programEnvironment` is the complete-program environment of the generated function.
-/

namespace CertiLean.EndToEnd.ShiftLoop

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd.LoopParameters

noncomputable section

/-! ## The body of `shiftLoop` -/

/-- The internalized declaration of `shiftLoop`. -/
certilean_certificate declaration

/-- The parameter `y` of `shiftLoop`. -/
abbrev yParameter : Param .impure :=
  parameter 3 (.num `y 3) uint8

/-- The internalized `let` of the literal `_x.4 := 0`. -/
abbrev literalLet : LetDecl .impure where
  fvarId := uniqFVarId 4
  binderName := .num `_x 4
  type := uint8
  value := .lit (.uint8 0)

/-- The arguments `_x.4`, `y` and `y` of the self call. -/
abbrev tailArguments : Array (Arg .impure) :=
  #[.fvar (uniqFVarId 4), .fvar (uniqFVarId 3), .fvar (uniqFVarId 3)]

/-- The internalized `let` of the self call `_x.5 := shiftLoop _x.4 y y`. -/
abbrev tailLet : LetDecl .impure where
  fvarId := uniqFVarId 5
  binderName := .num `_x 5
  type := uint8
  value := .fap ``shiftLoop tailArguments

/-- The arm of `true`: the literal, the self call, and the return of its result. -/
abbrev trueArm : Code .impure :=
  .let literalLet (.let tailLet (.return (uniqFVarId 5)))

/-- The impure LCNF body of `shiftLoop`: the recorded loop body `loopCode` with the arm `trueArm` on
`true`. -/
abbrev code : Code .impure :=
  loopCode trueArm

certilean_certificate value_eq (declaration := declaration)

/-- The emitter context inside `shiftLoop`. -/
certilean_certificate directContext (declaration := declaration)

/-- The C names and modes the emitter resolves for `shiftLoop`. -/
certilean_certificate information

certilean_certificate requireFunction_eq (declaration := declaration)

certilean_certificate definition_eq (declaration := declaration)
    (definition := function.definition)

certilean_certificate declaration_mem (declaration := declaration) (function := function)

certilean_certificate lowered_eq (function := function)

/-! ## The emitted placement -/

/-- The lowering of `shiftLoop`'s parameter list from the string table it is lowered with. -/
certilean_certificate parameterLowering (definition := function.definition)
    (stringTable := function.stringTable)

/-- The lowering state at `_start` of `shiftLoop`: the three parameters are the only locals. -/
certilean_certificate startState

/-- The Surface-C body the emitter produces for `shiftLoop`. -/
certilean_certificate body (name := emittedBody)

/-- The checked Clight lowering of `shiftLoop`'s body at `_start`. -/
certilean_certificate bodyLowering (body := emittedBody)

/-- The emitted placement of `shiftLoop`'s body inside its lowered C function: nothing precedes
`_start`, as the three parameters are ordinary C parameters. -/
certilean_certificate placement (definition := function.definition)
    (stringTable := function.stringTable) (body := emittedBody)

/-- The emitted function of `shiftLoop`, with the emission and placement data from which its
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
  baseContext := resolved.context ShiftLoop.runtime
  declaration := declaration
  info := information
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := requireFunction_eq
  active := by decide +kernel
  value_eq := value_eq
  emission := definition_eq

/--
The complete-program environment of `shiftLoop`'s generated function: `checked` is the program
of `certified`, the emitter context is the one of `declaration`, and `functionNames`.
-/
certilean_certificate programEnvironment (declaration := declaration)

/-! ## The self tail call -/

/-- The emitter assigns `b` to `_x.4` and `x` to `y`: the third argument of the call is `y`
itself. -/
theorem selfTailAssignedPairs_eq :
    selfTailAssignedPairs directContext tailArguments =
      [(bParameter, .fvar (uniqFVarId 4)), (xParameter, .fvar (uniqFVarId 3))] := by
  kernel_rfl

/--
**The self tail call of `shiftLoop`.** The emitter selects `let _x.5 := shiftLoop _x.4 y y;
return _x.5` as a self tail call, assigns `b` to `_x.4` and `x` to `y` without temporaries, and
jumps to `_start`.
-/
def site : SelfTailSite directContext tailLet (.return (uniqFVarId 5)) where
  argumentArray := tailArguments
  value_eq := by kernel_rfl
  selected := by decide +kernel
  noOverwrite := by decide +kernel
  stable := by
    rw [selfTailAssignedPairs_eq]
    exact
      ((NameReadiness.certifyJumpCNamesStable directContext [bParameter, xParameter]
        [.fvar (uniqFVarId 4), .fvar (uniqFVarId 3)]).get (by decide +kernel)).down
  typesReady := by
    rw [selfTailAssignedPairs_eq]
    exact .fvar uint8 .uint8 (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
      (.fvar uint8 .uint8 (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) .nil)
  voidErased := selfTailVoidErased_of_check (by decide +kernel)

end

end CertiLean.EndToEnd.ShiftLoop
