/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all Lean.Compiler.LCNF.Types
import all CertiLeanExamples.FlipLoop.Certificate
import all CertiLeanExamples.LoopParameters
public import CertiLeanExamples.LoopParameters
public import CertiLeanExamples.FlipLoop.Certificate
public import CertiLean.Simulation.Concrete.SelfTail.Let
public import CertiLean.EndToEnd.Target
public import CertiLean.Simulation.Concrete.Body.SelfTailCheck

/-!
# The emitted placement of `flipLoop` and its self tail call

`function.declaration`, the internalized declaration of `flipLoop` that the pipeline run
`evaluation` records, has the body `loopCode trueArm` (`value_eq`, checked by the kernel):

```
cases b : UInt8
| Bool.false => return x
| Bool.true => let _x.3 := 0; let _x.4 := flipLoop _x.3 x; return _x.4
```

* `placement` places that body in its lowered C function `lowered`: nothing precedes `_start`,
  as both parameters are ordinary C parameters.
* `site` is the `SelfTailSite` of the call `flipLoop _x.3 x`: the emitter selects it as a self
  tail call, assigns only `b` (the second argument is `x` itself), and takes the branch without
  temporaries. `SelfTailSite.ofCheck` builds it from `selfTailCheck`, which the kernel decides.
* `programEnvironment` is the complete-program environment of the generated function.
-/

@[expose] public section

namespace CertiLean.EndToEnd.FlipLoop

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

/-! ## The body of `flipLoop` -/

/-- The internalized declaration of `flipLoop`. -/
certilean_certificate declaration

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

certilean_certificate value_eq (declaration := declaration) (code := loopCode trueArm)

/-- The emitter context inside `flipLoop`. -/
certilean_certificate directContext (declaration := declaration)

/-- The C names and modes the emitter resolves for `flipLoop`. -/
certilean_certificate information

certilean_certificate requireFunction_eq (declaration := declaration)

certilean_certificate definition_eq (declaration := declaration)
    (definition := function.definition)

certilean_certificate declaration_mem (declaration := declaration) (function := function)

certilean_certificate lowered_eq (function := function)

/-! ## The emitted placement -/

/-- The lowering of `flipLoop`'s parameter list from the string table it is lowered with. -/
certilean_certificate parameterLowering (definition := function.definition)
    (stringTable := function.stringTable)

/-- The lowering state at `_start` of `flipLoop`: the two parameters are the only locals. -/
certilean_certificate startState

/-- The Surface-C body the emitter produces for `flipLoop`. -/
certilean_certificate body (name := emittedBody) (code := loopCode trueArm)

/-- The checked Clight lowering of `flipLoop`'s body at `_start`. -/
certilean_certificate bodyLowering (body := emittedBody)

/-- The emitted placement of `flipLoop`'s body inside its lowered C function: nothing precedes
`_start`, as both parameters are ordinary C parameters. -/
certilean_certificate placement (definition := function.definition)
    (stringTable := function.stringTable) (body := emittedBody) (code := loopCode trueArm)

certilean_certificate functionNames (code := loopCode trueArm) (declaration := declaration)

/--
The complete-program environment of `flipLoop`'s generated function: `checked` is the program
of `programCertificate`, the emitter context is the one of `declaration`, and `functionNames`.
-/
certilean_certificate programEnvironment (declaration := declaration)

/-! ## The self tail call -/

/--
**The self tail call of `flipLoop`.** The emitter selects `let _x.4 := flipLoop _x.3 x;
return _x.4` as a self tail call, assigns `b` to `_x.3` without a temporary, and jumps to
`_start`.
-/
def site : SelfTailSite directContext tailLet (.return (uniqFVarId 4)) :=
  SelfTailSite.ofCheck (by decide +kernel)

end

end CertiLean.EndToEnd.FlipLoop
