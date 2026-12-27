/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all CertiLean.Tactic.Certify.Reduction
import all CertiLeanExamples.ShiftLoop.Source
public meta import CertiLeanExamples.ShiftLoop.Source
public meta import CertiLean.EndToEnd.Evaluation
public import CertiLeanExamples.ShiftLoop.Source
public import CertiLean.Tactic.Certify.Certificate

/-!
# The checked complete program generated for `shiftLoop`

`evaluation` is the run of the pipeline on `recording`, the data recorded in
`CertiLeanExamples.ShiftLoop.Source`, under the pinned LP64 configuration `Config.lp64`; the kernel checks
`evaluation_eq : evaluate Config.lp64 recording = .ok evaluation`, and `valid` gives the facts of
every stage. From them:

* `translationUnit`, the function-section, file-envelope and translation-unit certificates for
  `output`, the C file the transparent emitter produces for the module;
* `checks`, the checks `evaluate` does not compute: the typed sections `sections` render to the
  initialization text of `recording`, and the lowered names are fresh for the LP64 prelude;
* `programCertificate`, the `Program.Certificate` of the whole file with the shared LP64 header
  `Config.lp64Facts.header`, and `checked`, its program with the checked composite environment
  of the header;
* `function`, the emitted C function, with its Clight lowering `lowered`, and `lookup_identifier`:
  the checked program defines it under the identifier of its C name.

The C function `output` defines for `shiftLoop` (declared `LEAN_EXPORT`) is

```
uint8_t lp_certiLean_CertiLean_EndToEnd_ShiftLoop_shiftLoop(uint8_t v_b_1_, uint8_t v_x_2_, uint8_t v_y_3_){
_start:
{
if (v_b_1_ == 0)
{
return v_x_2_;
}
else
{
uint8_t v___x_4_;
v___x_4_ = 0;
v_b_1_ = v___x_4_;
v_x_2_ = v_y_3_;
goto _start;
}
}
}
```

so the self tail call is the store of the new values of `b` and `x` into their parameters and the
jump to the function's `_start` label, in the same frame; `y` is passed unchanged and is not
assigned.

Each computation is evaluated by the kernel (`decide +kernel`, `kernel_eval`); no emitter run
occurs in this module.
-/

@[expose] public section

namespace CertiLean.EndToEnd.ShiftLoop

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC

certilean_certificate declarationNames

noncomputable section

kernel_eval evaluation : Evaluation := evaluate Config.lp64 recording

certilean_certificate valid

certilean_certificate resolved

certilean_certificate runtime

certilean_certificate output

certilean_certificate translationUnit (moduleName := recording.moduleName)
    (declarationNames := recording.declarationNames) (context := Config.lp64.context)

certilean_certificate render_eq

certilean_certificate checks

certilean_certificate programCertificate (moduleName := recording.moduleName)
    (declarationNames := recording.declarationNames) (context := Config.lp64.context)

certilean_certificate checked

certilean_certificate checked_input

/-! ## The generated function -/

/-- The module emits one C function, the one of `shiftLoop`. -/
certilean_certificate definitions_length (length := 1)

/-- The emitted C function of `shiftLoop` and its Clight lowering. -/
certilean_certificate function

/-- The Clight lowering of the C function of `shiftLoop`. -/
certilean_certificate lowered (function := function)

/-- The CompCert identifier of `shiftLoop`'s C function. -/
certilean_certificate identifier (definition := function.definition)

certilean_certificate lookup_identifier

certilean_certificate function_mem

end

end CertiLean.EndToEnd.ShiftLoop
