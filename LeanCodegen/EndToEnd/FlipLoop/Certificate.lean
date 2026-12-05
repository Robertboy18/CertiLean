/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.FlipLoop.Source
import LeanCodegen.Tactic.Codegen.Certificate

/-!
# The checked complete program generated for `flipLoop`

`evaluation` is the run of the pipeline on `recording`, the data recorded in
`EndToEnd.FlipLoop.Source`, under the pinned LP64 configuration `Config.lp64`; the kernel checks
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

The C function `output` defines for `flipLoop` (declared `LEAN_EXPORT`) is

```
uint8_t lp_leanCodegen_LeanCodegen_EndToEnd_FlipLoop_flipLoop(uint8_t v_b_1_, uint8_t v_x_2_){
_start:
{
if (v_b_1_ == 0)
{
return v_x_2_;
}
else
{
uint8_t v___x_3_;
v___x_3_ = 0;
v_b_1_ = v___x_3_;
goto _start;
}
}
}
```

so the self tail call is the store of the new value of `b` into its parameter and the jump to
the function's `_start` label, in the same frame.

Each computation is evaluated by the kernel (`decide +kernel`, `kernel_eval`); no emitter run
occurs in this module.
-/

namespace LeanCodegen.EndToEnd.FlipLoop

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

noncomputable section

kernel_eval evaluation : Evaluation := evaluate Config.lp64 recording

codegen_certificate valid

/-- The function section of `recording`. -/
def resolved : Resolve.FunctionSection :=
  valid.section

/-- The pinned LP64 target and the recorded closure-arity limit. -/
abbrev runtime : Resolve.RuntimeBoundary :=
  recording.runtime

/-- The C file of the transparent emitter on `recording`. -/
def output : String :=
  evaluation.output recording

/-- The decomposition of `output`, from the checks of `valid`. -/
def translationUnit :
    Pipeline.GeneratedCTranslationUnitCertificate recording.moduleName
      recording.declarationNames output resolved runtime Config.lp64.context :=
  valid.translationUnit

codegen_certificate render_eq

codegen_certificate checks

/-- The complete-program certificate of the generated C file `output`. -/
def programCertificate :
    Program.Certificate recording.moduleName recording.declarationNames
      output resolved runtime Config.lp64.context Config.lp64Facts.header Config.lp64.main :=
  valid.programCertificate Config.lp64Facts checks

/-- The assembled program with the checked composite environment of the header. -/
def checked : Concrete.CheckedProgram :=
  valid.program Config.lp64Facts checks

codegen_certificate checked_input

/-! ## The generated function -/

/-- The module emits one C function, the one of `flipLoop`. -/
codegen_certificate definitions_length (length := 1)

/-- The emitted C function of `flipLoop` and its Clight lowering. -/
def function : FunctionEvaluation :=
  evaluation.definitions[0]'(by rw [definitions_length]; decide)

/-- The Clight lowering of the C function of `flipLoop`. -/
def lowered : ToClight.LoweredFunction :=
  function.lowered

theorem function_name :
    function.definition.name = "lp_leanCodegen_LeanCodegen_EndToEnd_FlipLoop_flipLoop" := by
  decide +kernel

/-- The CompCert identifier of `flipLoop`'s C function. -/
def identifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier function.definition.name

codegen_certificate lookup_identifier

codegen_certificate function_mem

end

end LeanCodegen.EndToEnd.FlipLoop
