/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Examples
import LeanCodegen.CompCert.V318.Rocq

/-!
# The Rocq file of the program of `Examples.identity`

`identity.codegen.program.input` is the Clight program of
`identity.codegen.refines` and `identity.codegen.returns`: the CompCert
helpers, the LP64 Clight1 header and the lowered C file of `identity`. Its
Rocq encoding, `RocqEncoding.renderBackendCertificateFile`, is the input of
the Rocq side of the backend certificate: the file applies CompCert's
`Ctypes.make_program` to it and specializes `make_program_backend_certificate`, which is CompCert's
`transf_clight_program_correct` read through
`lean_forward_simulation_of_compcert`, to the accepted program.

The kernel cannot compute that text: it has about 4.3 million characters, of
which the 74 definitions of the header take 2.5 million and the other 23
definitions of the program 0.8 million. `exported?` recomputes the program from the
stages the interpreter can run (the header, the helpers and the evaluation of
the recording), and `exported?_eq` proves that the result is
`identity.codegen.program.input`. Evaluating `rocqFile?` with the interpreter
writes the Rocq file; by `rocqFile?_eq` the file is the Rocq encoding of that program
as long as the interpreter computes `rocqFile?` as the kernel does.

The program has no `main`: the C file of `identity` is a library. A
terminating whole-program behaviour of `Clight.semantics1` needs an initial
state, which needs a `main`, so the termination theorem of the Rocq file holds
vacuously for this program; its simulation theorem does not.
-/

namespace LeanCodegen.EndToEnd.Examples.identity.codegen

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/--
The program of `identity.codegen.returns`, recomputed from the LP64 header,
the CompCert helpers and the evaluation of `record`, in the form
`Program.assembled` gives it in `Evaluation.programCertificate`.
-/
def exported? : Option Clight.ProgramInput :=
  match Config.lp64.header, Program.helperDefinitions Config.lp64.context,
      evaluate Config.lp64 record with
  | .ok header, .ok helpers, .ok evaluation =>
      some (Program.assembled helpers header evaluation.lowered
        ⟨evaluation.lowered.stringGlobals, List.Perm.refl _⟩ Config.lp64.main)
  | _, _, _ => none

/-- `exported?` is the program of `identity.codegen.refines` and `identity.codegen.returns`. -/
theorem exported?_eq : exported? = some program.input := by
  rw [exported?, lp64Header_eq, lp64Helpers_eq, evaluation_eq]
  rfl

/-- The Rocq backend-certificate file of `exported?`. -/
def rocqFile? : Option String :=
  exported?.map RocqEncoding.renderBackendCertificateFile

/-- `rocqFile?` is the Rocq backend-certificate file of `identity.codegen.program.input`. -/
theorem rocqFile?_eq :
    rocqFile? = some (RocqEncoding.renderBackendCertificateFile program.input) := by
  rw [rocqFile?, exported?_eq]
  rfl

end LeanCodegen.EndToEnd.Examples.identity.codegen
