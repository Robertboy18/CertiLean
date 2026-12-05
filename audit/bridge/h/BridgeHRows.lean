/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import BridgeH
import BridgeCertifyEntries
import LeanCodegenEntryCertificate.LeanCodegen_2e_EndToEnd_2e_Examples_2e_identity

/-!
# The release row's `h` at one row (one example: Certify5_identity)

`ReleaseBox_Certify5_identity.v` states `h` as `Lean.eq (BridgeGeneralEntry_Entry_check entry
certificate) Bool_true`, whose `entry` is `Bridge.ImportStep.BridgeCertifyEntry_Certify5_identity`
(the frontend's `EntryCertify5_identityWrap_LeanCodegen_EndToEnd_Examples_identity.v:9`) and whose
certificate is the row's entry certificate. `Certify5_identity_checked` is that proposition in Lean,
by `check_of_checkAt` from

* `Certify5_identity_checkAt`: `checkAt` at the entry's literals, by `decide +kernel` (the
  pipeline on the recording and the route check; no equality of programs is decided), and
* `Certify5_identity_target`: the target of the certificate is the entry's program input, callee
  and function, by the library's `kernel_rfl` (`LeanCodegen/Tactic/Kernel.lean`, imported by
  the certificate module; the kernel's conversion of the computed target with the literals of
  certify's bridge module).

The three proofs pass in Lean. The Rocq side (`audit/bridge/h/run.sh`) is to import the three
theorems, whose Rocq kernel checks are the conversions above, and prove the release's proposition by
`exact` of the imported `Certify5_identity_checked` (its `H2.v`). That import has not succeeded:
the two proofs each exceed their 900 s import/check budget, the three theorems are
skipped, and `H2.v` fails (`audit/bridge/h/README.md`, "Why the direct route is slow"). Outside every
`lean_lib`; it needs the certify bridge modules (`BridgeCertifyEntries` and the `BridgeCertify.*`
modules of a compose's certify step).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace BridgeH

open LeanCodegen.EndToEnd.EntryCheck
open «LeanCodegenEntryCertificate».«LeanCodegen».«EndToEnd».«Examples».«identity»

/-- `checkAt` at the identity row's literals and certificate. -/
theorem Certify5_identity_checkAt :
    checkAt LeanCodegen.EndToEnd.Examples.identity.codegen.bridge.entry
      LeanCodegen.EndToEnd.Examples.identity.codegen.bridge.pointArguments
      LeanCodegen.EndToEnd.Examples.identity.codegen.bridge.pointResult
      LeanCodegen.EndToEnd.Examples.identity.codegen.bridge.pointWord certificate = true := by
  decide +kernel

/-- The target of the identity row's certificate is the program input, callee and function of
the row's literals. -/
theorem Certify5_identity_target :
    certificate.target? =
      some (LeanCodegen.EndToEnd.Examples.identity.codegen.bridge.input,
        LeanCodegen.EndToEnd.Examples.identity.codegen.bridge.callee,
        LeanCodegen.EndToEnd.Examples.identity.codegen.bridge.function) := by
  kernel_rfl

/-- **The identity row's `h`, in Lean.** `Entry.check` at the row's Rocq entry and certificate. -/
theorem Certify5_identity_checked :
    BridgeGeneralEntry.Entry.check BridgeCertifyEntry.Certify5_identity certificate = true :=
  check_of_checkAt Certify5_identity_checkAt Certify5_identity_target

end BridgeH

#print axioms BridgeH.Certify5_identity_checked
