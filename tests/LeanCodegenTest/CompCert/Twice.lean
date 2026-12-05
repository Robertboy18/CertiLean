/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# A closed program with a call: `main : IO UInt32 := pure (twice 21)`

The second closed example with a root `main`, beside
`LeanCodegen.EndToEnd.ExitSeven.Source`, for the exporter of
`lake exe certify --compcert` (`LeanCodegenCertify.CompCert`). The run of its
exported program by CompCert's Clight semantics calls the generated function
`twice` and exits with 42. The module imports nothing, so no other module's `main` is in scope.
-/

/-- Twice `n`; not inlined, so the generated C calls it. -/
@[noinline] def twice (n : UInt32) : UInt32 := n + n

set_option compiler.extract_closed false in
/--
The process entry point: the exit code is `twice 21 = 42`. Closed-term
extraction is off, so `twice 21` is computed when `main` runs, not cached in a
once cell by the module initializer (`lean_uint32_once`, a runtime function
that calls back into the program, which the runtime contracts do not model).
-/
def main : IO UInt32 := pure (twice 21)
