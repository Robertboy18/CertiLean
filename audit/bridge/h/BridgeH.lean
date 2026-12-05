/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.EndToEnd.EntryCheck

/-!
# `h` without deciding the target (every certificate)

The release theorem (`audit/bridge/certify/params/release/ReleaseMake.v:205`) takes
`h : Lean.eq (check e c) Bool_true`. `EntryCheck.check` is `checkAt` and the decision that the
target of the certificate is the entry's program input, callee and function (`check_eq`). Deciding
that equality of two Clight programs runs `DecidableEq` down to `Nat.decEq`, which Rocq's import
evaluates on unary numbers (the program has the literal 2^64-1). This file gives `check` from
`checkAt` and the target as a proposition, so a row's `h` needs no decision of the target:

* `check_of_checkAt`: every certificate, every input (all programs).

A row's target is then proved by the library's `kernel_rfl` (`LeanCodegen/Tactic/Kernel.lean`),
an auxiliary theorem whose value is `Eq.refl a`, checked by the kernel's conversion only (as
`decide +kernel` does for `decide`); Rocq's kernel checks the same conversion when it imports it.

Outside every `lean_lib`: `audit/bridge/h/run.sh` compiles it. No axiom; `#print axioms` below.
-/

set_option autoImplicit false

namespace BridgeH

open LeanCodegen.CompCert.V318 LeanCodegen.EndToEnd.EntryCheck in
/-- **`check` from `checkAt` and the target (every certificate).** The converse of `check_eq` with
the target of the certificate as a proposition: no decision of it is evaluated. -/
theorem check_of_checkAt {input : Clight.ProgramInput} {callee entry : Clight.Ident}
    {function : Clight.Function} {arguments : List LeanCodegen.Runtime.Scalar}
    {result : LeanCodegen.Runtime.Scalar} {word : UInt32} {certificate : Certificate}
    (checked : checkAt entry arguments result word certificate = true)
    (target : certificate.target? = some (input, callee, function)) :
    check input callee entry function arguments result word certificate = true := by
  rw [check_eq, checked, target]
  simp

end BridgeH

#print axioms BridgeH.check_of_checkAt
