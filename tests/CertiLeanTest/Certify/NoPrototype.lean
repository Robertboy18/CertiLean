/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Info

/-! # A standard extern whose only parameter is the void IO token -/

namespace CertiLeanTest.NoPrototype

open Lean CertiLean CertiLean.EndToEnd CertiLeanCertify
open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls

/-- The caller receives its result from the linking environment. -/
@[extern "read_opaque_word"] opaque sample : BaseIO UInt64

/-- The read and the arithmetic on its result are both executed. -/
def read : BaseIO UInt64 := do
  let x ← sample
  pure (x + 1)

set_option certified.openCalls true in
certilean read

open read.certified

/-- No C parameter is passed, but the source has the world token. -/
theorem signature : imports.items.map (fun item =>
    (item.name, item.symbol, item.dropped, item.arguments, item.unprototyped)) =
    [(``sample, "read_opaque_word", [true], [], true)] := rfl

/-- The provider's contract and the inspected function have identical types. -/
theorem contractType (item : OpenCalls.Import) (impl : Implementation) :
    (item.entry impl).fundef = item.prototype := rfl

/-- Matching the declaration requires the exact calling convention. -/
theorem linked : imports.Linked input.program :=
  imports.linked_of_check input.program (by kernel_rfl)

/-- Keeping the symbol and types, but changing `T f();` to `T f(void);`,
must invalidate the link. -/
theorem wrongConvention :
    (checked [{ imports.get ⟨0, by decide +kernel⟩ with unprototyped := false }]
      (by kernel_rfl)).check input.program = false := by kernel_rfl

run_cmd do
  let key := ``read.certified.refines
  let env ← getEnv
  let ((some conditions, _), _) := claimReportWithReached env key
    | throwError "missing the checked import"
  unless conditions.any (·.contains "read_opaque_word, no prototype") do
    throwError "the report lost the external convention"

#assert_axioms read.certified.refines signature contractType linked wrongConvention

end CertiLeanTest.NoPrototype
