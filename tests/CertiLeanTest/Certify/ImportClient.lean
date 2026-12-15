/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.ImportSupport

/-!
# A certified function that calls an imported definition

`lake exe certify --strict` exits with 0 on this module. `f` calls `helper` of
`CertiLeanTest.Certify.ImportSupport`, and the module states its certificates with
`certilean f`. The executable proves the certificates in an
environment that imports the module's imports, where `helper` is the imported constant, not a copy
in the module; it accepts the module's certificates, and `f` is certified with `refines`, `returns`
and `total`.
-/

namespace CertiLean.Tactic.ImportTests

/-- The identity on `UInt32`, through the imported `helper`. -/
def f (x : UInt32) : UInt32 := helper x

certilean f

end CertiLean.Tactic.ImportTests
