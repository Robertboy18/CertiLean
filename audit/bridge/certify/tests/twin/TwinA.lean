/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Tactic.Codegen.Certify

/-!
# One function name in two modules for `certify --emit-certificate`

`audit/bridge/certify/tests/check_concurrent.sh` runs `certify --bridge Twin.value uint32:3
--emit-certificate <Directory>` on this module (TwinA) and on TwinB at once, with the same
`<Directory>`: the two runs have the same tag `Twin_2e_value` and certificates of different bytes
(their imports and values differ). The module does not run `certify_codegen`.
-/

namespace Twin

/-- The function of both modules; here `x + 1`. -/
def value (x : UInt32) : UInt32 := x + 1

end Twin
