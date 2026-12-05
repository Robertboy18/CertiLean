/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Tactic.Codegen.Certify

/-!
# Forged private certificates for `certify --bridge`

`audit/bridge/certify/tests/run.sh` (check `private-forged`) runs `certify --bridge
BridgePrivateForged.secret uint32:3 --bridge BridgePrivateForged.other uint32:3` on this module.
Both functions are private, and the module states a theorem of `True` named like the total
certificate of each:

* `secret.codegen.total` is private under `secret`'s own prefix: phase V takes it as a
  certificate of `secret` (`ownPrivate`) and refuses it, since it does not state what certify
  generates;
* `other.codegen.total` is added under the private prefix of another module (`BridgeElsewhere`):
  phase V refuses it as private (`ownPrivate` is false).

Neither function is certified, so both requests are refused and no module is written.
-/

namespace BridgePrivateForged

/-- The identity on 32-bit words: a private function. -/
private def secret (x : UInt32) : UInt32 := x

/-- A theorem of `True` named like the total certificate of `secret`, under `secret`'s private
prefix. -/
private theorem secret.codegen.total : True := trivial

/-- The successor on 32-bit words: a private function. -/
private def other (x : UInt32) : UInt32 := x + 1

open Lean in
/- A theorem of `True` named like the total certificate of `other`, under the private prefix of
the module `BridgeElsewhere`. -/
run_meta addDecl (.thmDecl {
  name := mkPrivateNameCore `BridgeElsewhere `BridgePrivateForged.other.codegen.total
  levelParams := []
  type := mkConst ``True
  value := mkConst ``True.intro })

end BridgePrivateForged
