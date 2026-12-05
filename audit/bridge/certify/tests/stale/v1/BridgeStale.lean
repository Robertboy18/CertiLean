/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Tactic.Codegen.Certify

/-!
# A module whose `.olean` is stale (version 1)

`audit/bridge/certify/tests/run.sh` builds the `.olean` of `v0/BridgeStale.lean`, where `value`
returns 0, and runs `certify --bridge BridgeStale.value uint32:3` on `v1/BridgeStale.lean`, where
it returns 1, with that `.olean` on the search path. The bridge must never state the run of the
stale `.olean` (word 0); the module it writes imports that `.olean`, so it refuses the request
(`value` is not the constant of the `.olean`).
-/

namespace BridgeStale

/-- The constant 1 (version 1 of the source). -/
def value (_ : UInt32) : UInt32 := 1

certify_codegen value

end BridgeStale
