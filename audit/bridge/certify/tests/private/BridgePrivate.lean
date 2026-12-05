/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Tactic.Codegen.Certify

/-!
# A private function for `certify --bridge`

`audit/bridge/certify/tests/run.sh` (check `private`) runs `certify --bridge BridgePrivate.half
uint32:6` on this module. `half` is private: its constant is `_private.BridgePrivate.0.BridgePrivate.half`
and its certificates are named after that constant, while the request names it without the
prefix (as the measure's rows do, `ByteArray.utf8DecodeChar?.FirstByte.utf8ByteSize` of
`Init.Data.String.Decode`). The bridge finds the certificates under the constant
(`Bridge.Request.constant`), states the run of the entry at every argument as
`BridgePrivate.half.codegen.bridge.Runs` and writes the module.
-/

namespace BridgePrivate

/-- Half of `x`, rounded down: a private function. -/
private def half (x : UInt32) : UInt32 := x / 2

certify_codegen half

end BridgePrivate
