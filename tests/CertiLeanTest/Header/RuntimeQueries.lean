/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import all Lean.Shell
import CertiLean.Contract.Rows.Inline.BuildQuery
import CertiLean.Contract.Rows.Inline.RuntimeBound
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Info

/-! Check the inline rows for the release's numeric queries, including the
private declarations used by Lean's shell. -/

open Lean Elab Command CertiLean.Tactic.Certify
open CertiLean.Tactic.Header.Inline.Query

#assert_axioms prefix CertiLean.Tactic.Header.Inline.Query

-- Pin the full source domain and result independently of the attribute.
-- All three LP64 answers are small naturals, even at the tag boundary.
open CertiLean.Tactic.Header.Inline

example : Refines (answer (.tagged 8)) Untied wordBytes := wordBytes_refines
example : Refines (answer (.tagged 16)) Untied closure := closure_refines
example : Refines (answer (.tagged 9223372036854775807)) Untied small := small_refines

-- The number table supplies the source step of this particular query.
example : Covers (CertiLean.Source.Model.NumberOp.table.Step .platformBits) Untied platformBits :=
  platformBits_refines.covered

-- The Linux release selects one positive and three negative branches.
-- Each branch must support a represented unit call and return a byte.
open CertiLean.Source.Model (PlatformFlag)

example : Refines (answer (.scalar (.uint8 1))) Untied
    (boolean "lean_system_platform_linux" true) :=
  platform_refines .linux
example : Refines (answer (.scalar (.uint8 0))) Untied
    (boolean "lean_system_platform_windows" false) :=
  platform_refines .windows
example (q : PlatformFlag) :
    Covers (answer (.scalar (.uint8 (linux q).toUInt8))) Untied (boolean q.symbol (linux q)) :=
  (platform_refines q).covered

example (s) : ¬ answer (.tagged 255) [.tagged 0] s s (.tagged 1023) := by
  simp [answer]

example (s) : ¬ answer (.tagged 16) [.tagged 1] s s (.tagged 16) := by
  simp [answer]

run_cmd do
  let env ← getEnv
  for n in [``Lean.getMaxCtorNumObjs, ``Lean.getMaxCtorScalarsSize, ``Lean.getMaxCtorTag,
      ``Lean.getUSizeSize, ``System.Platform.getNumBits, ``Lean.closureMaxArgsFn, ``Lean.maxSmallNatFn,
      ``System.Platform.getIsLinux, ``System.Platform.getIsOSX, ``System.Platform.getIsWindows,
      ``System.Platform.getIsEmscripten,
      ``Lean.Internal.hasLLVMBackend, ``Lean.Internal.hasAddressSanitizer, ``Lean.Internal.isMultiThread,
      ``Lean.Internal.isDebug, ``Lean.Internal.getDefaultVerbose, ``Lean.Internal.getDefaultMaxHeartbeat,
      ``Lean.Internal.getDefaultMaxMemory, ``Lean.Internal.getBelieverTrustLevel] do
    let (row, _) ← certifyAudited (← `(certilean $(mkCIdent n)))
    unless row.fragment == headerFragment do
      throwError "expected a header proof for {n}"
    setEnv env
