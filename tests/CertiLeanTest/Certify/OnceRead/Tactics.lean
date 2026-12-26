/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Once reads of the syntax of tactics

The once route (`Tactic.Certify.Once`, fragment `once`; `Certify/OnceRead.lean`) takes `onceTactic`,
a `syntax` command of the category `tactic` with the arguments of `Lean.Parser.Tactic.simpArith`
(Init.Meta), also under `maxRecDepth 256`: the kernel's check of `evaluation_eq` alone stops with
deep recursion under that limit, and `certilean` runs the kernel checks of the once route and of the
steps before it under its own limit (`recordingRecDepth`).

It takes `TotalArgs.le_total._autoParam`, the default tactic of a structure field with the text of
`Std.Packages.LinearPreorderOfLEArgs.le_total._autoParam` (Init.Data.Order.PackageFactories), whose
recording has 76 declarations, more than 64 and at most `Once.maxDeclarations`.
-/

namespace OnceRead

open Lean.Parser.Tactic in
/-- A `syntax` command of the category `tactic` with the arguments of
`Lean.Parser.Tactic.simpArith`. -/
syntax (name := onceTactic) "once_tactic " optConfig (discharger)? (&" only")?
  (" [" (simpStar <|> simpErase <|> simpLemma),* "]")? (location)? : tactic

/-- A structure with a field whose default tactic has the text of the field `le_total` of
`Std.Packages.LinearPreorderOfLEArgs`: the body of `TotalArgs.le_total._autoParam` reads the syntax
of the tactic, the last of a chain of closed terms. -/
structure TotalArgs where
  le_total :
      ∀ a b : Nat, a ≤ b ∨ b ≤ a := by
    first
    | exact _root_.Std.Total.total
    | fail "Failed to automatically prove that the `LE` instance is total. \
            Please ensure that a `Total` instance can be synthesized or \
            manually provide the field `le_total`."

end OnceRead

-- Under a recursion limit below the one the kernel's checks of the recording need.
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxRecDepth 256 in
set_option maxHeartbeats 1000000 in
certilean OnceRead.onceTactic

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 2000000 in
certilean OnceRead.TotalArgs.le_total._autoParam

#check @OnceRead.onceTactic.certified.refines

#check @OnceRead.TotalArgs.le_total._autoParam.certified.refines
