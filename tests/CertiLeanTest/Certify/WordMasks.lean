/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify
import Lean.CoreM
import Lean.Expr
import Lean.Level

/-!
# Composition of bitwise header operations

A single-field wrapper tests a masked word for inequality with zero.
The 64-bit projections exercise shifts followed by a mask and equality
or by a narrowing conversion. All three results cover every runtime.
-/

namespace CertiLean.Tactic.WordMaskTests

open EndToEnd Source.Claim CompCert.V318.Concrete.Runtime

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Lean.OptionFlags.diag

example (rt : Interface) := Lean.OptionFlags.diag.certified.total rt

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Lean.Expr.Data.hasFVar

example (rt : Interface) :
    TotalCorrect
      (clightSystem Lean.Expr.Data.hasFVar.certified.program rt
        Lean.Expr.Data.hasFVar.certified.function)
      (clightCallInputs Lean.Expr.Data.hasFVar.certified.program rt fun a : UInt64 =>
        List.map scalarValue [.uint64 a])
      (clightOutputs Lean.Expr.Data.hasFVar.certified.program rt
        (fun b => scalarValue (.uint8 b.toUInt8)) boolValue_injective)
      (fun a => (a >>> 40) &&& 1 == 1) :=
  Lean.Expr.Data.hasFVar.certified.total rt

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Lean.Level.Data.depth

example (rt : Interface) :
    TotalCorrect
      (clightSystem Lean.Level.Data.depth.certified.program rt
        Lean.Level.Data.depth.certified.function)
      (clightCallInputs Lean.Level.Data.depth.certified.program rt fun a : UInt64 =>
        List.map scalarValue [.uint64 a])
      (clightOutputs Lean.Level.Data.depth.certified.program rt
        (fun b => scalarValue (.uint32 b)) uint32Value_injective)
      (fun a => (a >>> 40).toUInt32) :=
  Lean.Level.Data.depth.certified.total rt

-- An adjacent flag and high bits discarded by narrowing give different answers.
example : Lean.Expr.Data.hasFVar (2^39 : UInt64) = false ∧
    Lean.Expr.Data.hasFVar (2^40 : UInt64) = true := by
  decide

example : Lean.Level.Data.depth (0xffffffffffffffff : UInt64) = 0xffffff := by
  decide

end CertiLean.Tactic.WordMaskTests
