/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLean.Tactic.Certify.Blockers

/-! # Runtime table diagnostics
Check the direct call and the scan that labels its callers. A missing
argument or an erased value in a live position is still a hole.
-/

open Lean Compiler.LCNF CertiLeanCertify.Blockers

@[extern "certilean_unlisted_predicate"] opaque unlistedPredicate : @& Lean.Expr → @& Lean.Expr → Bool

run_meta do
  let env ← getEnv
  let scope := Scope.of env env {}
  let check := fun (name : Name) (args : Array (Arg .impure)) (result : Expr) =>
    scope.callsContract (.let ⟨⟨`r⟩, `r, result, .fap name args⟩ (.return ⟨`r⟩))
  let xs : Array (Arg .impure) := #[.erased, .erased, .fvar ⟨`a⟩, .fvar ⟨`b⟩]
  guard (check ``Array.propagateMark xs ImpureType.object)
  guard (check ``ST.Prim.Ref.get (xs.set! 3 .erased) ImpureType.object)
  guard (!check ``Array.propagateMark xs.pop ImpureType.object)
  guard (!check ``Array.propagateMark (xs.set! 2 .erased) ImpureType.object)
  guard (!check ``Array.propagateMark xs (mkConst ``UInt8))
  let pair := xs.extract 2 4
  guard (check ``Lean.Expr.eqv pair (mkConst ``UInt8))
  guard (!check ``Lean.Expr.eqv pair ImpureType.object)
  guard (!check ``Lean.Expr.eqv (pair.set! 1 .erased) (mkConst ``UInt8))
  guard (!check ``unlistedPredicate pair (mkConst ``UInt8))
