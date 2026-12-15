/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.CallChain.Mid
import CertiLean.Source.Closed.Transfer

/-!
# Closed calls of the module of `leaf` and `mid`

`top` of the call chain (`CertiLean.EndToEnd.CallChain`) calls `mid`, `mid` calls `leaf`, and
`leaf` calls nothing.

* `chain_letCallsIn`: the bodies of `leaf` and `mid` apply only functions other than `top` and
  partially apply none.
* `chain_closedCall`: every closed call of the module of `top`, `leaf` and `mid` at a function
  other than `top` is a closed call of the module of `leaf` and `mid` (`chainDeclarations`), for
  every runtime model, primitive relation, frame and return.

These are instances at one pair of modules of `Source.closedCall_transfer`, which holds for every
pair of modules.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Source CertiLean.Source.Ownership.Invariant
open CertiLean.EndToEnd.CallChain

namespace CertiLeanTest.Source.ClosedTransfer

/-- The bodies of `leaf` and `mid` apply only functions other than `top` and partially apply
none. -/
theorem chain_letCallsIn : ∀ d ∈ chainDeclarations,
    d.name ≠ `CertiLean.EndToEnd.CallChain.top → ∀ body, d.value = .code body →
      LetsHold (LetCallsIn (· ≠ `CertiLean.EndToEnd.CallChain.top) fun _ => False) body := by
  intro d hd _ body hval
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · obtain rfl := DeclValue.code.inj (leafValue_eq.symm.trans hval)
    simp [LetsHold, LetCallsIn]
  · obtain rfl := DeclValue.code.inj (midValue_eq.symm.trans hval)
    simp [LetsHold, LetCallsIn]

/-- Every closed call of the module of `top`, `leaf` and `mid` at a function other than `top` is
a closed call of the module of `leaf` and `mid`, under the same partial applications. -/
theorem chain_closedCall {rt : RuntimeModel} {prim : CallRel rt} {enter : rt.State → rt.State}
    {leave : rt.State → rt.State → rt.State} {f : Name} {vs : List rt.Value} {s s' : rt.State}
    {r : rt.Value} (hf : f ≠ `CertiLean.EndToEnd.CallChain.top)
    (h : closedCall (topDeclaration :: chainDeclarations) prim enter leave f vs s s' r) :
    closedCall (rt := rt.withEffects { rt.effects with partialApply := rt.partialApply })
      chainDeclarations prim enter leave f vs s s' r :=
  closedCall_transfer (S := (· ≠ `CertiLean.EndToEnd.CallChain.top)) (T := fun _ => False)
    (fun d hd hname => by
      rcases List.mem_cons.mp hd with rfl | hd
      · exact absurd topDeclaration_name hname
      · exact hd)
    chain_letCallsIn (fun _ h => h.elim) hf h

end CertiLeanTest.Source.ClosedTransfer
