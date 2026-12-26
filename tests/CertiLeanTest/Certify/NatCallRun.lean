/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.NatArith.External

/-!
# A complete run of a certified call of an exported Nat runtime function

`powOf` (`x ^ y`) is certified on the route of the exported `Nat` runtime functions: its theorem
`powOf.certified.refines` is `EndToEnd.NatCallRefines`, which `certilean` builds with
`Closing.Input.CalleeEntryReady.natCallRefines` at the generated input. This module instantiates
every premise of that claim at concrete arguments: the source run `powOf_sourceRun` of the body
on the tagged `2` and `10` at the source model with the calls of the table (the step of
`NatCallOp.pow`, whose exponent `10` is below `2 ^ 32`), and the Clight run `powOf_clightRun`
that the claim gives from it, at every ghost of the route and every caller state, which returns
the tagged `1024`. The run is one example; the claim covers every argument list and every ghost
of the route, and `CalleeEntryReady.natCallRefines` covers every input that the closing accepts.
-/

namespace CertiLeanTest.Certify.NatArith

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The `let` of the body of `powOf`: the call of `Nat.pow` on its two parameters. -/
noncomputable def powOfCall : LetDecl .impure :=
  match powOf.certified.code with
  | .let declaration _ => declaration
  | _ => default

/-- The variable that the body of `powOf` returns. -/
noncomputable def powOfResult : FVarId :=
  match powOf.certified.code with
  | .let _ (.return result) => result
  | _ => default

/-- The base, the first parameter of `powOf`. -/
noncomputable def powOfBase : Param .impure := powOf.certified.declaration.params[0]!

/-- The exponent, the second parameter of `powOf`. -/
noncomputable def powOfExponent : Param .impure := powOf.certified.declaration.params[1]!

/-- The body of `powOf` is the `let` of the call and the `return` of its variable. -/
theorem powOf_code : powOf.certified.code = .let powOfCall (.return powOfResult) := by kernel_rfl

/-- The parameters of `powOf` are the base and the exponent. -/
theorem powOf_params :
    powOf.certified.declaration.params.toList = [powOfBase, powOfExponent] := by kernel_rfl

/-- The value of the `let`: the call of `Nat.pow` on the base and the exponent. -/
theorem powOfCall_value :
    powOfCall.value = .fap ``Nat.pow #[.fvar powOfBase.fvarId, .fvar powOfExponent.fvarId] := by
  kernel_rfl

/-- The variable of the `let` is the one that the body returns. -/
theorem powOfResult_eq : powOfResult = powOfCall.fvarId := by kernel_rfl

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq in
/-- The base and the exponent have different names, by one kernel evaluation. -/
theorem powOf_names_ne : powOfBase.fvarId.name ≠ powOfExponent.fvarId.name := by
  decide +kernel

/-- The state of the body of `powOf` entered in `state` with the tagged `2` and `10`. -/
noncomputable def powOfEntry (state : CertiLean.Runtime.State) : CertiLean.Runtime.State :=
  (state.write powOfBase.fvarId (.tagged 2)).write powOfExponent.fvarId (.tagged 10)

/-- The tagged `2` and `10` have the generated types of the base and the exponent. -/
theorem powOf_typed :
    ParametersTyped powOf.certified.declaration.params.toList [.tagged 2, .tagged 10] := by
  rw [powOf_params]
  exact .cons (.tagged 2 _ (by kernel_rfl)) (.cons (.tagged 10 _ (by kernel_rfl)) .nil)

/-- `bindParams` binds the base and the exponent to the tagged `2` and `10`, from every state. -/
theorem powOf_bound (state : CertiLean.Runtime.State) :
    CertiLean.bindParams
        (CertiLean.Runtime.model
          (CertiLean.Source.Model.prims.withNatCalls.closeCalls [powOf.certified.declaration]))
        powOf.certified.declaration.params.toList [.tagged 2, .tagged 10] state =
      some (powOfEntry state) := by
  rw [powOf_params]
  rfl

/-- **A source run of the body of `powOf`.** Entered with the tagged `2` and `10`, the body calls
`Nat.pow` at the source model with the calls of the table of the exported `Nat` runtime functions
(the step of `NatCallOp.pow`: the exponent `10` is below `2 ^ 32`) and returns the tagged `1024`,
from every state. -/
theorem powOf_sourceRun (state : CertiLean.Runtime.State) :
    CertiLean.Exec
      (CertiLean.Runtime.model
        (CertiLean.Source.Model.prims.withNatCalls.closeCalls [powOf.certified.declaration]))
      .empty (powOfEntry state) powOf.certified.code
      (.returned (.tagged 1024) ((powOfEntry state).write powOfCall.fvarId (.tagged 1024))) := by
  rw [powOf_code, powOfResult_eq]
  refine .letStep ?_ (.return
    (CertiLean.Source.Model.read_write_same (powOfEntry state) powOfCall.fvarId (.tagged 1024)))
  rw [powOfCall_value]
  exact .fullApply
    (.cons (.fvar ((CertiLean.Runtime.State.read_write_of_name_ne
          (state.write powOfBase.fvarId (.tagged 2)) powOfExponent.fvarId powOfBase.fvarId
          (.tagged 10) powOf_names_ne).trans
        (CertiLean.Source.Model.read_write_same state powOfBase.fvarId (.tagged 2))))
      (.cons (.fvar (CertiLean.Source.Model.read_write_same
        (state.write powOfBase.fvarId (.tagged 2)) powOfExponent.fvarId (.tagged 10))) .nil))
    (CertiLean.Source.closedCall_prim
      ((CertiLean.Source.Model.call_withNatCalls_prims .pow).2
        ⟨[2, 10], .cons (Or.inl ⟨by decide, rfl⟩) (.cons (Or.inl ⟨by decide, rfl⟩) .nil),
          Or.inr (by decide : 10 < 2 ^ 32), .natImmediate (by decide)⟩))

/-- **The Clight function of `powOf` runs on the tagged `2` and `10`**, at every ghost of the
route and every caller state: `powOf_natCallRefines` on the source run `powOf_sourceRun`, a run
of `powOf.certified.function` under the MPZ tie in the generated program at
`EndToEnd.natCallRuntime`, which returns the tagged `1024`. -/
theorem powOf_clightRun (ghost : MpzGhost) (entry : BlockAllocation) (route : ghost.Route entry)
    (state : CertiLean.Runtime.State) :
    ClightCallRunAt (MpzTied ghost entry) powOf.certified.program
      (CertiLean.EndToEnd.natCallRuntime powOf.certified.program ghost)
      CertiLean.EndToEnd.dispatcherIds powOf.certified.function
      (GeneratedValueType · powOf.certified.declaration.type)
      (nonvoidEntries powOf.certified.declaration.params.toList [.tagged 2, .tagged 10]) state
      (CertiLean.Source.Model.leave state
        ((powOfEntry (CertiLean.Source.Model.enter state)).write powOfCall.fvarId
          (.tagged 1024)))
      (.tagged 1024) :=
  powOf_natCallRefines ghost entry route [.tagged 2, .tagged 10] state _ _ _ powOf_typed
    (powOf_bound _) (powOf_sourceRun _)

/-- The run at the ghost `MpzGhost.withWord entry entryHeap` of the word layer, a ghost of the
route by `MpzGhost.withWord_route`. -/
example (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
    (state : CertiLean.Runtime.State) :
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) powOf.certified.program
      (CertiLean.EndToEnd.natCallRuntime powOf.certified.program
        (MpzGhost.withWord entry entryHeap))
      CertiLean.EndToEnd.dispatcherIds powOf.certified.function
      (GeneratedValueType · powOf.certified.declaration.type)
      (nonvoidEntries powOf.certified.declaration.params.toList [.tagged 2, .tagged 10]) state
      (CertiLean.Source.Model.leave state
        ((powOfEntry (CertiLean.Source.Model.enter state)).write powOfCall.fvarId
          (.tagged 1024)))
      (.tagged 1024) :=
  powOf_clightRun _ entry (MpzGhost.withWord_route entry entryHeap) state

end CertiLeanTest.Certify.NatArith
