/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.NameBytes
public import Lean.Compiler.LCNF.Basic

/-!
# The scalar stores at the head of a body

* `headStores z code`: the scalar stores `sset z[n, offset] := y` into the local `z` at the head of
  `code`, as the reuse join point of a nested reset block starts with the stores of the scalar
  fields it changes, and the code after them. The locals are compared by the UTF-8 bytes of their
  names (`Utf8.FVarId.bytesBEq`). Linear in the stores.
* `headStores_sound`: `code` is the stores that `headStores` returns followed by the rest it
  returns, for every local and code.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Compiler LCNF

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

/-- `headStores z code`: the word index, offset, stored local and type of each scalar store
`sset z[n, offset] := y` into the local `z` at the head of `code`, in order, and the code after
them. The first other code, or a store into another local, ends the list. The locals are compared
by the UTF-8 bytes of their names (`Utf8.FVarId.bytesBEq`). -/
def headStores (z : FVarId) : Code .impure → List (Nat × Nat × FVarId × Expr) × Code .impure
  | .sset x n offset y type next _ =>
      if x == z then
        let tail := headStores z next
        ((n, offset, y, type) :: tail.1, tail.2)
      else ([], .sset x n offset y type next)
  | code => ([], code)

/-- **`headStores` is sound, for all code.** `code` is the stores `sset z[n, offset] := y` that
`headStores z code` returns, in order, followed by the rest it returns, for every local `z`. -/
theorem headStores_sound {z : FVarId} :
    ∀ {code : Code .impure} {stores : List (Nat × Nat × FVarId × Expr)} {rest : Code .impure},
      headStores z code = (stores, rest) →
        code = stores.foldr (fun store code => .sset z store.1 store.2.1 store.2.2.1 store.2.2.2 code)
          rest
  | .sset x n offset y type next _, stores, rest, found => by
      unfold headStores at found
      split at found
      · rename_i same
        cases (beq_iff_eq.mp same : x = z)
        simp only [Prod.mk.injEq] at found
        obtain ⟨rfl, second⟩ := found
        have tail : headStores z next = ((headStores z next).1, rest) := Prod.ext rfl second
        rw [List.foldr_cons, ← headStores_sound tail]
      · simp only [Prod.mk.injEq] at found
        obtain ⟨rfl, rfl⟩ := found
        rfl
  | .let _ _, _, _, found | .jp _ _, _, _, found | .jmp _ _, _, _, found
  | .cases _, _, _, found | .return _, _, _, found | .unreach _, _, _, found
  | .oset _ _ _ _, _, _, found | .uset _ _ _ _, _, _, found | .setTag _ _ _, _, _, found
  | .inc _ _ _ _ _, _, _, found | .dec _ _ _ _ _ _, _, _, found | .del _ _, _, _, found => by
      simp only [headStores, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      rfl

end CertiLean.CompCert.V318.Concrete.Runtime
