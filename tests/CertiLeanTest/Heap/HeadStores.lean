/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Body.HeadStores

/-!
# Tests: the scalar stores at the head of a body

`headStores z code` on the head of a reuse join point that stores two bytes into `z` and then a
byte into another local: the two stores into `z` are taken in order, the store into the other
local ends the list, and `headStores_sound` gives the code back from them.
-/

namespace CertiLeanTest.HeadStores

open Lean Compiler LCNF
open CertiLean.CompCert.V318.Concrete.Runtime

/-- `sset z[1, 0] := a; sset z[1, 1] := b; sset other[1, 0] := a; return z` at `UInt8`. -/
def code : Code .impure :=
  .sset ⟨`z⟩ 1 0 ⟨`a⟩ (.const ``UInt8 []) <|
    .sset ⟨`z⟩ 1 1 ⟨`b⟩ (.const ``UInt8 []) <|
      .sset ⟨`other⟩ 1 0 ⟨`a⟩ (.const ``UInt8 []) <| .return ⟨`z⟩

/-- The two stores into `z`, by word index, offset and stored local. -/
example :
    (headStores ⟨`z⟩ code).1.map (fun store => (store.1, store.2.1, store.2.2.1.name)) =
      [(1, 0, `a), (1, 1, `b)] := by
  decide +kernel

/-- The store into `other` ends the list: it is the head of the rest. -/
example :
    (match (headStores ⟨`z⟩ code).2 with
      | .sset x _ _ _ _ _ _ => x.name == `other
      | _ => false) = true := by
  decide +kernel

/-- No store into `other` heads `code`. -/
example : (headStores ⟨`other⟩ code).1.length = 0 := by
  decide +kernel

/-- `headStores_sound` at `code`: the stores and the rest give `code` back. -/
example :
    code = (headStores ⟨`z⟩ code).1.foldr
      (fun store code => .sset ⟨`z⟩ store.1 store.2.1 store.2.2.1 store.2.2.2 code)
      (headStores ⟨`z⟩ code).2 :=
  headStores_sound rfl

end CertiLeanTest.HeadStores
