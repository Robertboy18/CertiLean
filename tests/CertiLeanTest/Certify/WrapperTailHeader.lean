/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# The wrapper route over a callee with self tail calls and calls of `lean.h`

A wrapper `f` returns the result of its call of `g`, and the body of `g` calls `g` in tail
position. When the body of `g` also calls functions of `lean.h` with a header row (here
`lean_uint32_dec_eq`) and has an increment or a decrement that is not persistent (here the
decrement of the cell it drops), the wrapper route certifies `g` by the counted validator with self
tail calls, with those functions as call targets (`Shaped.tailCandidate?` at `counts := false`,
`Shaped.Candidate.headerCalls`). The claim of `g` is `CountedShapedCallRefines`, from
`Closing.Input.countedShapedCallRefines_of_validateCountedShapedTails_linked` at the links of the C
file (`f.certified.callee.g.links`), and the claim of `f` is `CountedShapedModuleCallRefines` over
the declaration of `g`, with the typed claim `CountedTableTypedModuleCallRefines`.

- `dropW` calls `dropU`, which drops the leading words `7` of an owned list.

The theorems hold for every program of this shape; `dropW` is one example.
-/

namespace CertiLeanTest.Certify.WrapperTailHeader

/-- Drops the leading words `7` of a list: a self tail call, a call of `lean_uint32_dec_eq` and the
decrement of the dropped cell. -/
def dropU : List UInt32 → List UInt32
  | [] => []
  | xs@(x :: r) => if x == 7 then dropU r else xs

/-- A wrapper of `dropU`. -/
def dropW (xs : List UInt32) : List UInt32 := dropU xs

end CertiLeanTest.Certify.WrapperTailHeader

set_option maxRecDepth 100000

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean CertiLeanTest.Certify.WrapperTailHeader.dropW

open CertiLean.CompCert.V318.Concrete.Runtime CertiLeanTest.Certify.WrapperTailHeader

-- The claim of `dropU`, at the links of the C file.
example := (dropW.certified.callee.CertiLeanTest.Certify.WrapperTailHeader.dropU.refines :
  CountedShapedCallRefines _ _ _ _ _ _ _ _)

noncomputable example := dropW.certified.callee.CertiLeanTest.Certify.WrapperTailHeader.dropU.links

-- The claim of `dropW` over the declaration of `dropU`, and its typed claim.
example := (dropW.certified.refines : CountedShapedModuleCallRefines _ _ _ _ _ _ _ _ _)

example := dropW.certified.typed
