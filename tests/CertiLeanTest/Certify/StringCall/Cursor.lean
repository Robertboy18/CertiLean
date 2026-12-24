/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Claim
import CertiLeanTest.Certify.EarlierDecision
import CertiLeanTest.Certify.Verdict

/-! # String calls with a byte cursor -/

namespace CertiLeanTest.Certify.StringCall

/-- A string with a byte offset in it. -/
structure Cursor where
  /-- The string. -/
  text : String
  /-- The byte offset. -/
  offset : Nat

/-- The bytes of the string of a cursor after its offset: two projections, one call of
`String.utf8ByteSize` and one of `Nat.sub`. -/
def Cursor.left (c : Cursor) : Nat := c.text.utf8ByteSize - c.offset

/-- The character after the offset of a cursor: two projections, one call of `Nat.add`, whose
result the body drops after the read, and one of `String.Pos.Raw.get`. -/
def Cursor.next (c : Cursor) : Char := String.Pos.Raw.get c.text ⟨c.offset + 1⟩

/-- The UTF-8 size of the string of a cursor modulo its offset: two projections, one call of
`String.utf8ByteSize` and one of `Nat.mod`, a count step. -/
def Cursor.sizeMod (c : Cursor) : Nat := c.text.utf8ByteSize % c.offset

/-- The offset of a cursor modulo a bound: one projection and one call of `Nat.mod`, with no read
of the table. The routes of this directory leave a hole in it, which `certilean_before_passes` pins;
the counted route (`Tactic.Certify.CountedRoute`), one of the last passes, certifies it. -/
def Cursor.offMod (c : Cursor) (n : Nat) : Nat := c.offset % n

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.StringCall.Cursor.offMod (witness hole): let offset.3 := proj[1] c.1; the search has no case for this node, and the search with node checks leaves a hole at it or above it; the residual CertiLeanTest.Certify.StringCall.Cursor.offMod.certified.residual is open: ∀ (hole : Lean.Compiler.LCNF.Code Lean.Compiler.LCNF.Purity.impure), hole ∈ Cursor.offMod.certified.holes → CertiLean.CompCert.V318.Concrete.Runtime.CalleeBodyReady Cursor.offMod.certified.input.programCertificate Cursor.offMod.certified.program (CertiLean.EndToEnd.dispatcher Cursor.offMod.certified.program) CertiLean.EndToEnd.dispatcherIds [Cursor.offMod.certified.declaration] (CertiLean.Source.Model.prims.withPartialApply (CertiLean.GlobalInfo.ofDecls [Cursor.offMod.certified.declaration])) Cursor.offMod.certified.input.functions (Cursor.offMod.certified.ready.callee Cursor.offMod.certified.program (CertiLean.EndToEnd.dispatcher Cursor.offMod.certified.program)) hole
-/
#guard_msgs (drop warning, all) in
certilean_before_passes Cursor.offMod

/--
info: contract: the counted route states no total; CertiLeanTest.Certify.StringCall.Cursor.offMod.certified.refines holds under the counts, the contracts of the registry comparisons and of the Nat and the `Int` arithmetic and the tie of the route (`EndToEnd.HeaderRouteModuleCallRefines`, with closed terms `EndToEnd.HeaderRouteTablesModuleCallRefines`, with closures `EndToEnd.HeaderRouteBuiltModuleCallRefines` or `EndToEnd.HeaderRouteClosuresModuleCallRefines`)
-/
#guard_msgs (drop warning, all) in
#eval verdictOf ``Cursor.offMod

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Cursor.offMod

example := (Cursor.offMod.certified.refines :
  CertiLean.EndToEnd.HeaderRouteModuleCallRefines _ _ _ _ _ _)

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: array: the contract route at the reads of the `Array` table at the inline-closure header states no total; CertiLeanTest.Certify.StringCall.Cursor.left.certified.refines holds at the source model with the `Array` calls under the contracts of the registry, of the table and of the Nat arithmetic and the array tie (`EndToEnd.HeaderArrayContractCallRefines`)
-/
#guard_msgs (drop warning, all) in
certilean? Cursor.left

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: contract: the contract module route at the reads of the `Array` table at the inline-closure header states no total; CertiLeanTest.Certify.StringCall.Cursor.next.certified.refines holds at the source model with the `Array` calls under the counts, the contracts of the registry comparisons, of the table and of the Nat arithmetic and the read tie (`EndToEnd.HeaderCountedContractArrayModuleCallRefines`)
-/
#guard_msgs (drop warning, all) in
certilean? Cursor.next

/--
info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound]
---
info: contract: the contract module route at the reads of the `Array` table at the inline-closure header states no total; CertiLeanTest.Certify.StringCall.Cursor.sizeMod.certified.refines holds at the source model with the `Array` calls under the counts, the contracts of the registry comparisons, of the table and of the Nat arithmetic and the read tie (`EndToEnd.HeaderCountedContractArrayModuleCallRefines`)
-/
#guard_msgs (drop warning, all) in
certilean? Cursor.sizeMod

end CertiLeanTest.Certify.StringCall
