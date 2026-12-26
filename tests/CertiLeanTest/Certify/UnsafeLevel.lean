/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for `unsafe` definitions

Compiler IR → C refinement relates the C code of a declaration to its impure LCNF, however the declaration is
defined, so the record phase takes an `unsafe` definition like any other, and `noTotalReason?`
leaves it without total correctness: no theorem can name an unsafe constant.

* `bump`, `keep`, `attachAll` and the constructor `Tag.anonymous._override` of a type with a
  computed field are certified by compiler IR → C refinement, without total correctness;
* `addressOf` stays rejected: its body calls the extern `ptrAddrUnsafe`, which has no step.
-/

namespace CertiLeanTest.Certify.UnsafeLevel

/-- The successor of a byte, as an `unsafe` definition. -/
unsafe def bump (x : UInt8) : UInt8 := x + 1

/-- The array itself, through `unsafeCast`. -/
unsafe def keep (xs : Array Nat) : Array Nat := unsafeCast xs

/-- The array with a proof attached to each element, through `unsafeCast`: the shape of the
`attachWithImpl` of `Array`, whose type and proof parameters are erased. -/
unsafe def attachAll {α : Type} (xs : Array α) (P : α → Prop) (_ : ∀ x ∈ xs, P x) :
    Array {x // P x} :=
  unsafeCast xs

/-- A name type whose hash is a computed field, as `Lean.Name`: Lean implements its constructors
by the `unsafe` definitions `Tag.anonymous._override`, `Tag.str._override` and
`Tag.num._override`, which store the hash. -/
inductive Tag where
  | anonymous : Tag
  | str (pre : Tag) (str : String)
  | num (pre : Tag) (i : Nat)
with
  @[computed_field, inline] hash : Tag → UInt64
    | .anonymous => 1723
    | .str p s => mixHash p.hash s.hash
    | .num p v => mixHash p.hash (UInt64.ofNat v)

/-- The address of the array object. -/
unsafe def addressOf (xs : Array Nat) : USize := ptrAddrUnsafe xs

/-- The verdict of `certifyDeclaration f`: the fragment and the reason of no total correctness, or the
rejection. The environment is restored after it. -/
def verdictText (f : Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  let saved ← Lean.getEnv
  let result ← Lean.Elab.Command.liftTermElabM (CertiLean.Tactic.Certify.certifyDeclaration f).run
  Lean.setEnv saved
  match result with
  | .ok certified =>
      Lean.logInfo m!"{certified.fragment}: {certified.totalReason?.getD "a total"}"
  | .error rejection => Lean.logInfo m!"{rejection.phase}: {rejection.reason}"

-- `bump` is certified by compiler IR → C refinement, with no total correctness: it is unsafe.
/--
info: line: no total correctness claim: unsafe: CertiLeanTest.Certify.UnsafeLevel.bump is an unsafe definition, which no theorem can name; its C code matches its impure LCNF only
-/
#guard_msgs (drop warning, all) in
#eval verdictText ``bump

-- `keep` is certified by compiler IR → C refinement on the counted route, which states no total.
/--
info: counted: the counted route states no total; CertiLeanTest.Certify.UnsafeLevel.keep.certified.refines has the premise CountsReady 0 at the entry: for every object of the source heap, of any kind, the m_rc word at byte 0 of its block encodes its count, a stuck count (RefCount.stuck) by a word of the drop band, and the word is a writable int32 location; no room for increments is asked. The steps are those of the calling thread, and docs/TRUST.md (Other threads) says why other threads can change a shared count between them
-/
#guard_msgs (drop warning, all) in
#eval verdictText ``keep

-- `attachAll` is certified by compiler IR → C refinement on the counted route, its erased parameters included.
/--
info: counted: the counted route states no total; CertiLeanTest.Certify.UnsafeLevel.attachAll.certified.refines has the premise CountsReady 0 at the entry: for every object of the source heap, of any kind, the m_rc word at byte 0 of its block encodes its count, a stuck count (RefCount.stuck) by a word of the drop band, and the word is a writable int32 location; no room for increments is asked. The steps are those of the calling thread, and docs/TRUST.md (Other threads) says why other threads can change a shared count between them
-/
#guard_msgs (drop warning, all) in
#eval verdictText ``attachAll

-- The unsafe constructor of a computed-field type is certified by compiler IR → C refinement.
/--
info: line: no total correctness claim: unsafe: CertiLeanTest.Certify.UnsafeLevel.Tag.anonymous._override is an unsafe definition, which no theorem can name; its C code matches its impure LCNF only
-/
#guard_msgs (drop warning, all) in
#eval verdictText `CertiLeanTest.Certify.UnsafeLevel.Tag.anonymous._override

-- `addressOf` stays rejected: no step for the call of `ptrAddrUnsafe`.
/--
info: G (residual): callee: the body validator leaves 1 hole in the body of CertiLeanTest.Certify.UnsafeLevel.addressOf (witness hole, without node checks): let _x.2 := ptrAddrUnsafe ◾ xs.1; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
#eval verdictText ``addressOf

end CertiLeanTest.Certify.UnsafeLevel
