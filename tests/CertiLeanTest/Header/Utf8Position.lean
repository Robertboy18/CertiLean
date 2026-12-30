/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import CertiLean.Contract.Rows.Inline.Utf8Position.Next
import CertiLean.Contract.Rows.Inline.Utf8Position.Prev
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Info

/-! Raw UTF-8 positions, including empty text, continuation bytes and
the exact upper bound of the tagged successor. -/

open Lean Elab Command CertiLean.Tactic.Certify
open CertiLean.Tactic.Header.Inline
open CertiLean.Tactic.Header.Inline.Utf8Position
open CertiLean.Source.Model (ArrayOp)

#assert_axioms prefix CertiLean.Tactic.Header.Inline.Utf8Position

example : Covers Valid.step Objects Valid.code := Valid.refines.covered
example : Covers Advance.step Objects Advance.code := Advance.old_refines.covered
example : Covers Advance.step Objects Advance.code := Advance.bootstrap_refines.covered
example : Covers Back.step Objects Back.code := Back.old_refines.covered

-- Each implementation includes all the older, position-restricted calls.
example : Step.Within (ArrayOp.table.Step .utf8Next) (.calls String.Pos.Raw.next) :=
  fun ⦃_ _ _ _⦄ wf call => Advance.within wf (Advance.of_table wf call)
example : Step.Within (ArrayOp.table.Step .utf8Prev) (.calls String.Pos.Raw.prev) :=
  fun ⦃_ _ _ _⦄ wf call => Back.within wf (Back.of_table wf call)

example : String.Pos.Raw.isValid "" ⟨0⟩ = true := by decide +kernel
example : String.Pos.Raw.isValid "" ⟨1⟩ = false := by decide +kernel
example : String.Pos.Raw.isValid "𝒫" ⟨2⟩ = false := by decide +kernel
example : String.Pos.Raw.isValid "𝒫" ⟨4⟩ = true := by decide +kernel

example : (String.Pos.Raw.next "𝒫" ⟨0⟩).byteIdx = 4 := by decide +kernel
example : (String.Pos.Raw.next "𝒫" ⟨2⟩).byteIdx = 3 := by decide +kernel
example : prior "𝒫" 2 = 0 := by decide +kernel
example : prior "𝒫" 4 = 0 := by decide +kernel
example : prior "𝒫" 5 = 4 := by decide +kernel

-- The last representable successor and the largest input for prev.
example : Advance.step [.heap 3, .tagged (2^63 - 2)] Sample.state Sample.state
    (.tagged (2^63 - 1)) :=
  ⟨"a", _, _, rfl, ⟨3, _, rfl, rfl, _, _, _, rfl⟩, by decide, by decide +kernel, rfl,
    by dsimp only; rw [next_past (by decide +kernel)]⟩

example : Back.step [.heap 3, .tagged (2^63 - 1)] Sample.state Sample.state
    (.tagged (2^63 - 2)) :=
  ⟨"a", _, _, rfl, ⟨3, _, rfl, rfl, _, _, _, rfl⟩, by decide, trivial, rfl,
    by dsimp only; rw [prior_past (by decide +kernel)]⟩

-- The next position would require a heap representation.
example (v s t result) : ¬ Advance.step [v, .tagged (2^63 - 1)] s t result := by
  rintro ⟨text, _, n, eq, _, _, fits, _⟩
  have h := CertiLean.Runtime.Value.tagged.inj (List.cons.inj (List.cons.inj eq).2).1
  have more : n < (String.Pos.Raw.next text ⟨n⟩).byteIdx :=
    String.Pos.Raw.byteIdx_lt_byteIdx_next text ⟨n⟩
  change _ < 2 ^ 63 at fits
  omega

set_option linter.deprecated false in
run_cmd do
  let env ← getEnv
  for n in [``String.Pos.Raw.isValid, ``String.Pos.Raw.next, ``String.next, ``String.Internal.next,
      ``String.Pos.Raw.prev, ``String.prev] do
    let (row, _) ← certifyAudited (← `(certilean $(mkCIdent n)))
    unless row.fragment == headerFragment do
      throwError "expected a Clight body proof for {n}"
    setEnv env
