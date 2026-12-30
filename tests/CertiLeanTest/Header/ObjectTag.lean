/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import CertiLean.Contract.Rows.Inline.ObjectTag
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Info

/-! Exercise the source domain at the unsigned boundary. The type
argument of getObjTagNat is erased, and the object argument is kept. -/

open Lean Elab Command CertiLean.Tactic.Certify
open CertiLean.Source.Model
open CertiLean.Tactic.Header.Inline.ObjectTag

#assert_axioms prefix CertiLean.Tactic.Header.Inline.ObjectTag

example (s) : Prim ``getObjTagNat [.tagged 1, .tagged 4294967295] s s (.tagged 4294967295) :=
  .objTagNat rfl

example (s) : objectTag? s (.tagged 4294967296) = none := rfl

example (s) : objectTag? s (.scalar (.uint32 1)) = none := rfl

example : code.dropped = [true, false] := rfl

run_cmd do
  let (row, _) ← certifyAudited (← `(certilean getObjTagNat))
  unless row.fragment == headerFragment do
    throwError "expected a header proof for getObjTagNat"
