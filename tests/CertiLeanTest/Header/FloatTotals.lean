/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import all Init.Data.Float.Float32
import CertiLean.Contract.Rows.Inline.FloatTotals
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Info

/-! An exported conversion has both a source-step proof and a source total
correctness proof, even when two Lean constants share its C function. -/

open Lean Elab Command CertiLean.Tactic.Certify
open CertiLean.Tactic.Header.Inline.Floats

#assert_axioms prefix CertiLean.Tactic.Header.Inline.Floats.Signature
#assert_axioms CertiLean.Tactic.Header.Inline.Floats.total

example : (signature .floatToBits).source = Float.toBits := rfl
example : (signature .floatToModel).source = Float.toModel := rfl
example : (signature .float32OfModel).source = Float32.ofModel := rfl
example : (signature .float32OfBits).source = Float32.ofBits := rfl

run_cmd do
  let env ← getEnv
  for op in CertiLean.Source.Model.ScalarOp.all do
    let (row, _) ← certifyAudited (← `(certilean $(mkCIdent op.name)))
    unless row.refines == op.name ++ `certified.refines &&
        row.total? == some (op.name ++ `certified.total) do
      throwError "expected both header claims for {op.name}"
    setEnv env
