/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import all Init.Data.Float.Float32
import CertiLean.Contract.Rows.Inline.FloatExports
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Info

/-! All bit patterns are covered by the row theorems. These checks pin
the ABI, NaN policy and source names at the command boundary. -/

open Lean Elab Command CertiLean.Tactic.Certify
open CertiLean.CompCert.V318 Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.Tactic.Header.Inline.Floats

#assert_axioms prefix CertiLean.Runtime.Header.Inline.BitCast
#assert_axioms prefix CertiLean.Tactic.Header.Inline.Floats

-- The source table remains usable for every operation, including the
-- aliases that share a C function. Each step has a represented call.
open CertiLean.Tactic.Header.Inline CertiLean.Source.Model

example (op : ScalarOp) : Covers (ScalarOp.table.Step op) Untied (exported op) :=
  (exported_refines op).covered

variable (p : CheckedProgram) (rt : Runtime.Interface)

-- Preserve the sign of zero and the fraction of a subnormal.
example : Computes p rt Format.double.toBits [.float 0x8000000000000000]
    (.long 0x8000000000000000) :=
  Format.double.toBits_computes 0x8000000000000000

example : Computes p rt Format.single.ofBits [.int 1] (.single 1) :=
  Format.single.ofBits_computes 1

-- Negative signaling NaN and payload-bearing quiet NaN both canonicalize.
example : Computes p rt Format.double.ofBits [.long 0xfff0000000000001]
    (.float 0x7ff8000000000000) :=
  Format.double.ofBits_computes 0xfff0000000000001

example : Computes p rt Format.single.toBits [.single 0x7fc00001] (.int 0x7fc00000) :=
  Format.single.toBits_computes 0x7fc00001

example : Format.single.canonical 0x7fc00001 ≠ 0x7fc00001 := by decide

-- Negative infinity and a signaling NaN have different classifications.
example : Computes p rt (Format.double.predicate .infinity) [.float 0xfff0000000000000] (.int 1) :=
  Format.double.predicate_computes .infinity 0xfff0000000000000

example : Computes p rt (Format.single.predicate .infinity) [.single 0x7f800001] (.int 0) :=
  Format.single.predicate_computes .infinity 0x7f800001

run_cmd do
  let env ← getEnv
  for op in CertiLean.Source.Model.ScalarOp.all do
    let (row, _) ← certifyAudited (← `(certilean $(mkCIdent op.name)))
    unless row.fragment == headerFragment do
      throwError "expected a header proof for {op.name}"
    setEnv env
