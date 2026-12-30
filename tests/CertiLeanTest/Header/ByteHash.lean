/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import CertiLean.Contract.Rows.Inline.ByteHash.Bytes
import CertiLean.Contract.Rows.Inline.ByteHash.Text
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Info

/-! Byte order, tail length, and the empty array's one-past pointer. -/

open Lean Elab Command CertiLean.Tactic.Certify
open CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.Tactic.Header.Inline
open CertiLean.Tactic.Header.Inline.ByteHash

#assert_axioms prefix CertiLean.Tactic.Header.Inline.ByteHash
#assert_axioms named CertiLean.Runtime.Header.Inline.reads_of_runs

example : Covers stringStep Objects Buffer.text.code := string_refines.covered
example : Covers byteStep arrays Buffer.bytes.code := byte_refines.covered

-- Runtime vectors for zero, a live NUL, and either side of a word boundary.
example : hashBytes [97] 11 = 15917291556903334389 := by decide +kernel
example : hashBytes [97, 0] 11 = 16611197152395719714 := by decide +kernel
example : hashBytes [1, 2, 3, 4, 5, 6, 7] 11 = 11280737630535137782 := by decide +kernel
example : hashBytes [1, 2, 3, 4, 5, 6, 7, 8] 11 = 14078729031569024007 := by decide +kernel
example : hashBytes [1, 2, 3, 4, 5, 6, 7, 8, 9] 11 = 7591760769200274683 := by decide +kernel
example : hashBytes [255, 0, 128, 0, 255, 0, 128, 0, 255, 0, 128, 0, 255, 0, 128] 11 =
    16923857257083336052 := by decide +kernel

-- No data storage follows this header. The pointer is defined for the
-- test in the loop but may not be dereferenced.
private def emptyArray : Memory.State :=
  ((Memory.empty.malloc 24 >>= fun m => m.store .int64 .one 8 (.long 0)) >>=
    fun m => m.store .int64 .one 16 (.long 0)).getD Memory.empty

example : emptyArray.validPointer .one 24 = false := by decide +kernel

example {o} : emptyEnd o emptyArray .one :=
  emptyEnd.of_capacity (value := .long 0) (by decide +kernel)

example {p rt} (within : Buffer.bytes.code.In p) :
    Reads p rt emptyArray Buffer.bytes.code.function [.pointer .one Offset.zero]
      (.long 9877294847684254529) := by
  rw [← show hashBytes [] 11 = 9877294847684254529 by decide +kernel]
  exact Buffer.bytes.reads within (by unfold Memory.State.validBlock; decide +kernel)
    (by decide +kernel) ⟨by decide, by decide, by decide +kernel, by simp⟩

-- With only the size field, the memory would also admit a smaller
-- allocation whose data pointer is outside the one-past limit.
private def truncated : Memory.State :=
  (Memory.empty.malloc 16 >>= fun m => m.store .int64 .one 8 (.long 0)).getD Memory.empty

example : truncated.load .int64 .one 8 = some (.long 0) := by decide +kernel
example : ¬ Region truncated .one 24 [] := by
  intro r
  exact (by decide +kernel : truncated.weakValidPointer .one 24 ≠ true) r.start

run_cmd do
  let env ← getEnv
  for n in [``String.hash, ``ByteArray.hash] do
    let (row, _) ← certifyAudited (← `(certilean $(mkCIdent n)))
    unless row.fragment == headerFragment do
      throwError "expected a Clight body proof for {n}"
    setEnv env
