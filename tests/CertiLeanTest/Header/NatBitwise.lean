/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Contract.Rows.Nat.Bitwise
import CertiLeanTest.Header.NatArithBig
import CertiLean.Tactic.Axioms

/-!
# `lean_nat_land` and `lean_nat_lor` in checked programs, under the contracts

Scope: `Tactic.Header.NatBitwise.computes_natBitwise_small` and `natBitwise_callReturn`.

* `bitwiseProgram op`: a checked program with the adapted external `lean_is_scalar`, the external
  of the contract of the slow path of `op` and the Clight1 function of `op`
  (`NatArithClight.TaggedBitwise.function`) at the identifiers of `NatArithBig.subIds`.
* `natBitwise_computes`: the premises of `computes_natBitwise_small` hold there, for both
  operations and the tagged words of every `a < 2 ^ 63` and `b < 2 ^ 63`; `natLand_computes` and
  `natLor_computes` are its instances on `12` and `10`, with the results `8` and `14`.
* `natBitwise_tagged_returns` and `natBitwise_heap_returns`: the premises of
  `natBitwise_callReturn` hold there, on the tagged words of every `a, b < 2 ^ 63` (the fast
  path), and on the block that `MpzGhost.ofExtent` reads as `2 ^ 63` and the tagged `3` (the
  slow path).
-/

namespace CertiLeanTest.Header.NatBitwise

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.Tactic.Header.NatBitwise
open CertiLean.Tactic.Header.NatArithBig (CallReturnsNat)
open CertiLean.EmitC.NatArithClight (TaggedBitwise)
open CertiLeanTest.Header.NatArithBig (headerIds pointer testRuntime subIds natSubId)

/-- The program input of the adapted `lean_is_scalar`, the external of the contract of the slow
path of `op` and the function of `op`. -/
def bitwiseInput (op : TaggedBitwise) : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(subIds.isScalar, .function (AdaptedHeader.isScalarFundef pointer)),
      (subIds.big, .function (.external
        (Contract.NatArith.family.entry (.big op.contract)).external [pointer, pointer] pointer
        Clight.defaultCallingConvention)),
      (natSubId, .function (.internal (op.function pointer subIds)))]
  publicNames := []
  main := natSubId

/-- The checked program of `bitwiseInput op`. -/
def bitwiseProgram (op : TaggedBitwise) : CheckedProgram where
  input := bitwiseInput op
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- The names of `bitwiseInput op` are distinct. -/
theorem names_nodup (op : TaggedBitwise) :
    ((bitwiseProgram op).input.definitions.map Prod.fst).Nodup := by
  cases op <;> decide

/-- **The satisfiability instance of `computes_natBitwise_small`.** At every runtime
`IsScalarRuntimeLayer.extend base`, the function of `op` in `bitwiseProgram op` has an execution
returning `taggedWord (op.contract.apply a b)` on `taggedWord a` and `taggedWord b` for every
`a < 2 ^ 63` and `b < 2 ^ 63`. -/
theorem natBitwise_computes (op : TaggedBitwise) (base : Interface) {a b : Nat}
    (firstSmall : a < 2 ^ 63) (secondSmall : b < 2 ^ 63) :
    Computes (bitwiseProgram op) (IsScalarRuntimeLayer.extend base) (op.function pointer subIds)
      [.long (taggedWord a), .long (taggedWord b)]
      (.long (taggedWord (op.contract.apply a b))) :=
  computes_natBitwise_small op (by decide) ⟨names_nodup op, .head _, by cases op <;> decide⟩
    (IsScalarRuntimeLayer.includes_extend base) firstSmall secondSmall

/-- **`lean_nat_land` on `12` and `10`**: it has an execution returning the tagged `8`. -/
theorem natLand_computes (base : Interface) :
    Computes (bitwiseProgram .land) (IsScalarRuntimeLayer.extend base)
      (TaggedBitwise.land.function pointer subIds)
      [.long (taggedWord 12), .long (taggedWord 10)] (.long (taggedWord 8)) :=
  natBitwise_computes .land base (a := 12) (b := 10) (by decide) (by decide)

/-- **`lean_nat_lor` on `12` and `10`**: it has an execution returning the tagged `14`. -/
theorem natLor_computes (base : Interface) :
    Computes (bitwiseProgram .lor) (IsScalarRuntimeLayer.extend base)
      (TaggedBitwise.lor.function pointer subIds)
      [.long (taggedWord 12), .long (taggedWord 10)] (.long (taggedWord 14)) :=
  natBitwise_computes .lor base (a := 12) (b := 10) (by decide) (by decide)

/-- **The satisfiability instance of `natBitwise_callReturn` on the fast path.** At
`testRuntime base`, from every memory, on the tagged words of `a < 2 ^ 63` and `b < 2 ^ 63`, the
function of `op` runs back to every caller with a result that `ofExtent` reads in the final
memory as `op.contract.apply a b`. -/
theorem natBitwise_tagged_returns (op : TaggedBitwise) (base : Interface) (memory : Memory.State)
    {a b : Nat} (firstSmall : a < 2 ^ 63) (secondSmall : b < 2 ^ 63) :
    CallReturnsNat (bitwiseProgram op) (testRuntime base) MpzGhost.ofExtent
      (op.function pointer subIds) [.long (taggedWord a), .long (taggedWord b)] memory
      (op.contract.apply a b) :=
  natBitwise_callReturn op (program := bitwiseProgram op) (runtime := testRuntime base)
    (ids := subIds) (headerIds := headerIds) (by decide)
    ⟨names_nodup op, .head _, by cases op <;> decide⟩
    ⟨names_nodup op, .tail _ (.head _), by cases op <;> decide⟩
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.NatArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed memory fun later _ =>
      ⟨Contract.NatArith.family.ofExtent_admits later,
        MpzGhost.natOf_taggedWord _ _ firstSmall, MpzGhost.natOf_taggedWord _ _ secondSmall⟩

/-- **The satisfiability instance of `natBitwise_callReturn` on a heap argument.** At
`testRuntime base`, from the memory after an allocation on `[0, 16 + code (2 ^ 63))`, whose block
`MpzGhost.ofExtent` reads as `2 ^ 63`, on the pointer to that block and the tagged `3`, the function of `op` runs back to every caller with a
result that `ofExtent` reads in the final memory as `op.contract.apply (2 ^ 63) 3`. -/
theorem natBitwise_heap_returns (op : TaggedBitwise) (base : Interface) (start : Memory.State) :
    CallReturnsNat (bitwiseProgram op) (testRuntime base) MpzGhost.ofExtent
      (op.function pointer subIds) [.pointer start.nextBlock Offset.zero, .long (taggedWord 3)]
      (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).1
      (op.contract.apply (2 ^ 63) 3) := by
  have valid := start.allocate_validBlock_new 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))
  have fresh : (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).2 =
      start.nextBlock := rfl
  rw [fresh] at valid
  refine natBitwise_callReturn op (program := bitwiseProgram op) (runtime := testRuntime base)
    (ids := subIds) (headerIds := headerIds) (by decide)
    ⟨names_nodup op, .head _, by cases op <;> decide⟩
    ⟨names_nodup op, .tail _ (.head _), by cases op <;> decide⟩
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.NatArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed _ fun later preservation =>
      ⟨Contract.NatArith.family.ofExtent_admits later, ?_,
        MpzGhost.natOf_taggedWord _ _ (by decide)⟩
  simp only [MpzGhost.natOf, ite_true]
  rw [MpzGhost.ofExtent_preserved preservation valid, MpzGhost.ofExtent_allocate]
  rfl

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms natBitwise_computes natLand_computes natLor_computes natBitwise_tagged_returns
  natBitwise_heap_returns

end CertiLeanTest.Header.NatBitwise
