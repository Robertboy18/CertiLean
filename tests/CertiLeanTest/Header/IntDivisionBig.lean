/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Contract.Rows.Int.DivisionBig
import CertiLeanTest.Header.IntDivisionSmall
import CertiLeanTest.Header.IntArithBig
import CertiLean.Tactic.Axioms

/-!
# The four `Int` division functions in checked programs, under the contracts

Scope: `Tactic.Header.IntArithBig.heap_callReturnInt`, `division_heap_callReturn`,
`division_small_callReturn`, `division_overflow_callReturn`, `DivisionTargets.callReturn` and
`division_callReturn`.

* `bigProgram op`: a checked program with the callees of `IntDivisionSmall.testProgram` (the
  adapted external `lean_is_scalar`, the Clight1 `lean_scalar_to_int` and `lean_scalar_to_int64`,
  the inline header's `lean_unbox`, the Clight1 `lean_int64_to_int` and `lean_box` of LP64), the
  Clight1 function `IntArithClight.Division.function op`, at `IntDivisionSmall.bigId` the
  external of the contract of its slow path (`lean_int_big_div`, `lean_int_big_mod`,
  `lean_int_big_ediv` or `lean_int_big_emod`), for each operation, and the external of the
  contract of `lean_big_int64_to_int`.
* `bigTargets`: the call targets of `bigProgram op` form a `DivisionTargets`.
* `heap_built`: on a pointer and the scalar object of a small `b`, the slow path builds its result
  (`Contract.IntArith.effect`) for the quotients, and for the remainders when `b ≠ 0`.
* `division_heap_returns`: at `IntArithBig.testRuntime base`, the runtime of `base` with the
  adapted `lean_is_scalar` and the contracts of `Contract.IntArith.family` at
  `MpzGhost.ofExtent`, the premises of `division_heap_callReturn` hold from the memory after an
  allocation that `ofExtent` reads as `-2 ^ 40`, on the pointer to that block and the scalar object
  of every small `b` of `heap_built`; `quotient_heap_zero` is its instance at the zero divisor,
  whose quotients are `0`.
* `overflow_returns`: the premises of `division_overflow_callReturn` hold there for the
  quotients, from every memory, and the result is `2 ^ 31`.
* `division_tagged_returns` and `seven_returns`: the premises of `DivisionTargets.callReturn` hold
  there on the scalar objects of every small `a` and `b`, and for every operation at `a = 7` and
  `b = 2`.
* `seven_noOverflow_returns`: the premises of `division_callReturn` hold there for every operation
  at `a = 7` and `b = 2`.
* `division_pointer_returns`: the premises of `DivisionTargets.callReturn` hold on the pointer to
  the block that `ofExtent` reads as `-2 ^ 40` and the scalar object of every small `b` of
  `heap_built`.

A remainder of a big `Int` by the tagged zero returns that argument itself, which these runs do not
cover. This is a satisfiability instance at one program per operation, not a generated program.
-/

namespace CertiLeanTest.Header.IntDivisionBig

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.Tactic.Header.IntArithBig
open CertiLean.EmitC.IntArithClight (Division clight1Int64ToIntFunction)
open CertiLean.Source.Model (IntSmall intPayload)
open CertiLeanTest.Header.Int64SintSmall (headerIds ids boxIds)
open CertiLeanTest.Header.IntDivisionSmall (testPointer divisionIds bigId unboxId
  scalarArgumentId scalarTemporaryId divisionId readerFunction divisionFunction calleeDefinitions)
open CertiLeanTest.Header.IntArithBig (testRuntime heap_reads)

/-- The program input of the callees of `IntDivisionSmall.testInput`, the function of `op`, the
external of the contract of its slow path at `bigId` and that of `lean_big_int64_to_int`. -/
def bigInput (op : Division) : Clight.ProgramInput where
  compositeTypes := []
  definitions := calleeDefinitions ++
    [(divisionId op, .function (.internal (divisionFunction op))),
      (bigId, .function (.external
        (Contract.IntArith.family.entry (.big op.contract)).external [testPointer, testPointer]
        testPointer Clight.defaultCallingConvention)),
      (ids.bigInt64ToInt, .function (.external
        (Contract.IntArith.family.entry .int64ToInt).external [ScalarClight.signedLongType]
        testPointer Clight.defaultCallingConvention))]
  publicNames := []
  main := divisionId op

/-- The checked program of `bigInput op`. -/
def bigProgram (op : Division) : CheckedProgram where
  input := bigInput op
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- The names of `bigInput op` are distinct. -/
theorem bigNames_nodup (op : Division) :
    ((bigProgram op).input.definitions.map Prod.fst).Nodup := by
  cases op <;> decide

/-- A callee definition is a definition of `bigInput op`. -/
theorem mem_bigCallee {op : Division} {entry : Clight.Ident × Clight.GlobDef}
    (member : entry ∈ calleeDefinitions) : entry ∈ (bigProgram op).input.definitions :=
  List.mem_append_left _ member

/-- The call target of `lean_is_scalar` in the function of `op`. -/
theorem isScalarTarget (op : Division) :
    ExternalTarget (bigProgram op) (divisionFunction op) ids.isScalar AdaptedHeader.isScalar
      [testPointer] AdaptedHeader.uint8Type Clight.defaultCallingConvention :=
  ⟨bigNames_nodup op, mem_bigCallee (.head _), by cases op <;> decide⟩

/-- The call target of the reader of `op` in its function. -/
theorem readerTarget (op : Division) :
    CallTarget (bigProgram op) (divisionFunction op) (op.reader ids divisionIds)
      (readerFunction op) :=
  ⟨bigNames_nodup op, mem_bigCallee (by cases op <;> first | exact .tail _ (.head _) |
      exact .tail _ (.tail _ (.head _))), by cases op <;> decide⟩

/-- The call target of `lean_unbox` in the reader of `op`. -/
theorem unboxTarget (op : Division) :
    CallTarget (bigProgram op) (readerFunction op) unboxId
      (Clight1Header.unboxFunction headerIds) :=
  ⟨bigNames_nodup op, mem_bigCallee (.tail _ (.tail _ (.tail _ (.head _)))), by
    cases op <;> decide⟩

/-- The call target of `lean_int64_to_int` in the function of `op`. -/
theorem int64ToIntTarget (op : Division) :
    CallTarget (bigProgram op) (divisionFunction op) ids.int64ToInt
      (clight1Int64ToIntFunction testPointer ids) :=
  ⟨bigNames_nodup op, mem_bigCallee (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), by
    cases op <;> decide⟩

/-- The call target of `lean_box` in `lean_int64_to_int`. -/
theorem boxTarget (op : Division) :
    CallTarget (bigProgram op) (clight1Int64ToIntFunction testPointer ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds) :=
  ⟨bigNames_nodup op, mem_bigCallee (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
    by decide⟩

/-- The call target of `lean_box` in the function of a quotient. -/
theorem zeroBoxTarget (op : Division) (_ : op.quotient = true) :
    CallTarget (bigProgram op) (divisionFunction op) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds) :=
  ⟨bigNames_nodup op, mem_bigCallee (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
    by cases op <;> decide⟩

/-- The call target of the slow path in the function of `op`: the external of its contract. -/
theorem bigTarget (op : Division) :
    ExternalTarget (bigProgram op) (divisionFunction op) bigId
      (Contract.IntArith.family.entry (.big op.contract)).external [testPointer, testPointer]
      testPointer Clight.defaultCallingConvention :=
  ⟨bigNames_nodup op, List.mem_append_right _ (.tail _ (.head _)), by cases op <;> decide⟩

/-- The call target of `lean_big_int64_to_int` in `lean_int64_to_int`: the external of its
contract. -/
theorem bigInt64ToIntTarget (op : Division) :
    ExternalTarget (bigProgram op) (clight1Int64ToIntFunction testPointer ids) ids.bigInt64ToInt
      (Contract.IntArith.family.entry .int64ToInt).external [ScalarClight.signedLongType]
      testPointer Clight.defaultCallingConvention :=
  ⟨bigNames_nodup op, List.mem_append_right _ (.tail _ (.tail _ (.head _))), by decide⟩

/-- **The satisfiability instance of `DivisionTargets`**: the call targets of `bigProgram op`, at
every runtime. -/
theorem bigTargets (runtime : Interface) (op : Division) :
    DivisionTargets (bigProgram op) runtime op ids divisionIds headerIds bigId unboxId
      scalarArgumentId scalarTemporaryId boxIds :=
  ⟨isScalarTarget op, readerTarget op, .internal rfl (unboxTarget op), int64ToIntTarget op,
    boxTarget op, zeroBoxTarget op, rfl, bigInt64ToIntTarget op, bigTarget op⟩

/-- **The premise `built` holds on a pointer and a small `b`**: the slow path of a quotient
always builds its result, that of a remainder when `b ≠ 0` (`Effect.remainder`). -/
theorem heap_built (op : Division) (block : Block) {b : Int} (small : IntSmall b)
    (nonzero : op.quotient = false → b ≠ 0) :
    op.contract.effect (.pointer block Offset.zero) (.long (taggedWord (intPayload b))) =
      .built := by
  cases op
  case tmod | emod =>
    refine ite_eq_right fun same => nonzero rfl ?_
    have scalars := congrArg Contract.IntArith.scalar same
    have zero := Contract.IntArith.scalar_tagged (a := 0) (by decide)
    rw [show intPayload 0 = 0 by decide] at zero
    rwa [Contract.IntArith.scalar_tagged small, zero] at scalars
  all_goals rfl

/-- **The satisfiability instance of `division_heap_callReturn`.** At `testRuntime base`, from
the memory after an allocation on `[0, 16 + code (-2 ^ 40))`, on the pointer to that block and the
scalar object of every small `b`, `b ≠ 0` for the remainders, the function of `op` in
`bigProgram op` runs back to every caller with a result that `ofExtent` reads in the final memory
as `op.contract.apply (-2 ^ 40) b`. -/
theorem division_heap_returns (base : Interface) (op : Division) (start : Memory.State) {b : Int}
    (small : IntSmall b) (nonzero : op.quotient = false → b ≠ 0) :
    CallReturnsInt (bigProgram op) (testRuntime base) MpzGhost.ofExtent (divisionFunction op)
      [.pointer start.nextBlock Offset.zero, .long (taggedWord (intPayload b))]
      (start.allocate 0 (16 + MpzGhost.code (-2 ^ 40))).1 (op.contract.apply (-2 ^ 40) b) :=
  division_heap_callReturn (program := bigProgram op) (runtime := testRuntime base) op
    (by cases op <;> decide) (isScalarTarget op) (bigTarget op)
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.IntArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed (Or.inl ⟨_, _, rfl, rfl⟩) (heap_built op _ small nonzero) _
    fun later preservation =>
      ⟨Contract.IntArith.family.ofExtent_admits later, heap_reads start later preservation,
        Contract.IntArith.intOf_tagged _ _ small⟩

/-- **The zero divisor on a heap argument**: the quotients of `-2 ^ 40` by the tagged zero call
the slow path, which returns `0`. -/
theorem quotient_heap_zero (base : Interface) (op : Division) (quotient : op.quotient = true)
    (start : Memory.State) :
    CallReturnsInt (bigProgram op) (testRuntime base) MpzGhost.ofExtent (divisionFunction op)
      [.pointer start.nextBlock Offset.zero, .long (taggedWord (intPayload 0))]
      (start.allocate 0 (16 + MpzGhost.code (-2 ^ 40))).1 0 := by
  have zero : op.contract.apply (-2 ^ 40) 0 = 0 := by
    cases op <;> first | decide | exact absurd quotient (by decide)
  have returns := division_heap_returns base op start (b := 0) (by decide)
    fun remainder => absurd (quotient.symm.trans remainder) (by decide)
  rwa [zero] at returns

/-- **The satisfiability instance of `division_overflow_callReturn`.** At `testRuntime base`,
from every memory, on the scalar objects of `-2 ^ 31` and `-1`, the function of a quotient in
`bigProgram op` runs back to every caller with a fresh block that `ofExtent` reads in the final
memory as `2 ^ 31`. -/
theorem overflow_returns (base : Interface) (op : Division) (quotient : op.quotient = true)
    (memory : Memory.State) :
    CallReturnsInt (bigProgram op) (testRuntime base) MpzGhost.ofExtent (divisionFunction op)
      [.long (taggedWord (intPayload (-2 ^ 31))), .long (taggedWord (intPayload (-1)))] memory
      (2 ^ 31) := by
  have returns := division_overflow_callReturn (program := bigProgram op)
    (runtime := testRuntime base)
    (scalarUnbox := unboxId) (scalarArgument := scalarArgumentId)
    (scalarTemporary := scalarTemporaryId) op quotient (by cases op <;> decide)
    (isScalarTarget op) (readerTarget op) (.internal rfl (unboxTarget op)) (int64ToIntTarget op)
    (bigInt64ToIntTarget op) ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.IntArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed memory fun later _ => Contract.IntArith.family.ofExtent_admits later
  have value : op.contract.apply (-2 ^ 31) (-1) = 2 ^ 31 := by
    cases op <;> first | decide | exact absurd quotient (by decide)
  rwa [value] at returns

/-- **The satisfiability instance of `DivisionTargets.callReturn` on two scalar objects.** At
`testRuntime base`, from every memory, on the scalar objects of every small `a` and `b`, the
function of `op` in `bigProgram op` runs back to every caller with a result that `ofExtent` reads
in the final memory as `op.contract.apply a b`. -/
theorem division_tagged_returns (base : Interface) (op : Division) (memory : Memory.State)
    {a b : Int} (firstSmall : IntSmall a) (secondSmall : IntSmall b) :
    CallReturnsInt (bigProgram op) (testRuntime base) MpzGhost.ofExtent (divisionFunction op)
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))] memory
      (op.contract.apply a b) :=
  (bigTargets (testRuntime base) op).callReturn (by cases op <;> decide)
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.IntArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed (Contract.IntArith.effect_long _ _ _) memory fun later _ =>
      ⟨Contract.IntArith.family.ofExtent_admits later,
        Contract.IntArith.intOf_tagged _ _ firstSmall,
        Contract.IntArith.intOf_tagged _ _ secondSmall⟩

/-- `division_tagged_returns` at `a = 7` and `b = 2`, for every operation (`3`, `1`, `3` and
`1`). -/
theorem seven_returns (base : Interface) (op : Division) (memory : Memory.State) :
    CallReturnsInt (bigProgram op) (testRuntime base) MpzGhost.ofExtent (divisionFunction op)
      [.long (taggedWord (intPayload 7)), .long (taggedWord (intPayload 2))] memory
      (op.contract.apply 7 2) :=
  division_tagged_returns base op memory (by decide) (by decide)

/-- **The satisfiability instance of `DivisionTargets.callReturn` on a heap argument.** At
`testRuntime base`, from the memory after an allocation on `[0, 16 + code (-2 ^ 40))`, on the
pointer to that block and the scalar object of every small `b`, `b ≠ 0` for the remainders, the
function of `op` in `bigProgram op` runs back to every caller with a result that `ofExtent` reads in
the final memory as `op.contract.apply (-2 ^ 40) b`. -/
theorem division_pointer_returns (base : Interface) (op : Division) (start : Memory.State)
    {b : Int} (small : IntSmall b) (nonzero : op.quotient = false → b ≠ 0) :
    CallReturnsInt (bigProgram op) (testRuntime base) MpzGhost.ofExtent (divisionFunction op)
      [.pointer start.nextBlock Offset.zero, .long (taggedWord (intPayload b))]
      (start.allocate 0 (16 + MpzGhost.code (-2 ^ 40))).1 (op.contract.apply (-2 ^ 40) b) :=
  (bigTargets (testRuntime base) op).callReturn (by cases op <;> decide)
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.IntArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed (heap_built op _ small nonzero) _ fun later preservation =>
      ⟨Contract.IntArith.family.ofExtent_admits later, heap_reads start later preservation,
        Contract.IntArith.intOf_tagged _ _ small⟩

/-- **The satisfiability instance of `division_callReturn`.** At `testRuntime base`, from every
memory, on the scalar objects of `7` and `2`, the premises of `division_callReturn` hold with no
target for `lean_big_int64_to_int`, for every operation. -/
theorem seven_noOverflow_returns (base : Interface) (op : Division) (memory : Memory.State) :
    CallReturnsInt (bigProgram op) (testRuntime base) MpzGhost.ofExtent (divisionFunction op)
      [.long (taggedWord (intPayload 7)), .long (taggedWord (intPayload 2))] memory
      (op.contract.apply 7 2) :=
  division_callReturn (program := bigProgram op) (runtime := testRuntime base)
    (scalarUnbox := unboxId) (scalarArgument := scalarArgumentId)
    (scalarTemporary := scalarTemporaryId) op boxIds (by cases op <;> decide)
    (isScalarTarget op) (readerTarget op) (.internal rfl (unboxTarget op)) (int64ToIntTarget op)
    (boxTarget op) (zeroBoxTarget op) rfl (bigTarget op)
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.IntArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed (Contract.IntArith.effect_long _ _ _)
    (fun overflow => absurd overflow.2.2 (by decide)) memory fun later _ =>
      ⟨Contract.IntArith.family.ofExtent_admits later,
        Contract.IntArith.intOf_tagged _ _ (by decide),
        Contract.IntArith.intOf_tagged _ _ (by decide)⟩

/-- info: #assert_axioms: checked 14, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms bigNames_nodup heap_built division_heap_returns quotient_heap_zero
  overflow_returns division_tagged_returns seven_returns division_pointer_returns
  readerTarget bigTarget zeroBoxTarget bigInt64ToIntTarget seven_noOverflow_returns bigTargets

end CertiLeanTest.Header.IntDivisionBig
