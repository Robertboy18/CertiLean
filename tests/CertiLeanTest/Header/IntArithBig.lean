/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Contract.Rows.Int.ArithRun
import CertiLeanTest.Header.Int64SintSmall
import CertiLeanTest.Header.IntDivisionSmall
import CertiLean.Tactic.Axioms

/-!
# `lean_int_neg`, `lean_int_add`, `lean_int_sub` and `lean_int_mul` in checked programs, under the
contracts

Scope: `Tactic.Header.IntArithBig` and `Tactic.Header.IntArithRun`.

* `testProgram kind`: a checked program with the adapted external `lean_is_scalar`, the Clight1
  `lean_scalar_to_int64`, the header's `lean_unbox`, the Clight1 `lean_int64_to_int` and
  `lean_box` of LP64, the externals of the contracts of `lean_big_int64_to_int` and of the slow
  path of `kind` (`lean_int_big_neg`, `lean_int_big_add`, `lean_int_big_sub` or
  `lean_int_big_mul`), and the Clight1 function of `kind`, for each kind of the fast path.
* `testRuntime base`: the runtime of `base` with the adapted `lean_is_scalar` and the contracts of
  `Contract.IntArith.family` at `MpzGhost.ofExtent`.
* `int64ToInt_big_returns` and `int64ToInt_big_returns_bound`: the premises of
  `int64ToInt_big_callReturn` hold there, on the word of every `v` of the `int64_t` range that is
  not small, from every memory, and at `v = 2 ^ 31`.
* `intBinary_small_returns`: the premises of `intBinary_small_callReturn` hold there, on the scalar
  objects of every small `a` and `b` with a small result, from every memory.
* `intBinary_overflow_returns` and `intAdd_overflow_returns`: the premises of
  `intBinary_overflow_callReturn` hold there, on the scalar objects of every small `a` and `b`
  whose result is not small, from every memory, and at `.add`, `a = b = 2 ^ 31 - 1`.
* `intBinary_heap_returns`: the premises of `intBinary_heap_callReturn` hold there, from the memory
  after an allocation that `ofExtent` reads as `-2 ^ 40`, on the pointer to that block and the
  scalar object of every small `b`.
* `intBinary_tagged_returns` and `intBinary_pointer_returns`: the premises of
  `intBinary_callReturn` hold there, on the scalar objects of every small `a` and `b` from every
  memory, and on the block that `ofExtent` reads as `-2 ^ 40` and the scalar object of every small
  `b`.
* `intNeg_small_returns`, `intNeg_overflow_returns` with `intNeg_overflow_returns_bound`, and
  `intNeg_heap_returns`: the premises of `intNeg_small_callReturn`, `intNeg_overflow_callReturn`
  and `intNeg_heap_callReturn` hold there, on the scalar object of every small `a` with a small
  negation, of every small `a` whose negation is not small and of `a = -2 ^ 31`, and on the block
  that `ofExtent` reads as `-2 ^ 40`, which is the contract of `lean_int_big_neg` at work.

Each result that is not small points to a fresh block (`CallReturnsInt`). The sum of two
`2 ^ 31 - 1`, the negation of `-2 ^ 31` and every result on the block of `-2 ^ 40` but one are not
small. The exception is the product of `-2 ^ 40` and the small argument `0`: it is `0`, which is
small, so for it `CallReturnsInt` states only that the ghost reads the result as `0`.

* `routeRuntime base entry entryHeap`: the runtime of `base` with the adapted `lean_is_scalar` and
  the contracts of `Contract.IntArith.family` at the route ghost `MpzGhost.withWord entry
  entryHeap`, which includes them (`routeRuntime_includes`).
* `route_returnsEval`: the premise `returns` of `IntArithRun.clightCallRunAt` holds there for the
  function of every kind but the divisions (`IntArithRun.returnsEval_of` at `intNeg_callReturn`
  and `intBinary_callReturn`; `IntDivisionBig` runs the divisions).
* `route_callsRefineAt`: the conclusion of `IntArithRun.callsRefineAt_prim` there, for every kind
  but the divisions and the module without declarations.
* `smallStep` and `route_small_runAt`, `bigStep` and `route_big_runAt`, `negStep` and
  `route_neg_runAt`: a source step of `Int.add` with a small result (`1 + 2`), one with a result
  that is not small (`(2 ^ 31 - 1) + (2 ^ 31 - 1)`, one fresh MPZ object) and a step of `Int.neg`
  with a result that is not small (`-(-2 ^ 31)`, one fresh MPZ object), each with its
  `ClightCallRunAt` at the invariant of the route (`IntArithRun.clightCallRunAt_mpzTied`). The
  four kinds never return an argument itself (`IntArithRun.retained?_intOp`), so they have no
  retained step.
-/

namespace CertiLeanTest.Header.IntArithBig

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.Tactic.Header
open CertiLean.Tactic.Header.IntArithBig
open CertiLean.EmitC.IntArithClight (Kind Operation clight1Int64ToIntFunction
  clight1IntBinaryFunction clight1IntNegFunction)
open CertiLean.Source.Model (IntSmall intPayload)
open CertiLeanTest.Header.Int64SintSmall (headerIds ids boxIds)
open CertiLeanTest.Header.IntDivisionSmall (divisionIds)

/-- The `lean_object *` of the inline header. -/
abbrev pointer : Clight.CType := InlineHeaderClight.objectPointerType headerIds

/-- The identifier of the slow path of the kind, `31`. -/
abbrev bigId : Clight.Ident := .bit1 (.bit1 (.bit1 (.bit1 .one)))

/-- The internal `lean_unbox` that `lean_scalar_to_int64` calls, `32`. -/
abbrev unboxId : Clight.Ident := .bit0 (.bit0 (.bit0 (.bit0 (.bit0 .one))))

/-- The parameter of `lean_scalar_to_int64`, `33`. -/
abbrev scalarArgumentId : Clight.Ident := .bit1 (.bit0 (.bit0 (.bit0 (.bit0 .one))))

/-- The temporary of `lean_scalar_to_int64`, `34`. -/
abbrev scalarTemporaryId : Clight.Ident := .bit0 (.bit1 (.bit0 (.bit0 (.bit0 .one))))

/-- The identifier of the function of the kind, `35`. -/
abbrev functionId : Clight.Ident := .bit1 (.bit1 (.bit0 (.bit0 (.bit0 .one))))

/-- The Clight1 `lean_scalar_to_int64` of the test programs. -/
abbrev scalarToInt64Function : Clight.Function :=
  NatCompareClight.clight1ScalarToIntFunction pointer unboxId scalarArgumentId scalarTemporaryId
    ScalarClight.signedLongType

/-- The program input of the adapted `lean_is_scalar`, `lean_scalar_to_int64`, `lean_unbox`,
`lean_int64_to_int`, `lean_box`, the externals of the contracts of `lean_big_int64_to_int` and of
the slow path of `kind`, and the function of `kind`. -/
def testInput (kind : Kind) : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(ids.isScalar, .function (.external AdaptedHeader.isScalar [pointer]
        AdaptedHeader.uint8Type Clight.defaultCallingConvention)),
      (ids.scalarToInt64, .function (.internal scalarToInt64Function)),
      (unboxId, .function (.internal (Clight1Header.unboxFunction headerIds))),
      (ids.int64ToInt, .function (.internal (clight1Int64ToIntFunction pointer ids))),
      (ids.box, .function (.internal
        (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))),
      (ids.bigInt64ToInt, .function (.external
        (Contract.IntArith.family.entry .int64ToInt).external [ScalarClight.signedLongType]
        pointer Clight.defaultCallingConvention)),
      (bigId, .function (.external
        (Contract.IntArith.family.entry (IntArithRun.slow kind)).external (kind.parameters pointer)
        pointer Clight.defaultCallingConvention)),
      (functionId, .function (.internal (kind.function pointer ids divisionIds bigId)))]
  publicNames := []
  main := functionId

/-- The checked program of `testInput kind`. -/
def testProgram (kind : Kind) : CheckedProgram where
  input := testInput kind
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- The definition names of `testProgram kind` are distinct. -/
theorem namesNodup (kind : Kind) :
    ((testProgram kind).input.definitions.map Prod.fst).Nodup := by
  rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;> decide

/-- `lean_is_scalar`, `lean_scalar_to_int64`, `lean_int64_to_int` and the slow path name no
parameter or local variable of the function of `kind`. -/
theorem functionAbsent (kind : Kind) {identifier : Clight.Ident}
    (named : identifier ∈ [ids.isScalar, ids.scalarToInt64, ids.int64ToInt, bigId]) :
    identifier ∉ ((kind.function pointer ids divisionIds bigId).parameters ++
      (kind.function pointer ids divisionIds bigId).variables).map Prod.fst := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at named
  rcases named with rfl | rfl | rfl | rfl <;>
    rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;> decide

/-- The call target of `lean_is_scalar` in the function of `kind`. -/
theorem isScalarTarget (kind : Kind) :
    ExternalTarget (testProgram kind) (kind.function pointer ids divisionIds bigId)
      ids.isScalar AdaptedHeader.isScalar [pointer] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention :=
  ⟨namesNodup kind, .head _, functionAbsent kind (by decide)⟩

/-- The call target of `lean_scalar_to_int64` in the function of `kind`. -/
theorem scalarToInt64Target (kind : Kind) :
    CallTarget (testProgram kind) (kind.function pointer ids divisionIds bigId)
      ids.scalarToInt64 scalarToInt64Function :=
  ⟨namesNodup kind, .tail _ (.head _), functionAbsent kind (by decide)⟩

/-- The call target of `lean_unbox` in `lean_scalar_to_int64`. -/
theorem unboxTarget (kind : Kind) :
    CallTarget (testProgram kind) scalarToInt64Function unboxId
      (Clight1Header.unboxFunction headerIds) :=
  ⟨namesNodup kind, .tail _ (.tail _ (.head _)), by decide⟩

/-- The call target of `lean_int64_to_int` in the function of `kind`. -/
theorem int64ToIntTarget (kind : Kind) :
    CallTarget (testProgram kind) (kind.function pointer ids divisionIds bigId)
      ids.int64ToInt (clight1Int64ToIntFunction pointer ids) :=
  ⟨namesNodup kind, .tail _ (.tail _ (.tail _ (.head _))),
    functionAbsent kind (by decide)⟩

/-- The call target of `lean_box` in `lean_int64_to_int`. -/
theorem boxTarget (kind : Kind) :
    CallTarget (testProgram kind) (clight1Int64ToIntFunction pointer ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds) :=
  ⟨namesNodup kind, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), by decide⟩

/-- The call target of `lean_big_int64_to_int` in `lean_int64_to_int`: the external of its
contract. -/
theorem bigInt64ToIntTarget (kind : Kind) :
    ExternalTarget (testProgram kind) (clight1Int64ToIntFunction pointer ids)
      ids.bigInt64ToInt (Contract.IntArith.family.entry .int64ToInt).external
      [ScalarClight.signedLongType] pointer Clight.defaultCallingConvention :=
  ⟨namesNodup kind, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), by decide⟩

/-- The call target of the slow path in the function of `kind`: the external of its
contract. -/
theorem bigTarget (kind : Kind) :
    ExternalTarget (testProgram kind) (kind.function pointer ids divisionIds bigId)
      bigId (Contract.IntArith.family.entry (IntArithRun.slow kind)).external
      (kind.parameters pointer) pointer Clight.defaultCallingConvention :=
  ⟨namesNodup kind, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
    functionAbsent kind (by decide)⟩

/-- The runtime of `base` with the adapted `lean_is_scalar` and the contracts of
`Contract.IntArith.family` at `MpzGhost.ofExtent`. -/
abbrev testRuntime (base : Interface) : Interface :=
  externalUnion (IsScalarRuntimeLayer.extend base)
    (ContractLayer.Call Contract.IntArith.family.entries MpzGhost.ofExtent
      (IsScalarRuntimeLayer.extend base))

/-- **The satisfiability instance of `int64ToInt_big_callReturn`.** At `testRuntime base`, from
every memory, on the word of every `v` of the `int64_t` range that is not small,
`lean_int64_to_int` of `testProgram kind` runs back to every caller with a result that
`ofExtent` reads in the final memory as `v`. -/
theorem int64ToInt_big_returns (base : Interface) (kind : Kind) (memory : Memory.State)
    {v : Int} (range : -2 ^ 63 ≤ v ∧ v < 2 ^ 63) (large : ¬ IntSmall v) :
    CallReturnsInt (testProgram kind) (testRuntime base) MpzGhost.ofExtent
      (clight1Int64ToIntFunction pointer ids) [.long (Contract.IntArith.int64Word v)] memory v :=
  int64ToInt_big_callReturn (program := testProgram kind) (runtime := testRuntime base)
    (bigInt64ToIntTarget kind)
    (Contract.IntArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed range large memory fun later _ =>
      Contract.IntArith.family.ofExtent_admits later

/-- The instance of `int64ToInt_big_returns` at `v = 2 ^ 31`, which is in the `int64_t` range and
not small. -/
theorem int64ToInt_big_returns_bound (base : Interface) (kind : Kind)
    (memory : Memory.State) :
    CallReturnsInt (testProgram kind) (testRuntime base) MpzGhost.ofExtent
      (clight1Int64ToIntFunction pointer ids) [.long (Contract.IntArith.int64Word (2 ^ 31))]
      memory (2 ^ 31) :=
  int64ToInt_big_returns base kind memory (by decide) (by decide)

/-- **The satisfiability instance of `intBinary_small_callReturn`.** At `testRuntime base`, from
every memory, on the scalar objects of small `a` and `b` whose result is small, the function of
`operation` in `testProgram (.binary operation)` runs back to every caller with a result that
`ofExtent` reads in the final memory as `operation.apply a b`. -/
theorem intBinary_small_returns (base : Interface) (operation : Operation)
    (memory : Memory.State) {a b : Int} (firstSmall : IntSmall a) (secondSmall : IntSmall b)
    (resultSmall : IntSmall (operation.apply a b)) :
    CallReturnsInt (testProgram (.binary operation)) (testRuntime base) MpzGhost.ofExtent
      (clight1IntBinaryFunction operation pointer ids bigId)
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))] memory
      (operation.apply a b) :=
  intBinary_small_callReturn (program := testProgram (.binary operation))
    (runtime := testRuntime base)
    (scalarUnbox := unboxId) (scalarArgument := scalarArgumentId)
    (scalarTemporary := scalarTemporaryId) operation boxIds (by decide) (by decide)
    (isScalarTarget (.binary operation)) (scalarToInt64Target (.binary operation))
    (.internal rfl (unboxTarget (.binary operation)))
    (int64ToIntTarget (.binary operation)) (boxTarget (.binary operation)) rfl
    ((IsScalarRuntimeLayer.includes_extend base).lift _) MpzGhost.ofExtent firstSmall
    secondSmall resultSmall memory

/-- **The satisfiability instance of `intBinary_overflow_callReturn`.** At `testRuntime base`, from
every memory, on the scalar objects of small `a` and `b` whose result is not small, the function of
`operation` in `testProgram (.binary operation)` runs back to every caller with a result that
`ofExtent` reads in the final memory as `operation.apply a b`, on a fresh block. -/
theorem intBinary_overflow_returns (base : Interface) (operation : Operation)
    (memory : Memory.State) {a b : Int} (firstSmall : IntSmall a) (secondSmall : IntSmall b)
    (resultLarge : ¬ IntSmall (operation.apply a b)) :
    CallReturnsInt (testProgram (.binary operation)) (testRuntime base) MpzGhost.ofExtent
      (clight1IntBinaryFunction operation pointer ids bigId)
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))] memory
      (operation.apply a b) :=
  intBinary_overflow_callReturn (program := testProgram (.binary operation))
    (runtime := testRuntime base)
    (scalarUnbox := unboxId) (scalarArgument := scalarArgumentId)
    (scalarTemporary := scalarTemporaryId) operation (by decide) (by decide)
    (isScalarTarget (.binary operation)) (scalarToInt64Target (.binary operation))
    (.internal rfl (unboxTarget (.binary operation)))
    (int64ToIntTarget (.binary operation)) (bigInt64ToIntTarget (.binary operation))
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.IntArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed firstSmall secondSmall resultLarge memory fun later _ =>
      Contract.IntArith.family.ofExtent_admits later

/-- The instance of `intBinary_overflow_returns` at `.add` and `a = b = 2 ^ 31 - 1`, which are
small, with the sum `2 ^ 32 - 2`, which is not. -/
theorem intAdd_overflow_returns (base : Interface) (memory : Memory.State) :
    CallReturnsInt (testProgram (.binary .add)) (testRuntime base) MpzGhost.ofExtent
      (clight1IntBinaryFunction .add pointer ids bigId)
      [.long (taggedWord (intPayload (2 ^ 31 - 1))), .long (taggedWord (intPayload (2 ^ 31 - 1)))]
      memory (2 ^ 32 - 2) := by
  have returns := intBinary_overflow_returns base .add memory (a := 2 ^ 31 - 1)
    (b := 2 ^ 31 - 1) (by decide) (by decide) (by decide)
  rwa [show Operation.add.apply (2 ^ 31 - 1) (2 ^ 31 - 1) = 2 ^ 32 - 2 by decide] at returns

/-- The memory after an allocation on `[0, 16 + code (-2 ^ 40))` from `start`, whose new block
`MpzGhost.ofExtent` reads as `-2 ^ 40` in every memory that preserves the blocks. -/
theorem heap_reads (start : Memory.State) (later : Memory.State)
    (preservation : (start.allocate 0 (16 + MpzGhost.code (-2 ^ 40))).1.PreservesExistingBlocks
      later) :
    MpzGhost.ofExtent.intOf later (.pointer start.nextBlock Offset.zero) = some (-2 ^ 40) := by
  have valid := start.allocate_validBlock_new 0 (16 + MpzGhost.code (-2 ^ 40))
  have fresh : (start.allocate 0 (16 + MpzGhost.code (-2 ^ 40))).2 = start.nextBlock := rfl
  rw [fresh] at valid
  simp only [MpzGhost.intOf, ite_true]
  rw [MpzGhost.ofExtent_preserved preservation valid, MpzGhost.ofExtent_allocate]
  exact ite_eq_right (by decide)

/-- **The satisfiability instance of `intBinary_heap_callReturn`.** At `testRuntime base`, from the
memory after an allocation on `[0, 16 + code (-2 ^ 40))`, on the pointer to that block and the
scalar object of every small `b`, the function of `operation` in `testProgram (.binary operation)`
runs back to every caller with a result that `ofExtent` reads in the final memory as
`operation.apply (-2 ^ 40) b`. -/
theorem intBinary_heap_returns (base : Interface) (operation : Operation) (start : Memory.State)
    {b : Int} (small : IntSmall b) :
    CallReturnsInt (testProgram (.binary operation)) (testRuntime base) MpzGhost.ofExtent
      (clight1IntBinaryFunction operation pointer ids bigId)
      [.pointer start.nextBlock Offset.zero, .long (taggedWord (intPayload b))]
      (start.allocate 0 (16 + MpzGhost.code (-2 ^ 40))).1 (operation.apply (-2 ^ 40) b) :=
  intBinary_heap_callReturn (program := testProgram (.binary operation))
    (runtime := testRuntime base)
    operation (by decide) (isScalarTarget (.binary operation)) (bigTarget (.binary operation))
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.IntArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed (Or.inl ⟨_, _, rfl, rfl⟩) _ fun later preservation =>
      ⟨Contract.IntArith.family.ofExtent_admits later, heap_reads start later preservation,
        Contract.IntArith.intOf_tagged _ _ small⟩

/-- **The satisfiability instance of `intBinary_callReturn` on two scalar objects.** At
`testRuntime base`, from every memory, on the scalar objects of every small `a` and `b`, the
function of `operation` in `testProgram (.binary operation)` runs back to every caller with a result
that `ofExtent` reads in the final memory as `operation.apply a b`. -/
theorem intBinary_tagged_returns (base : Interface) (operation : Operation)
    (memory : Memory.State) {a b : Int} (firstSmall : IntSmall a) (secondSmall : IntSmall b) :
    CallReturnsInt (testProgram (.binary operation)) (testRuntime base) MpzGhost.ofExtent
      (clight1IntBinaryFunction operation pointer ids bigId)
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))] memory
      (operation.apply a b) :=
  intBinary_callReturn (program := testProgram (.binary operation))
    (runtime := testRuntime base)
    (scalarUnbox := unboxId) (scalarArgument := scalarArgumentId)
    (scalarTemporary := scalarTemporaryId) operation boxIds (by decide) (by decide)
    (isScalarTarget (.binary operation)) (scalarToInt64Target (.binary operation))
    (.internal rfl (unboxTarget (.binary operation)))
    (int64ToIntTarget (.binary operation)) (boxTarget (.binary operation))
    (bigInt64ToIntTarget (.binary operation)) (bigTarget (.binary operation))
    rfl ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.IntArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed memory fun later _ =>
      ⟨Contract.IntArith.family.ofExtent_admits later,
        Contract.IntArith.intOf_tagged _ _ firstSmall,
        Contract.IntArith.intOf_tagged _ _ secondSmall⟩

/-- **The satisfiability instance of `intBinary_callReturn` on a heap argument.** At
`testRuntime base`, from the memory after an allocation on `[0, 16 + code (-2 ^ 40))`, on the
pointer to that block and the scalar object of every small `b`, the function of `operation` in
`testProgram (.binary operation)` runs back to every caller with a result that `ofExtent` reads in
the final memory as `operation.apply (-2 ^ 40) b`. -/
theorem intBinary_pointer_returns (base : Interface) (operation : Operation)
    (start : Memory.State) {b : Int} (small : IntSmall b) :
    CallReturnsInt (testProgram (.binary operation)) (testRuntime base) MpzGhost.ofExtent
      (clight1IntBinaryFunction operation pointer ids bigId)
      [.pointer start.nextBlock Offset.zero, .long (taggedWord (intPayload b))]
      (start.allocate 0 (16 + MpzGhost.code (-2 ^ 40))).1 (operation.apply (-2 ^ 40) b) :=
  intBinary_callReturn (program := testProgram (.binary operation))
    (runtime := testRuntime base)
    (scalarUnbox := unboxId) (scalarArgument := scalarArgumentId)
    (scalarTemporary := scalarTemporaryId) operation boxIds (by decide) (by decide)
    (isScalarTarget (.binary operation)) (scalarToInt64Target (.binary operation))
    (.internal rfl (unboxTarget (.binary operation)))
    (int64ToIntTarget (.binary operation)) (boxTarget (.binary operation))
    (bigInt64ToIntTarget (.binary operation)) (bigTarget (.binary operation))
    rfl ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.IntArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed _ fun later preservation =>
      ⟨Contract.IntArith.family.ofExtent_admits later, heap_reads start later preservation,
        Contract.IntArith.intOf_tagged _ _ small⟩

/-- **The satisfiability instance of `intNeg_small_callReturn`.** At `testRuntime base`, from every
memory, on the scalar object of a small `a` whose negation is small, `lean_int_neg` of
`testProgram .neg` runs back to every caller with a result that `ofExtent` reads in the final
memory as `-a`. -/
theorem intNeg_small_returns (base : Interface) (memory : Memory.State) {a : Int}
    (small : IntSmall a) (negSmall : IntSmall (-a)) :
    CallReturnsInt (testProgram .neg) (testRuntime base) MpzGhost.ofExtent
      (clight1IntNegFunction pointer ids bigId) [.long (taggedWord (intPayload a))] memory (-a) :=
  intNeg_small_callReturn (program := testProgram .neg) (runtime := testRuntime base)
    (scalarUnbox := unboxId) (scalarArgument := scalarArgumentId)
    (scalarTemporary := scalarTemporaryId) boxIds (isScalarTarget .neg)
    (scalarToInt64Target .neg) (.internal rfl (unboxTarget .neg)) (int64ToIntTarget .neg)
    (boxTarget .neg) rfl ((IsScalarRuntimeLayer.includes_extend base).lift _) MpzGhost.ofExtent
    small negSmall memory

/-- **The satisfiability instance of `intNeg_overflow_callReturn`.** At `testRuntime base`, from
every memory, on the scalar object of a small `a` whose negation is not small, `lean_int_neg` of
`testProgram .neg` runs back to every caller with a result that `ofExtent` reads in the final
memory as `-a`, on a fresh block. -/
theorem intNeg_overflow_returns (base : Interface) (memory : Memory.State) {a : Int}
    (small : IntSmall a) (negLarge : ¬ IntSmall (-a)) :
    CallReturnsInt (testProgram .neg) (testRuntime base) MpzGhost.ofExtent
      (clight1IntNegFunction pointer ids bigId) [.long (taggedWord (intPayload a))] memory (-a) :=
  intNeg_overflow_callReturn (program := testProgram .neg) (runtime := testRuntime base)
    (scalarUnbox := unboxId) (scalarArgument := scalarArgumentId)
    (scalarTemporary := scalarTemporaryId) (isScalarTarget .neg) (scalarToInt64Target .neg)
    (.internal rfl (unboxTarget .neg)) (int64ToIntTarget .neg) (bigInt64ToIntTarget .neg)
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.IntArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed small negLarge memory fun later _ =>
      Contract.IntArith.family.ofExtent_admits later

/-- The instance of `intNeg_overflow_returns` at `a = -2 ^ 31`, which is small, with the negation
`2 ^ 31`, which is not. -/
theorem intNeg_overflow_returns_bound (base : Interface) (memory : Memory.State) :
    CallReturnsInt (testProgram .neg) (testRuntime base) MpzGhost.ofExtent
      (clight1IntNegFunction pointer ids bigId) [.long (taggedWord (intPayload (-2 ^ 31)))]
      memory (2 ^ 31) := by
  have returns := intNeg_overflow_returns base memory (a := -2 ^ 31) (by decide) (by decide)
  rwa [Int.neg_neg] at returns

/-- **The satisfiability instance of `intNeg_heap_callReturn`.** At `testRuntime base`, from the
memory after an allocation on `[0, 16 + code (-2 ^ 40))`, on the pointer to that block,
`lean_int_neg` of `testProgram .neg` calls the contract of `lean_int_big_neg` and runs back to
every caller with a result that `ofExtent` reads in the final memory as `2 ^ 40`, on a fresh
block. -/
theorem intNeg_heap_returns (base : Interface) (start : Memory.State) :
    CallReturnsInt (testProgram .neg) (testRuntime base) MpzGhost.ofExtent
      (clight1IntNegFunction pointer ids bigId) [.pointer start.nextBlock Offset.zero]
      (start.allocate 0 (16 + MpzGhost.code (-2 ^ 40))).1 (2 ^ 40) := by
  have returns := intNeg_heap_callReturn (program := testProgram .neg)
    (runtime := testRuntime base) (isScalarTarget .neg) (bigTarget .neg)
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.IntArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed rfl (start.allocate 0 (16 + MpzGhost.code (-2 ^ 40))).1
    fun later preservation =>
      ⟨Contract.IntArith.family.ofExtent_admits later, heap_reads start later preservation⟩
  rwa [Int.neg_neg] at returns

/-- The runtime of `base` with the adapted `lean_is_scalar` and the contracts of
`Contract.IntArith.family` at the route ghost `MpzGhost.withWord entry entryHeap`. -/
abbrev routeRuntime (base : Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) : Interface :=
  externalUnion (IsScalarRuntimeLayer.extend base)
    (ContractLayer.Call Contract.IntArith.family.entries (MpzGhost.withWord entry entryHeap)
      (IsScalarRuntimeLayer.extend base))

/-- `routeRuntime base entry entryHeap` includes the contracts of `Contract.IntArith.family` at
the route ghost. -/
theorem routeRuntime_includes (base : Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) :
    ContractLayer.IncludesOf Contract.IntArith.family.entries (routeRuntime base entry entryHeap)
      (MpzGhost.withWord entry entryHeap) :=
  ⟨fun call => by
    cases call with
    | entry member external_eq trace_eq rule =>
        exact Or.inr (.entry member external_eq trace_eq rule)⟩

/-- **The instance of the premise `returns` of `IntArithRun.clightCallRunAt`.** At
`routeRuntime base entry entryHeap`, the function of every kind `kind` but the divisions
(`fast`: `testProgram kind` defines no `lean_scalar_to_int`) in `testProgram kind` returns the
value of `IntArithRun.intOp kind` on every list of values that the route ghost reads as its
arguments (`IntArithRun.returnsEval_of` at `intNeg_callReturn` and `intBinary_callReturn`). -/
theorem route_returnsEval (base : Interface) (kind : Kind) (fast : kind.callsScalarToInt = false)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    IntArithRun.ReturnsEval (testProgram kind) (routeRuntime base entry entryHeap)
      (MpzGhost.withWord entry entryHeap) (IntArithRun.intOp kind)
      (kind.function pointer ids divisionIds bigId) :=
  IntArithRun.returnsEval_of
    (fun neg _ _ memory reads => by
      subst neg
      exact intNeg_callReturn (program := testProgram .neg)
        (runtime := routeRuntime base entry entryHeap)
        (scalarUnbox := unboxId) (scalarArgument := scalarArgumentId)
        (scalarTemporary := scalarTemporaryId) boxIds (isScalarTarget .neg)
        (scalarToInt64Target .neg) (.internal rfl (unboxTarget .neg)) (int64ToIntTarget .neg)
        (boxTarget .neg) (bigInt64ToIntTarget .neg) (bigTarget .neg) rfl
        ((IsScalarRuntimeLayer.includes_extend base).lift _)
        (routeRuntime_includes base entry entryHeap) (MpzGhost.withWord_framed entry entryHeap)
        memory reads)
    (fun operation binary _ _ _ _ memory reads => by
      subst binary
      exact intBinary_callReturn (program := testProgram (.binary operation))
        (runtime := routeRuntime base entry entryHeap)
        (scalarUnbox := unboxId) (scalarArgument := scalarArgumentId)
        (scalarTemporary := scalarTemporaryId) operation boxIds (by decide) (by decide)
        (isScalarTarget (.binary operation)) (scalarToInt64Target (.binary operation))
        (.internal rfl (unboxTarget (.binary operation)))
        (int64ToIntTarget (.binary operation)) (boxTarget (.binary operation))
        (bigInt64ToIntTarget (.binary operation)) (bigTarget (.binary operation))
        rfl ((IsScalarRuntimeLayer.includes_extend base).lift _)
        (routeRuntime_includes base entry entryHeap) (MpzGhost.withWord_framed entry entryHeap)
        memory reads)
    (fun _ division => by subst division; cases fast)

/-- **The instance of `IntArithRun.callsRefineAt_prim`.** At `routeRuntime base entry entryHeap`,
for the module without declarations, the typed calls of the modeled externs refine over the
function of every kind `kind` but the divisions (`fast`) under the invariant of the route. -/
theorem route_callsRefineAt (base : Interface) (kind : Kind) (fast : kind.callsScalarToInt = false)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) (testProgram kind)
      (routeRuntime base entry entryHeap) projectionIds []
      (IntArithRun.functions (IntArithRun.intOp kind) (kind.function pointer ids divisionIds bigId))
      CertiLean.Source.Model.prim :=
  IntArithRun.callsRefineAt_prim
    (IntArithRun.retained?_intOp kind (by rcases kind with _ | _ | _ <;> first | rfl | cases fast))
    (route_returnsEval base kind fast entry entryHeap) (by simp)

/-- The source step of `Int.add` on the tagged `1` and `2`: the small result `3`, with the state
kept. -/
theorem smallStep (state : CertiLean.Runtime.State) :
    CertiLean.Source.Model.Prim (contractOp .add).source
      [.tagged (intPayload 1), .tagged (intPayload 2)] state state (.tagged (intPayload 3)) :=
  .intArith (op := .add) (.cons (.inl ⟨by decide, rfl⟩) (.cons (.inl ⟨by decide, rfl⟩) .nil)) rfl
    (Or.inl ⟨by decide, rfl, rfl⟩)

/-- **The instance of `IntArithRun.clightCallRunAt_mpzTied` at a small result.** The step
`smallStep` runs on the function of `Int.add` at the invariant of the route. -/
theorem route_small_runAt (base : Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) (projectionIds : ProjectionHeaderClight.Identifiers)
    (state : CertiLean.Runtime.State) :
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) (testProgram (.binary .add))
      (routeRuntime base entry entryHeap) projectionIds
      (clight1IntBinaryFunction .add pointer ids bigId) (fun _ => True)
      [.tagged (intPayload 1), .tagged (intPayload 2)] state state (.tagged (intPayload 3)) :=
  IntArithRun.clightCallRunAt_mpzTied (IntArithRun.retained?_intOp (.binary .add) rfl)
    (route_returnsEval base (.binary .add) rfl entry entryHeap) (smallStep state) trivial

/-- The source step of `Int.add` on two tagged `2 ^ 31 - 1`: the result `2 ^ 32 - 2` is not
small, and the step allocates its MPZ object. -/
theorem bigStep (state : CertiLean.Runtime.State) :
    CertiLean.Source.Model.Prim (contractOp .add).source
      [.tagged (intPayload (2 ^ 31 - 1)), .tagged (intPayload (2 ^ 31 - 1))] state
      (state.allocate (CertiLean.Source.Model.intObject (2 ^ 32 - 2))).1
      (state.allocate (CertiLean.Source.Model.intObject (2 ^ 32 - 2))).2 :=
  .intArith (op := .add) (.cons (.inl ⟨by decide, rfl⟩) (.cons (.inl ⟨by decide, rfl⟩) .nil)) rfl
    (Or.inr ⟨by decide, rfl, rfl⟩)

/-- **The instance of `IntArithRun.clightCallRunAt_mpzTied` at a result that is not small.** The
step `bigStep` runs on the function of `Int.add` at the invariant of the route. -/
theorem route_big_runAt (base : Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) (projectionIds : ProjectionHeaderClight.Identifiers)
    (state : CertiLean.Runtime.State) :
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) (testProgram (.binary .add))
      (routeRuntime base entry entryHeap) projectionIds
      (clight1IntBinaryFunction .add pointer ids bigId) (fun _ => True)
      [.tagged (intPayload (2 ^ 31 - 1)), .tagged (intPayload (2 ^ 31 - 1))] state
      (state.allocate (CertiLean.Source.Model.intObject (2 ^ 32 - 2))).1
      (state.allocate (CertiLean.Source.Model.intObject (2 ^ 32 - 2))).2 :=
  IntArithRun.clightCallRunAt_mpzTied (IntArithRun.retained?_intOp (.binary .add) rfl)
    (route_returnsEval base (.binary .add) rfl entry entryHeap) (bigStep state) trivial

/-- The source step of `Int.neg` on the tagged `-2 ^ 31`: the result `2 ^ 31` is not small, and
the step allocates its MPZ object. -/
theorem negStep (state : CertiLean.Runtime.State) :
    CertiLean.Source.Model.Prim CertiLean.Source.Model.IntOp.neg.name
      [.tagged (intPayload (-2 ^ 31))] state
      (state.allocate (CertiLean.Source.Model.intObject (2 ^ 31))).1
      (state.allocate (CertiLean.Source.Model.intObject (2 ^ 31))).2 :=
  .intArith (op := .neg) (.cons (.inl ⟨by decide, rfl⟩) .nil) rfl (Or.inr ⟨by decide, rfl, rfl⟩)

/-- **The instance of `IntArithRun.clightCallRunAt_mpzTied` at `Int.neg`.** The step `negStep`
runs on the function of `Int.neg` at the invariant of the route, which calls
`lean_big_int64_to_int` through `lean_int64_to_int`. -/
theorem route_neg_runAt (base : Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) (projectionIds : ProjectionHeaderClight.Identifiers)
    (state : CertiLean.Runtime.State) :
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) (testProgram .neg)
      (routeRuntime base entry entryHeap) projectionIds
      (clight1IntNegFunction pointer ids bigId) (fun _ => True)
      [.tagged (intPayload (-2 ^ 31))] state
      (state.allocate (CertiLean.Source.Model.intObject (2 ^ 31))).1
      (state.allocate (CertiLean.Source.Model.intObject (2 ^ 31))).2 :=
  IntArithRun.clightCallRunAt_mpzTied (IntArithRun.retained?_intOp .neg rfl)
    (route_returnsEval base .neg rfl entry entryHeap) (negStep state) trivial

/-- info: #assert_axioms: checked 31, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms namesNodup functionAbsent isScalarTarget scalarToInt64Target unboxTarget
  int64ToIntTarget boxTarget bigInt64ToIntTarget bigTarget int64ToInt_big_returns
  int64ToInt_big_returns_bound intBinary_small_returns intBinary_overflow_returns
  intAdd_overflow_returns heap_reads intBinary_heap_returns
  intBinary_tagged_returns intBinary_pointer_returns intNeg_small_returns
  intNeg_overflow_returns intNeg_overflow_returns_bound intNeg_heap_returns routeRuntime_includes
  route_returnsEval route_callsRefineAt smallStep route_small_runAt bigStep route_big_runAt
  negStep route_neg_runAt

end CertiLeanTest.Header.IntArithBig
