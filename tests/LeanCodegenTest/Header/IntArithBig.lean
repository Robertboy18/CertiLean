/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.IntArithRun
import LeanCodegenTest.Header.Int64SintSmall
import LeanCodegen.Tactic.Axioms

/-!
# `lean_int_add`, `lean_int_sub` and `lean_int_mul` in checked programs, under the contracts

Scope: `Tactic.Header.IntArithBig` and `Tactic.Header.IntArithRun`.

* `testProgram operation`: a checked program with the adapted external `lean_is_scalar`, the
  Clight1 `lean_scalar_to_int64`, the header's `lean_unbox`, the Clight1 `lean_int64_to_int` and
  `lean_box` of LP64, the externals of the contracts of `lean_big_int64_to_int` and of the slow
  path of `operation` (`lean_int_big_add`, `lean_int_big_sub` or `lean_int_big_mul`), and the
  Clight1 function of `operation`, for each operation of the table.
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

Each result that is not small points to a fresh block (`CallReturnsInt`): the sum of two
`2 ^ 31 - 1` and every result on the block of `-2 ^ 40` are not small.

* `routeRuntime base entry entryHeap`: the runtime of `base` with the adapted `lean_is_scalar` and
  the contracts of `Contract.IntArith.family` at the route ghost `MpzGhost.withWord entry
  entryHeap`, which includes them (`routeRuntime_includes`).
* `route_returnsApply`: the premise `returns` of `IntArithRun.clightCallRunAt` holds there for the
  function of every operation (`intBinary_callReturn`).
* `route_callsRefineAt`: the conclusion of `IntArithRun.callsRefineAt_prim` there, for the module
  without declarations.
* `smallStep` and `route_small_runAt`, `bigStep` and `route_big_runAt`: a source step of `Int.add`
  with a small result (`1 + 2`) and one with a result that is not small
  (`(2 ^ 31 - 1) + (2 ^ 31 - 1)`, one fresh MPZ object), each with its `ClightCallRunAt` at the
  invariant of the route (`IntArithRun.clightCallRunAt_mpzTied`). The three operations never
  return an argument itself, so they have no retained step.
-/

namespace LeanCodegenTest.Header.IntArithBig

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.Tactic.Header
open LeanCodegen.Tactic.Header.IntArithBig
open LeanCodegen.EmitC.IntArithClight (Operation clight1Int64ToIntFunction
  clight1IntBinaryFunction)
open LeanCodegen.Source.Model (IntSmall intPayload)
open LeanCodegenTest.Header.Int64SintSmall (headerIds ids boxIds)

/-- The `lean_object *` of the inline header. -/
abbrev pointer : Clight.CType := InlineHeaderClight.objectPointerType headerIds

/-- The identifier of the slow path of the operation, `31`. -/
abbrev bigId : Clight.Ident := .bit1 (.bit1 (.bit1 (.bit1 .one)))

/-- The internal `lean_unbox` that `lean_scalar_to_int64` calls, `32`. -/
abbrev unboxId : Clight.Ident := .bit0 (.bit0 (.bit0 (.bit0 (.bit0 .one))))

/-- The parameter of `lean_scalar_to_int64`, `33`. -/
abbrev scalarArgumentId : Clight.Ident := .bit1 (.bit0 (.bit0 (.bit0 (.bit0 .one))))

/-- The temporary of `lean_scalar_to_int64`, `34`. -/
abbrev scalarTemporaryId : Clight.Ident := .bit0 (.bit1 (.bit0 (.bit0 (.bit0 .one))))

/-- The identifier of the function of the operation, `35`. -/
abbrev binaryId : Clight.Ident := .bit1 (.bit1 (.bit0 (.bit0 (.bit0 .one))))

/-- The Clight1 `lean_scalar_to_int64` of the test programs. -/
abbrev scalarToInt64Function : Clight.Function :=
  NatCompareClight.clight1ScalarToIntFunction pointer unboxId scalarArgumentId scalarTemporaryId
    ScalarClight.signedLongType

/-- The program input of the adapted `lean_is_scalar`, `lean_scalar_to_int64`, `lean_unbox`,
`lean_int64_to_int`, `lean_box`, the externals of the contracts of `lean_big_int64_to_int` and of
the slow path of `operation`, and the function of `operation`. -/
def testInput (operation : Operation) : Clight.ProgramInput where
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
        (Contract.IntArith.family.entry (.big (contractOp operation))).external [pointer, pointer]
        pointer Clight.defaultCallingConvention)),
      (binaryId, .function (.internal (clight1IntBinaryFunction operation pointer ids bigId)))]
  publicNames := []
  main := binaryId

/-- The checked program of `testInput operation`. -/
def testProgram (operation : Operation) : CheckedProgram where
  input := testInput operation
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- The definition names of `testProgram operation` are distinct. -/
theorem namesNodup (operation : Operation) :
    ((testProgram operation).input.definitions.map Prod.fst).Nodup := by
  cases operation <;> decide

/-- An identifier other than the parameters `a1` and `a2` names no parameter or local variable of
the function of `operation`. -/
theorem binaryAbsent (operation : Operation) {identifier : Clight.Ident}
    (absent : identifier ∉ [ids.first, ids.second]) :
    identifier ∉ ((clight1IntBinaryFunction operation pointer ids bigId).parameters ++
      (clight1IntBinaryFunction operation pointer ids bigId).variables).map Prod.fst :=
  absent

/-- The call target of `lean_is_scalar` in the function of `operation`. -/
theorem isScalarTarget (operation : Operation) :
    ExternalTarget (testProgram operation) (clight1IntBinaryFunction operation pointer ids bigId)
      ids.isScalar AdaptedHeader.isScalar [pointer] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention :=
  ⟨namesNodup operation, .head _, binaryAbsent operation (by decide)⟩

/-- The call target of `lean_scalar_to_int64` in the function of `operation`. -/
theorem scalarToInt64Target (operation : Operation) :
    CallTarget (testProgram operation) (clight1IntBinaryFunction operation pointer ids bigId)
      ids.scalarToInt64 scalarToInt64Function :=
  ⟨namesNodup operation, .tail _ (.head _), binaryAbsent operation (by decide)⟩

/-- The call target of `lean_unbox` in `lean_scalar_to_int64`. -/
theorem unboxTarget (operation : Operation) :
    CallTarget (testProgram operation) scalarToInt64Function unboxId
      (Clight1Header.unboxFunction headerIds) :=
  ⟨namesNodup operation, .tail _ (.tail _ (.head _)), by decide⟩

/-- The call target of `lean_int64_to_int` in the function of `operation`. -/
theorem int64ToIntTarget (operation : Operation) :
    CallTarget (testProgram operation) (clight1IntBinaryFunction operation pointer ids bigId)
      ids.int64ToInt (clight1Int64ToIntFunction pointer ids) :=
  ⟨namesNodup operation, .tail _ (.tail _ (.tail _ (.head _))),
    binaryAbsent operation (by decide)⟩

/-- The call target of `lean_box` in `lean_int64_to_int`. -/
theorem boxTarget (operation : Operation) :
    CallTarget (testProgram operation) (clight1Int64ToIntFunction pointer ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds) :=
  ⟨namesNodup operation, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), by decide⟩

/-- The call target of `lean_big_int64_to_int` in `lean_int64_to_int`: the external of its
contract. -/
theorem bigInt64ToIntTarget (operation : Operation) :
    ExternalTarget (testProgram operation) (clight1Int64ToIntFunction pointer ids)
      ids.bigInt64ToInt (Contract.IntArith.family.entry .int64ToInt).external
      [ScalarClight.signedLongType] pointer Clight.defaultCallingConvention :=
  ⟨namesNodup operation, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), by decide⟩

/-- The call target of the slow path in the function of `operation`: the external of its
contract. -/
theorem bigTarget (operation : Operation) :
    ExternalTarget (testProgram operation) (clight1IntBinaryFunction operation pointer ids bigId)
      bigId (Contract.IntArith.family.entry (.big (contractOp operation))).external
      [pointer, pointer] pointer Clight.defaultCallingConvention :=
  ⟨namesNodup operation, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
    binaryAbsent operation (by decide)⟩

/-- The runtime of `base` with the adapted `lean_is_scalar` and the contracts of
`Contract.IntArith.family` at `MpzGhost.ofExtent`. -/
abbrev testRuntime (base : Interface) : Interface :=
  externalUnion (IsScalarRuntimeLayer.extend base)
    (ContractLayer.Call Contract.IntArith.family.entries MpzGhost.ofExtent
      (IsScalarRuntimeLayer.extend base))

/-- **The satisfiability instance of `int64ToInt_big_callReturn`.** At `testRuntime base`, from
every memory, on the word of every `v` of the `int64_t` range that is not small,
`lean_int64_to_int` of `testProgram operation` runs back to every caller with a result that
`ofExtent` reads in the final memory as `v`. -/
theorem int64ToInt_big_returns (base : Interface) (operation : Operation) (memory : Memory.State)
    {v : Int} (range : -2 ^ 63 ≤ v ∧ v < 2 ^ 63) (large : ¬ IntSmall v) :
    CallReturnsInt (testProgram operation) (testRuntime base) MpzGhost.ofExtent
      (clight1Int64ToIntFunction pointer ids) [.long (Contract.IntArith.int64Word v)] memory v :=
  int64ToInt_big_callReturn (program := testProgram operation) (runtime := testRuntime base)
    (bigInt64ToIntTarget operation)
    (Contract.IntArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed range large memory fun later _ =>
      Contract.IntArith.family.ofExtent_admits later

/-- The instance of `int64ToInt_big_returns` at `v = 2 ^ 31`, which is in the `int64_t` range and
not small. -/
theorem int64ToInt_big_returns_bound (base : Interface) (operation : Operation)
    (memory : Memory.State) :
    CallReturnsInt (testProgram operation) (testRuntime base) MpzGhost.ofExtent
      (clight1Int64ToIntFunction pointer ids) [.long (Contract.IntArith.int64Word (2 ^ 31))]
      memory (2 ^ 31) :=
  int64ToInt_big_returns base operation memory (by decide) (by decide)

/-- **The satisfiability instance of `intBinary_small_callReturn`.** At `testRuntime base`, from
every memory, on the scalar objects of small `a` and `b` whose result is small, the function of
`operation` in `testProgram operation` runs back to every caller with a result that `ofExtent`
reads in the final memory as `operation.apply a b`. -/
theorem intBinary_small_returns (base : Interface) (operation : Operation)
    (memory : Memory.State) {a b : Int} (firstSmall : IntSmall a) (secondSmall : IntSmall b)
    (resultSmall : IntSmall (operation.apply a b)) :
    CallReturnsInt (testProgram operation) (testRuntime base) MpzGhost.ofExtent
      (clight1IntBinaryFunction operation pointer ids bigId)
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))] memory
      (operation.apply a b) :=
  intBinary_small_callReturn (program := testProgram operation) (runtime := testRuntime base)
    (scalarUnbox := unboxId) (scalarArgument := scalarArgumentId)
    (scalarTemporary := scalarTemporaryId) operation boxIds (by decide) (by decide)
    (isScalarTarget operation) (scalarToInt64Target operation)
    (.internal rfl (unboxTarget operation))
    (int64ToIntTarget operation) (boxTarget operation) rfl
    ((IsScalarRuntimeLayer.includes_extend base).lift _) MpzGhost.ofExtent firstSmall
    secondSmall resultSmall memory

/-- **The satisfiability instance of `intBinary_overflow_callReturn`.** At `testRuntime base`,
from every memory, on the scalar objects of small `a` and `b` whose result is not small, the
function of `operation` in `testProgram operation` runs back to every caller with a result that
`ofExtent` reads in the final memory as `operation.apply a b`, on a fresh block. -/
theorem intBinary_overflow_returns (base : Interface) (operation : Operation)
    (memory : Memory.State) {a b : Int} (firstSmall : IntSmall a) (secondSmall : IntSmall b)
    (resultLarge : ¬ IntSmall (operation.apply a b)) :
    CallReturnsInt (testProgram operation) (testRuntime base) MpzGhost.ofExtent
      (clight1IntBinaryFunction operation pointer ids bigId)
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))] memory
      (operation.apply a b) :=
  intBinary_overflow_callReturn (program := testProgram operation) (runtime := testRuntime base)
    (scalarUnbox := unboxId) (scalarArgument := scalarArgumentId)
    (scalarTemporary := scalarTemporaryId) operation (by decide) (by decide)
    (isScalarTarget operation) (scalarToInt64Target operation)
    (.internal rfl (unboxTarget operation))
    (int64ToIntTarget operation) (bigInt64ToIntTarget operation)
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.IntArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed firstSmall secondSmall resultLarge memory fun later _ =>
      Contract.IntArith.family.ofExtent_admits later

/-- The instance of `intBinary_overflow_returns` at `.add` and `a = b = 2 ^ 31 - 1`, which are
small, with the sum `2 ^ 32 - 2`, which is not. -/
theorem intAdd_overflow_returns (base : Interface) (memory : Memory.State) :
    CallReturnsInt (testProgram .add) (testRuntime base) MpzGhost.ofExtent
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

/-- **The satisfiability instance of `intBinary_heap_callReturn`.** At `testRuntime base`, from
the memory after an allocation on `[0, 16 + code (-2 ^ 40))`, on the pointer to that block and the
scalar object of every small `b`, the function of `operation` in `testProgram operation` runs back
to every caller with a result that `ofExtent` reads in the final memory as
`operation.apply (-2 ^ 40) b`. -/
theorem intBinary_heap_returns (base : Interface) (operation : Operation) (start : Memory.State)
    {b : Int} (small : IntSmall b) :
    CallReturnsInt (testProgram operation) (testRuntime base) MpzGhost.ofExtent
      (clight1IntBinaryFunction operation pointer ids bigId)
      [.pointer start.nextBlock Offset.zero, .long (taggedWord (intPayload b))]
      (start.allocate 0 (16 + MpzGhost.code (-2 ^ 40))).1 (operation.apply (-2 ^ 40) b) :=
  intBinary_heap_callReturn (program := testProgram operation) (runtime := testRuntime base)
    operation (by decide) (isScalarTarget operation) (bigTarget operation)
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.IntArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed (Or.inl ⟨_, _, rfl, rfl⟩) _ fun later preservation =>
      ⟨Contract.IntArith.family.ofExtent_admits later, heap_reads start later preservation,
        Contract.IntArith.intOf_tagged _ _ small⟩

/-- **The satisfiability instance of `intBinary_callReturn` on two scalar objects.** At
`testRuntime base`, from every memory, on the scalar objects of every small `a` and `b`, the
function of `operation` in `testProgram operation` runs back to every caller with a result that
`ofExtent` reads in the final memory as `operation.apply a b`. -/
theorem intBinary_tagged_returns (base : Interface) (operation : Operation)
    (memory : Memory.State) {a b : Int} (firstSmall : IntSmall a) (secondSmall : IntSmall b) :
    CallReturnsInt (testProgram operation) (testRuntime base) MpzGhost.ofExtent
      (clight1IntBinaryFunction operation pointer ids bigId)
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))] memory
      (operation.apply a b) :=
  intBinary_callReturn (program := testProgram operation) (runtime := testRuntime base)
    (scalarUnbox := unboxId) (scalarArgument := scalarArgumentId)
    (scalarTemporary := scalarTemporaryId) operation boxIds (by decide) (by decide)
    (isScalarTarget operation) (scalarToInt64Target operation)
    (.internal rfl (unboxTarget operation))
    (int64ToIntTarget operation) (boxTarget operation) (bigInt64ToIntTarget operation)
    (bigTarget operation)
    rfl ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.IntArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed memory fun later _ =>
      ⟨Contract.IntArith.family.ofExtent_admits later,
        Contract.IntArith.intOf_tagged _ _ firstSmall,
        Contract.IntArith.intOf_tagged _ _ secondSmall⟩

/-- **The satisfiability instance of `intBinary_callReturn` on a heap argument.** At
`testRuntime base`, from the memory after an allocation on `[0, 16 + code (-2 ^ 40))`, on the
pointer to that block and the scalar object of every small `b`, the function of `operation` in
`testProgram operation` runs back to every caller with a result that `ofExtent` reads in the final
memory as `operation.apply (-2 ^ 40) b`. -/
theorem intBinary_pointer_returns (base : Interface) (operation : Operation)
    (start : Memory.State) {b : Int} (small : IntSmall b) :
    CallReturnsInt (testProgram operation) (testRuntime base) MpzGhost.ofExtent
      (clight1IntBinaryFunction operation pointer ids bigId)
      [.pointer start.nextBlock Offset.zero, .long (taggedWord (intPayload b))]
      (start.allocate 0 (16 + MpzGhost.code (-2 ^ 40))).1 (operation.apply (-2 ^ 40) b) :=
  intBinary_callReturn (program := testProgram operation) (runtime := testRuntime base)
    (scalarUnbox := unboxId) (scalarArgument := scalarArgumentId)
    (scalarTemporary := scalarTemporaryId) operation boxIds (by decide) (by decide)
    (isScalarTarget operation) (scalarToInt64Target operation)
    (.internal rfl (unboxTarget operation))
    (int64ToIntTarget operation) (boxTarget operation) (bigInt64ToIntTarget operation)
    (bigTarget operation)
    rfl ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.IntArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed _ fun later preservation =>
      ⟨Contract.IntArith.family.ofExtent_admits later, heap_reads start later preservation,
        Contract.IntArith.intOf_tagged _ _ small⟩

/-- The runtime of `base` with the adapted `lean_is_scalar` and the contracts of
`Contract.IntArith.family` at the route ghost `MpzGhost.withWord entry entryHeap`. -/
abbrev routeRuntime (base : Interface) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) : Interface :=
  externalUnion (IsScalarRuntimeLayer.extend base)
    (ContractLayer.Call Contract.IntArith.family.entries (MpzGhost.withWord entry entryHeap)
      (IsScalarRuntimeLayer.extend base))

/-- `routeRuntime base entry entryHeap` includes the contracts of `Contract.IntArith.family` at
the route ghost. -/
theorem routeRuntime_includes (base : Interface) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) :
    ContractLayer.IncludesOf Contract.IntArith.family.entries (routeRuntime base entry entryHeap)
      (MpzGhost.withWord entry entryHeap) :=
  ⟨fun call => by
    cases call with
    | entry member external_eq trace_eq rule =>
        exact Or.inr (.entry member external_eq trace_eq rule)⟩

/-- **The instance of the premise `returns` of `IntArithRun.clightCallRunAt`.** At
`routeRuntime base entry entryHeap`, the function of `operation` in `testProgram operation`
returns `operation.apply a b` on every pair of values that the route ghost reads as `a` and `b`
(`intBinary_callReturn`). -/
theorem route_returnsApply (base : Interface) (operation : Operation) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) :
    IntArithRun.ReturnsApply (testProgram operation) (routeRuntime base entry entryHeap)
      (MpzGhost.withWord entry entryHeap) operation
      (clight1IntBinaryFunction operation pointer ids bigId) :=
  fun _ _ _ _ memory reads =>
    intBinary_callReturn (program := testProgram operation)
      (runtime := routeRuntime base entry entryHeap)
      (scalarUnbox := unboxId) (scalarArgument := scalarArgumentId)
      (scalarTemporary := scalarTemporaryId) operation boxIds (by decide) (by decide)
      (isScalarTarget operation) (scalarToInt64Target operation)
      (.internal rfl (unboxTarget operation))
      (int64ToIntTarget operation) (boxTarget operation) (bigInt64ToIntTarget operation)
      (bigTarget operation)
      rfl ((IsScalarRuntimeLayer.includes_extend base).lift _)
      (routeRuntime_includes base entry entryHeap) (MpzGhost.withWord_framed entry entryHeap)
      memory reads

/-- **The instance of `IntArithRun.callsRefineAt_prim`.** At `routeRuntime base entry entryHeap`,
for the module without declarations, the typed calls of the modeled externs refine over the
function of `operation` under the invariant of the route. -/
theorem route_callsRefineAt (base : Interface) (operation : Operation) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) (projectionIds : ProjectionHeaderClight.Identifiers) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) (testProgram operation)
      (routeRuntime base entry entryHeap) projectionIds []
      (IntArithRun.functions operation (clight1IntBinaryFunction operation pointer ids bigId))
      LeanCodegen.Source.Model.prim :=
  IntArithRun.callsRefineAt_prim (route_returnsApply base operation entry entryHeap) (by simp)

/-- The source step of `Int.add` on the tagged `1` and `2`: the small result `3`, with the state
kept. -/
theorem smallStep (state : LeanCodegen.Runtime.State) :
    LeanCodegen.Source.Model.Prim (contractOp .add).source
      [.tagged (intPayload 1), .tagged (intPayload 2)] state state (.tagged (intPayload 3)) :=
  .intArith (op := .add) (.cons (.inl ⟨by decide, rfl⟩) (.cons (.inl ⟨by decide, rfl⟩) .nil)) rfl
    (Or.inl ⟨by decide, rfl, rfl⟩)

/-- **The instance of `IntArithRun.clightCallRunAt_mpzTied` at a small result.** The step
`smallStep` runs on the function of `Int.add` at the invariant of the route. -/
theorem route_small_runAt (base : Interface) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) (projectionIds : ProjectionHeaderClight.Identifiers)
    (state : LeanCodegen.Runtime.State) :
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) (testProgram .add)
      (routeRuntime base entry entryHeap) projectionIds
      (clight1IntBinaryFunction .add pointer ids bigId) (fun _ => True)
      [.tagged (intPayload 1), .tagged (intPayload 2)] state state (.tagged (intPayload 3)) :=
  IntArithRun.clightCallRunAt_mpzTied (route_returnsApply base .add entry entryHeap)
    (smallStep state) trivial

/-- The source step of `Int.add` on two tagged `2 ^ 31 - 1`: the result `2 ^ 32 - 2` is not
small, and the step allocates its MPZ object. -/
theorem bigStep (state : LeanCodegen.Runtime.State) :
    LeanCodegen.Source.Model.Prim (contractOp .add).source
      [.tagged (intPayload (2 ^ 31 - 1)), .tagged (intPayload (2 ^ 31 - 1))] state
      (state.allocate (LeanCodegen.Source.Model.intObject (2 ^ 32 - 2))).1
      (state.allocate (LeanCodegen.Source.Model.intObject (2 ^ 32 - 2))).2 :=
  .intArith (op := .add) (.cons (.inl ⟨by decide, rfl⟩) (.cons (.inl ⟨by decide, rfl⟩) .nil)) rfl
    (Or.inr ⟨by decide, rfl, rfl⟩)

/-- **The instance of `IntArithRun.clightCallRunAt_mpzTied` at a result that is not small.** The
step `bigStep` runs on the function of `Int.add` at the invariant of the route. -/
theorem route_big_runAt (base : Interface) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) (projectionIds : ProjectionHeaderClight.Identifiers)
    (state : LeanCodegen.Runtime.State) :
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) (testProgram .add)
      (routeRuntime base entry entryHeap) projectionIds
      (clight1IntBinaryFunction .add pointer ids bigId) (fun _ => True)
      [.tagged (intPayload (2 ^ 31 - 1)), .tagged (intPayload (2 ^ 31 - 1))] state
      (state.allocate (LeanCodegen.Source.Model.intObject (2 ^ 32 - 2))).1
      (state.allocate (LeanCodegen.Source.Model.intObject (2 ^ 32 - 2))).2 :=
  IntArithRun.clightCallRunAt_mpzTied (route_returnsApply base .add entry entryHeap)
    (bigStep state) trivial

/-- info: #assert_axioms: checked 25, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms namesNodup binaryAbsent isScalarTarget scalarToInt64Target unboxTarget
  int64ToIntTarget boxTarget bigInt64ToIntTarget bigTarget int64ToInt_big_returns
  int64ToInt_big_returns_bound intBinary_small_returns intBinary_overflow_returns
  intAdd_overflow_returns heap_reads intBinary_heap_returns
  intBinary_tagged_returns intBinary_pointer_returns routeRuntime_includes route_returnsApply
  route_callsRefineAt smallStep route_small_runAt bigStep route_big_runAt

end LeanCodegenTest.Header.IntArithBig
