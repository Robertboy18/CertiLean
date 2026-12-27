/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Header.Inline.CallSiteOwned

/-!
# The emitted partial application at a call site, for every arity and every fixed argument

A partial application `let x := pap f a₀ … aₖ₋₁` is emitted as `x = lean_alloc_closure(f, n, k)`
followed by `lean_closure_set(x, i, aᵢ)` for `i = 0, 1, …, k - 1` (`emitPartialApplication`
in `EmitC/Direct/Body.lean`). Between these statements the fresh block is a closure under
construction; this module states it once, for every arity `n`, every fixed count `k` and every
list of stored values, and gives the steps of `CallsReturnOwned` for both statements over it:

* `closureSetMemory_append_singleton`: a run of `lean_closure_set` stores followed by one more;
* `ClosureInitialization start code arity numFixed values memory`: `memory` is the memory after
  `lean_alloc_closure(code, arity, numFixed)` from `start` and the stores of `values` into the
  slots `0, 1, …` of the fresh block `start.nextBlock`;
* `ClosureInitialization.allocation`, `ClosureInitialization.store`: the allocation starts it
  with no value, a store into the next slot appends one;
  `ClosureInitialization.exists_of_length_le`: it exists from every memory for every list of at
  most `numFixed` values;
* `validBlock` and the reads of the block (`referenceCountRead`, `headerRead`, `functionRead`,
  `arityRead`, `fixedCountRead`, `sizeWordRead`, `freeable`, `argumentWritable`,
  `argumentLoads`, `countWritable`) at every stage;
* `ClosureObject memory block count code arity values`: a closure object with all its fixed
  arguments stored, at any count (its field `countRead` is, by unfolding, the count read
  `DecRef.CountAt memory block Offset.zero count.toInt32` of the reference-count rules);
  `storeCount` (the stores of `lean_inc`/`lean_dec_ref`), `preserved` (every memory that
  preserves the existing blocks), `applyOneExclusiveCall` (count 1, arity `k + 1`: the
  exclusive saturating case of `lean_apply_1` on every argument, `ApplyExclusiveCall`);
* `ClosureInitialization.closureObject`: once all `k` values are stored, the closure under
  construction is a closure object of count 1;
* `CallsReturnOwned.allocation`: the call of `lean_alloc_closure` as a step of
  `CallsReturnOwned` into a closure under construction with no value;
* `CallsReturnOwned.closureSet`: the call of `lean_closure_set(x, i, a)` on a closure under
  construction with `i` values as a step of `CallsReturnOwned` into the one with `i + 1` values.

Scope: every code pointer, arity `0 < n < 2 ^ 32`, fixed count `k < n` (`k < 2 ^ 16` for the
store) and every stored value; the closure object needs values that read back as themselves
after a 64-bit store (`decoded`, every `.long`), the exclusive `lean_apply_1` case needs count 1
and `n = k + 1` within `closureMaxArgs`. These are the per-statement steps of a pap inside a
`CallsReturnOwned` route; the route builder that chains them for a generated function is not
here.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- A `closureSetMemory` run of `values ++ [value]` from slot `index` is the run of `values`
followed by the store of `value` into the slot `index + values.length`. -/
theorem closureSetMemory_append_singleton {block : Block} {index : Nat} {values : List Value}
    {value : Value} {memory : Memory.State} :
    closureSetMemory block index (values ++ [value]) memory =
      (closureSetMemory block index values memory).bind fun set =>
        set.store .int64 block (closureArgumentOffset (index + values.length)) value := by
  induction values generalizing index memory with
  | nil =>
      simp only [List.nil_append, closureSetMemory, List.length_nil, Nat.add_zero,
        Option.bind_some]
      cases memory.store .int64 block (closureArgumentOffset index) value <;> rfl
  | cons head values ih =>
      simp only [List.cons_append, closureSetMemory, List.length_cons, Option.bind_assoc]
      congr 1
      funext stored
      rw [ih, show index + 1 + values.length = index + (values.length + 1) by omega]

/-- **A closure under construction.** `ClosureInitialization start code arity numFixed values
memory`: `memory` is the memory after `lean_alloc_closure(code, arity, numFixed)` from `start`
(`closureAllocationMemory`) and the `lean_closure_set` stores of `values` into the slots
`0, 1, …` of the fresh block `start.nextBlock` (`closureSetMemory`). -/
def ClosureInitialization (start : Memory.State) (code : Value) (arity numFixed : Nat)
    (values : List Value) (memory : Memory.State) : Prop :=
  ∃ allocated, closureAllocationMemory start code arity numFixed = some allocated ∧
    closureSetMemory start.nextBlock 0 values allocated = some memory

namespace ClosureInitialization

variable {start memory : Memory.State} {code : Value} {arity numFixed : Nat}
  {values : List Value}

/-- The memory of the allocation is a closure under construction with no value. -/
theorem allocation {allocated : Memory.State}
    (allocation : closureAllocationMemory start code arity numFixed = some allocated) :
    ClosureInitialization start code arity numFixed [] allocated :=
  ⟨allocated, allocation, rfl⟩

/-- **Every closure under construction exists.** From every memory, for every code value, arity
and fixed count, the allocation and the stores of every list of at most `numFixed` values succeed
(`exists_closureAllocationMemory`, `exists_closureSetMemory`): the satisfiability instance of the
premise of `CallsReturnOwned.closureSet`. -/
theorem exists_of_length_le (start : Memory.State) (code : Value) (arity numFixed : Nat)
    (values : List Value) (fits : values.length ≤ numFixed) :
    ∃ memory, ClosureInitialization start code arity numFixed values memory := by
  obtain ⟨allocated, allocation⟩ := exists_closureAllocationMemory start code arity numFixed
  obtain ⟨memory, set⟩ := exists_closureSetMemory start.nextBlock 0 values allocated
    fun position below => by
      rw [Nat.zero_add]
      exact closureAllocationMemory_argumentWritable allocation (by omega)
  exact ⟨memory, allocated, allocation, set⟩

/-- The store of `value` into the next slot `values.length` appends `value`. -/
theorem store {value : Value} {stored : Memory.State}
    (initialization : ClosureInitialization start code arity numFixed values memory)
    (storeEquation : memory.store .int64 start.nextBlock (closureArgumentOffset values.length)
      value = some stored) :
    ClosureInitialization start code arity numFixed (values ++ [value]) stored := by
  obtain ⟨allocated, allocation, set⟩ := initialization
  refine ⟨allocated, allocation, ?_⟩
  rw [closureSetMemory_append_singleton, set, Option.bind_some, Nat.zero_add]
  exact storeEquation

/-- The closure block is valid. -/
theorem validBlock
    (initialization : ClosureInitialization start code arity numFixed values memory) :
    memory.validBlock start.nextBlock := by
  obtain ⟨allocated, allocation, set⟩ := initialization
  have valid := closureAllocationMemory_validBlock allocation
  unfold Memory.State.validBlock at valid ⊢
  rw [closureSetMemory_nextBlock set]
  exact valid

/-- The reference count of the closure is 1. -/
theorem referenceCountRead
    (initialization : ClosureInitialization start code arity numFixed values memory) :
    memory.load .int32 start.nextBlock 0 = some (.int Word32.one) := by
  obtain ⟨allocated, allocation, set⟩ := initialization
  rw [closureSetMemory_load_below set .int32 0
      (by simp [closureArgumentOffset, Memory.chunkSize])]
  exact closureAllocationMemory_referenceCountRead allocation

/-- The header word of the closure is `closureHeaderWord`. -/
theorem headerRead
    (initialization : ClosureInitialization start code arity numFixed values memory) :
    memory.load .int32 start.nextBlock 4 = some (.int closureHeaderWord) := by
  obtain ⟨allocated, allocation, set⟩ := initialization
  rw [closureSetMemory_load_below set .int32 4
      (by simp [closureArgumentOffset, Memory.chunkSize])]
  exact closureAllocationMemory_headerRead allocation

/-- `m_fun` of the closure is the code pointer passed to `lean_alloc_closure`. -/
theorem functionRead {functionBlock : Block} {functionOffset : Offset}
    (initialization : ClosureInitialization start (.pointer functionBlock functionOffset) arity
      numFixed values memory) :
    memory.load .int64 start.nextBlock 8 = some (.pointer functionBlock functionOffset) := by
  obtain ⟨allocated, allocation, set⟩ := initialization
  rw [closureSetMemory_load_below set .int64 8
      (by simp [closureArgumentOffset, Memory.chunkSize])]
  exact closureAllocationMemory_functionRead allocation

/-- `m_arity` of the closure holds the low 16 bits of `arity`. -/
theorem arityRead
    (initialization : ClosureInitialization start code arity numFixed values memory) :
    memory.load .int16Unsigned start.nextBlock 16 = some (halfwordValue arity) := by
  obtain ⟨allocated, allocation, set⟩ := initialization
  rw [closureSetMemory_load_below set .int16Unsigned 16
      (by simp [closureArgumentOffset, Memory.chunkSize])]
  exact closureAllocationMemory_arityRead allocation

/-- `m_num_fixed` of the closure holds the low 16 bits of `numFixed`. -/
theorem fixedCountRead
    (initialization : ClosureInitialization start code arity numFixed values memory) :
    memory.load .int16Unsigned start.nextBlock 18 = some (halfwordValue numFixed) := by
  obtain ⟨allocated, allocation, set⟩ := initialization
  rw [closureSetMemory_load_below set .int16Unsigned 18
      (by simp [closureArgumentOffset, Memory.chunkSize])]
  exact closureAllocationMemory_fixedCountRead allocation

/-- The word at byte `-8` of the closure block is the size word that `malloc` stored. -/
theorem sizeWordRead
    (initialization : ClosureInitialization start code arity numFixed values memory) :
    memory.load .int64 start.nextBlock (-8) =
      some (.long (Offset.ofInt (closureAllocationBytes numFixed))) := by
  obtain ⟨allocated, allocation, set⟩ := initialization
  rw [closureSetMemory_load_below set .int64 (-8)
      (by simp [closureArgumentOffset, Memory.chunkSize])]
  exact closureAllocationMemory_sizeWordRead allocation

/-- The closure block is freeable on the bytes `[-8, closureAllocationBytes numFixed)`. -/
theorem freeable
    (initialization : ClosureInitialization start code arity numFixed values memory) :
    memory.rangePermission .current start.nextBlock (-8) (closureAllocationBytes numFixed)
      .freeable = true := by
  obtain ⟨allocated, allocation, set⟩ := initialization
  rw [closureSetMemory_rangePermission set]
  exact closureAllocationMemory_freeable allocation

/-- Every slot `index < numFixed` of the closure is writable. -/
theorem argumentWritable {index : Nat} (indexFits : index < numFixed)
    (initialization : ClosureInitialization start code arity numFixed values memory) :
    memory.validAccess .int64 start.nextBlock (closureArgumentOffset index) .writable = true := by
  obtain ⟨allocated, allocation, set⟩ := initialization
  rw [closureSetMemory_validAccess set]
  exact closureAllocationMemory_argumentWritable allocation indexFits

/-- The loads of `m_objs[0..values.length)` give `values`, when each value reads back as itself
after its 64-bit store (`decoded`). -/
theorem argumentLoads
    (decoded : ∀ value ∈ values, Memory.decode .int64 (Memory.encode .int64 value) = value)
    (initialization : ClosureInitialization start code arity numFixed values memory) :
    closureArgumentLoads memory start.nextBlock 0 values.length = some values := by
  obtain ⟨allocated, allocation, set⟩ := initialization
  have loads : ∀ (list : List Value) (index : Nat),
      (∀ position (fits : position < list.length),
        memory.load .int64 start.nextBlock (closureArgumentOffset (index + position)) =
          some list[position]) →
      closureArgumentLoads memory start.nextBlock index list.length = some list := by
    intro list
    induction list with
    | nil => intro _ _; rfl
    | cons head list ih =>
        intro index reads
        have first := reads 0 (by simp)
        have rest := ih (index + 1) fun position fits => by
          rw [show index + 1 + position = index + (position + 1) by omega]
          exact reads (position + 1) (by simp; omega)
        simp only [Nat.add_zero, List.getElem_cons_zero] at first
        simp only [List.length_cons, closureArgumentLoads, first, rest, Option.bind_some,
          Option.map_some]
  exact loads values 0 fun position fits => by
    rw [closureSetMemory_load_argument set (List.getElem?_eq_getElem fits),
      decoded _ (List.getElem_mem fits)]

/-- The count word of the closure is writable. -/
theorem countWritable
    (initialization : ClosureInitialization start code arity numFixed values memory) :
    memory.validAccess .int32 start.nextBlock 0 .writable = true := by
  obtain ⟨allocated, allocation, set⟩ := initialization
  rw [closureSetMemory_validAccess set, closureAllocationMemory_validAccess allocation]
  exact start.allocate_validAccess (-8) (closureAllocationBytes numFixed) .int32 0 .writable
    (by decide) (by simp [closureAllocationBytes, Memory.chunkSize, closureArgumentOffset]; omega)
    (by simp [Memory.aligned, Memory.chunkAlignment])

end ClosureInitialization

/-- The loads of `m_objs[index]`, …, `m_objs[index + count - 1]` are the same in two memories
whose loads of each of these slots are the same (`closureArgumentLoads_congr` is the case of two
memories that agree on the whole block). -/
theorem closureArgumentLoads_eq_of_slots {memory later : Memory.State} {block : Block}
    (count : Nat) :
    ∀ index : Nat,
      (∀ position, position < count →
        later.load .int64 block (closureArgumentOffset (index + position)) =
          memory.load .int64 block (closureArgumentOffset (index + position))) →
      closureArgumentLoads later block index count =
        closureArgumentLoads memory block index count := by
  induction count with
  | zero => intro _ _; rfl
  | succ count ih =>
      intro index same
      have first := same 0 (Nat.succ_pos _)
      have rest := ih (index + 1) fun position fits => by
        rw [show index + 1 + position = index + (position + 1) by omega]
        exact same (position + 1) (by omega)
      simp only [Nat.add_zero] at first
      simp only [closureArgumentLoads, first, rest]

/-- `ClosureObject memory block count code arity values`: `block` holds a closure object of
`lean_alloc_closure` with all its fixed arguments stored: the count word `count`, the low 16 bits
of `arity` in `m_arity` and of `values.length` in `m_num_fixed` (`halfwordValue`, the `uint16_t`
fields of `lean.h`; no bound on either number here), `m_fun = code`, the fixed arguments `values` in
`m_objs[0..values.length)`, the size word and the freeable range of the allocation, a writable
count word and a valid block. The count changes by the stores of `lean_inc`/`lean_dec_ref`
(`storeCount`) and the object stays in every memory that preserves the existing blocks
(`preserved`); at count 1 it is the exclusive case of `lean_apply_1`
(`applyOneExclusiveCall`), at every other count its fields are the reads of the shared case. -/
structure ClosureObject (memory : Memory.State) (block : Block) (count : UInt32) (code : Value)
    (arity : Nat) (values : List Value) : Prop where
  countRead : memory.load .int32 block 0 = some (.int count)
  tagRead : ClosureTagRead memory block
  arityRead : memory.load .int16Unsigned block 16 = some (halfwordValue arity)
  fixedCountRead : memory.load .int16Unsigned block 18 = some (halfwordValue values.length)
  functionRead : memory.load .int64 block 8 = some code
  argumentLoads : closureArgumentLoads memory block 0 values.length = some values
  sizeWordRead :
    memory.load .int64 block (-8) =
      some (.long (Offset.ofInt (closureAllocationBytes values.length)))
  freeable :
    memory.rangePermission .current block (-8) (closureAllocationBytes values.length)
      .freeable = true
  countWritable : memory.validAccess .int32 block 0 .writable = true
  valid : memory.validBlock block

namespace ClosureObject

variable {memory : Memory.State} {block : Block} {count : UInt32} {code : Value} {arity : Nat}
  {values : List Value}

/-- A store of a count word keeps the closure object, with the new count. -/
theorem storeCount (object : ClosureObject memory block count code arity values)
    {stored : Memory.State} {count' : UInt32}
    (store : memory.store .int32 block 0 (.int count') = some stored) :
    ClosureObject stored block count' code arity values where
  countRead := by
    rw [Memory.State.load_store_same store,
      Memory.decode_encode_of_canonical (type := .int .i32 .signed Clight.noAttr)
        (chunk := .int32) (value := .int count') rfl rfl]
  tagRead := object.tagRead.of_load_eq
    (Memory.State.load_store_other_same_block store (by simp [Memory.chunkSize]))
  arityRead := by
    rw [Memory.State.load_store_other_same_block store (by simp [Memory.chunkSize])]
    exact object.arityRead
  fixedCountRead := by
    rw [Memory.State.load_store_other_same_block store (by simp [Memory.chunkSize])]
    exact object.fixedCountRead
  functionRead := by
    rw [Memory.State.load_store_other_same_block store (by simp [Memory.chunkSize])]
    exact object.functionRead
  argumentLoads := by
    rw [closureArgumentLoads_eq_of_slots values.length 0 fun position _ =>
      Memory.State.load_store_other_same_block store
        (by simp [Memory.chunkSize, closureArgumentOffset]; omega)]
    exact object.argumentLoads
  sizeWordRead := by
    rw [Memory.State.load_store_other_same_block store (by simp [Memory.chunkSize])]
    exact object.sizeWordRead
  freeable := by
    rw [Memory.State.rangePermission_store store]
    exact object.freeable
  countWritable := by
    rw [Memory.State.validAccess_store store]
    exact object.countWritable
  valid := by
    unfold Memory.State.validBlock
    rw [Memory.State.nextBlock_store store]
    exact object.valid

/-- A later memory that agrees with `memory` at the closure block (`Memory.State.AgreesAt`) and in
which the block is valid keeps the closure object. -/
theorem ofAgreesAt (object : ClosureObject memory block count code arity values)
    {later : Memory.State} (agrees : memory.AgreesAt later block)
    (valid : later.validBlock block) : ClosureObject later block count code arity values where
  countRead := by rw [← agrees.load]; exact object.countRead
  tagRead := object.tagRead.of_load_eq (agrees.load _ _).symm
  arityRead := by rw [← agrees.load]; exact object.arityRead
  fixedCountRead := by rw [← agrees.load]; exact object.fixedCountRead
  functionRead := by rw [← agrees.load]; exact object.functionRead
  argumentLoads := by
    rw [closureArgumentLoads_eq_of_slots values.length 0 fun _ _ => (agrees.load _ _).symm]
    exact object.argumentLoads
  sizeWordRead := by rw [← agrees.load]; exact object.sizeWordRead
  freeable := by rw [← agrees.rangePermission]; exact object.freeable
  countWritable := by rw [← agrees.validAccess]; exact object.countWritable
  valid := valid

/-- A later memory that preserves the existing blocks keeps the closure object
(`ofAgreesAt`). -/
theorem preserved (object : ClosureObject memory block count code arity values)
    {later : Memory.State} (preservation : memory.PreservesExistingBlocks later) :
    ClosureObject later block count code arity values :=
  object.ofAgreesAt (preservation.agrees block object.valid) (preservation.validBlock object.valid)

/-- **The closure object at count 1 and arity `values.length + 1` within `closureMaxArgs` is the
exclusive saturating case of `lean_apply_1`** on every argument: the callee is `m_fun` and its
arguments are `values ++ [argument]`. -/
theorem applyOneExclusiveCall {argument : Value}
    (object : ClosureObject memory block 1 code (values.length + 1) values)
    (withinMax : values.length + 1 ≤ CertiLean.EmitC.RuntimeHeaderClight.closureMaxArgs) :
    ApplyExclusiveCall memory (.pointer block Offset.zero) [argument] code
      (values ++ [argument]) values.length :=
  ⟨⟨Nat.one_pos, withinMax⟩, block, values, rfl, object.countRead, object.tagRead,
    object.arityRead, object.fixedCountRead, object.functionRead, object.argumentLoads, rfl⟩

end ClosureObject

/-- **The closure under construction with all its fixed arguments stored is a closure object
of count 1**, when each value reads back as itself after its 64-bit store (`decoded`). -/
theorem ClosureInitialization.closureObject {start memory : Memory.State} {functionBlock : Block}
    {functionOffset : Offset} {arity : Nat} {values : List Value}
    (decoded : ∀ value ∈ values, Memory.decode .int64 (Memory.encode .int64 value) = value)
    (initialization : ClosureInitialization start (.pointer functionBlock functionOffset) arity
      values.length values memory) :
    ClosureObject memory start.nextBlock 1 (.pointer functionBlock functionOffset) arity values
    where
  countRead := initialization.referenceCountRead
  tagRead := ⟨_, initialization.headerRead, extractBitfield_closureHeaderWord⟩
  arityRead := initialization.arityRead
  fixedCountRead := initialization.fixedCountRead
  functionRead := initialization.functionRead
  argumentLoads := initialization.argumentLoads decoded
  sizeWordRead := initialization.sizeWordRead
  freeable := initialization.freeable
  countWritable := initialization.countWritable
  valid := initialization.validBlock

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- **The call of `lean_alloc_closure` into a closure under construction.** Let `runtime`
include the closure layer and `identifier` name the external definition of `lean_alloc_closure`,
with `0 < arity`, `numFixed < arity` and `arity < UInt32.size`. When from every state of `S` the
arguments `args` evaluate to `[code, arity, numFixed]` for some `code`, and every memory
`callMemory` that is a closure under construction from the calling memory with no value
(`ClosureInitialization memory code arity numFixed []`) gives, with the fresh pointer
`.pointer memory.nextBlock 0` in `result`, a state of `S'`, from which the pending statements
return `w`, then the call followed by `pending` returns `w` from every state of `S`, at every
owned set (`allocation_externalCall`, `CallsReturnOwned.externalPreserving`). -/
theorem CallsReturnOwned.allocation {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)} {owned : Concrete.Block → Prop}
    {result : Option Clight.Ident}
    {identifier : Clight.Ident} {argumentTypes : List Clight.CType} {resultType : Clight.CType}
    {convention : Clight.CallingConvention} {args : List Clight.Expr}
    {pending : List Clight.Statement}
    {S S' : Memory.State →
      (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
        TempEnvironment (clightModel program runtime) → Prop}
    {w : (clightModel program runtime).Value} {arity numFixed : Nat}
    (includes : ClosureRuntimeLayer.Includes runtime)
    (target : ExternalTarget program function identifier
      (ClosureRuntimeLayer.allocationExternal LP64ClightContext.context)
      argumentTypes resultType convention)
    (arityPositive : 0 < arity) (numFixedFit : numFixed < arity)
    (arityFit : arity < UInt32.size)
    (hargs : ∀ memory var temps, S memory var temps → ∃ code : Concrete.Value,
      evalArgs? (clightModel program runtime) var temps memory args argumentTypes =
          some [code, constructorNaturalValue arity, constructorNaturalValue numFixed] ∧
        ∀ callMemory, ClosureInitialization memory code arity numFixed [] callMemory →
          S' callMemory var
            (setOptionalTemp result (.pointer memory.nextBlock Concrete.Offset.zero) temps))
    (hrest : CallsReturnOwned program runtime function locals owned .skip pending S' w) :
    CallsReturnOwned program runtime function locals owned
      (.call result (.variable identifier (.function argumentTypes resultType convention)) args)
      pending S w :=
  .externalPreserving target
    (allocation_externalCall includes arityPositive numFixedFit arityFit
      fun memory var temps hS => by
        obtain ⟨code, evaluated, next⟩ := hargs memory var temps hS
        exact ⟨code, evaluated, fun callMemory allocated =>
          next callMemory (.allocation allocated)⟩)
    hrest

/-- **The call of `lean_closure_set` on a closure under construction.** Let `runtime` include the
closure layer and `identifier` name the external definition of `lean_closure_set`, with
`index < numFixed < 2 ^ 16`. When from every state of `S` the arguments `args` evaluate to the
pointer to the block of a closure under construction from some `start` with `index` values
(`ClosureInitialization start code arity numFixed values`, `values.length = index`), the index
and some `argument`, the block is owned, and every memory that is that closure under construction
with `values ++ [argument]` gives, with `result` set to `.undefined`, a state of `S'`, from which
the pending statements return `w`, then the call followed by `pending` returns `w` from every
state of `S` (`CallsReturnOwned.setter`, with the reads of `ClosureInitialization`). -/
theorem CallsReturnOwned.closureSet {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)} {owned : Concrete.Block → Prop}
    {result : Option Clight.Ident}
    {identifier : Clight.Ident} {argumentTypes : List Clight.CType} {resultType : Clight.CType}
    {convention : Clight.CallingConvention} {args : List Clight.Expr}
    {pending : List Clight.Statement}
    {S S' : Memory.State →
      (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
        TempEnvironment (clightModel program runtime) → Prop}
    {w : (clightModel program runtime).Value} {arity index numFixed : Nat}
    (includes : ClosureRuntimeLayer.Includes runtime)
    (target : ExternalTarget program function identifier
      (ClosureRuntimeLayer.setterExternal LP64ClightContext.context)
      argumentTypes resultType convention)
    (indexFit : index < numFixed) (numFixedFit : numFixed < 2 ^ 16)
    (hargs : ∀ memory var temps, S memory var temps →
      ∃ (start : Memory.State) (code : Concrete.Value) (values : List Concrete.Value)
        (argument : Concrete.Value),
        evalArgs? (clightModel program runtime) var temps memory args argumentTypes =
            some [.pointer start.nextBlock Concrete.Offset.zero,
              constructorNaturalValue index, argument] ∧
          values.length = index ∧
          ClosureInitialization start code arity numFixed values memory ∧
          owned start.nextBlock ∧
          ∀ stored, ClosureInitialization start code arity numFixed (values ++ [argument]) stored →
            S' stored var (setOptionalTemp result .undefined temps))
    (hrest : CallsReturnOwned program runtime function locals owned .skip pending S' w) :
    CallsReturnOwned program runtime function locals owned
      (.call result (.variable identifier (.function argumentTypes resultType convention)) args)
      pending S w :=
  CallsReturnOwned.setter includes target indexFit numFixedFit
    (fun memory var temps hS => by
      obtain ⟨start, code, values, argument, evaluated, length, initialization, inside, next⟩ :=
        hargs memory var temps hS
      subst length
      exact ⟨start.nextBlock, closureHeaderWord, argument, evaluated, inside,
        initialization.headerRead, extractBitfield_closureHeaderWord,
        initialization.fixedCountRead, initialization.argumentWritable indexFit,
        fun stored storeEquation => next stored (initialization.store storeEquation)⟩)
    hrest

end CertiLean.Runtime.Header.Inline
