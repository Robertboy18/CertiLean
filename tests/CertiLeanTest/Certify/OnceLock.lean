/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.Once
import CertiLean.Simulation.Concrete.Body.Once.Cold
import CertiLean.Simulation.Concrete.Call.Header
import CertiLean.Simulation.Concrete.SelfTail.Entry
import CertiLean.Simulation.Dispatcher
import CertiLean.EndToEnd.Closing.Once.Cold
import CertiLean.EndToEnd.Closing.Once.InitRuns
import CertiLean.Tactic.Axioms

/-!
# The lock word of a once cell

`lean_obj_once_cold` (Lean 4.35, `object.cpp.o` at `9a10-9a5e`) takes the lock word `tok->lock`
(offset 4 of `lean_once_cell_t`, `lean.h:3812-3815`) before it reads `tok->state`, and waits while
another value than 0 is there. The contract `OnceColdRuntimeLayer.Call` therefore has no rule from
a cell whose lock word does not load 0 (`Call.onceCellUnlocked`).

In the program `Once.onceInput` (the cell `l_c_once` at the block `.one`, the slot `l_c` at the
block `.bit0 .one`), `lockedMemory` is the warmed memory `Once.warmedMemory` (the slot holds the
word of `lean_box(42)` and the state is 1) with 1 stored into the lock word: the cell
`{state = 1, lock = 1}`. `lockedMemory_rejected`: no call of the contract starts there, for every
runtime, initializer, external, argument `init`, trace, result and final memory, although the state
loads 1 and the slot a word. `coldLockedMemory_rejected`: nor from the initial memory of
`onceInput` with 1 stored into the lock word, the cell `{state = 0, lock = 1}`.

Both rejections cover every rule of the contract, the cold paths `lean_uint8_once_cold` to
`lean_float_once_cold` of the scalar once reads as well as `lean_obj_once_cold`.

`warmedMemory_call`: from the warmed memory itself (`{state = 1, lock = 0}`), the `warm` rule
applies to the external `lean_obj_once_cold` at every signature, through `lockedMemory` (the store
of 1 into the lock word) and the store of 0 back, and returns the word of `lean_box(42)`.
`warmedMemory_scalarCall`: the `scalarWarm` rule applies there to the cold path of every scalar
once read whose slot is a 64-bit word (`lean_uint64_once_cold` and `lean_usize_once_cold`) and
returns the same word. The cold paths `lean_float32_once_cold` and `lean_float_once_cold` are
paths of `scalarColdPaths` at the `float` and `double` chunks (two examples).

`initialMemory_scalarCold`: from the initial memory of `onceInput` (`{state = 0, lock = 0}`), the
`scalarCold` rule applies to `lean_uint64_once_cold` for the initializer that returns the 64-bit
word 7 and leaves the memory unchanged: the call stores 7 into the slot, 1 into the state, releases
the lock and returns 7. `initialMemory_scalarCold_again`: a second call from the memory after it
is a `scalarWarm` call that returns 7 again (`Call.rewarm`), for every initializer meaning.
The lock premise of the `scalarCold` rule is a premise, not derived: left out, it stays an open
goal (the `#guard_msgs` check after `initialMemory_scalarCold_again`).
`initSilent_dispatcher`: every function of every program is silent (`InitSilent`) in the runtime
`EndToEnd.dispatcher program` of certify's claims, whose trace type is the `Unit` of
`Runtime.Interface.empty`.

`scalarOnce_coldRead`: the Clight-level cold read of a scalar once read in a program
(`clight1ScalarOnceCold_callReturn`). The program `scalarColdInput` has the cell `l_d_once`
(block `.one`), the `uint8_t` slot `l_d` (block `.bit0 .one`) of `Once.scalarItems`, the
initializer `static uint8_t _init_l_d(void) { return 7; }` (block `.bit1 .one`), the external
`lean_uint8_once_cold` (the lowering of its trusted spec, `scalarColdExternal_spec`) and the once
read `lean_uint8_once`. `scalarInit_initRun` is the `InitRun` witness of `_init_l_d`: in every
runtime and from every memory, the value 7. `scalarInit_initSilent`: `_init_l_d` is silent in every
runtime, at every trace type. For every base runtime, the call of `lean_uint8_once` from the
initial memory returns the `int` value 7 with the empty traces of the base, keeps every valid
block of the initial memory other than the slot and the cell, and leaves the cell warm with the
stored value `.scalar (.uint8 7)`.

`scalarColdRuntime_dispatcher`: at the runtime of certify's claims, that runtime is
`EndToEnd.onceColdDispatcher scalarColdProgram`. `scalarOnce_coldCallReturn`: the initial memory
is cold for the table of `l_d` (`OnceStatics.ColdOrWarm`, at the `uint8_t` chunk of the slot), and
the call of `lean_uint8_once` from it has the outcome `EndToEnd.OnceColdCallReturn` of the cold
claim shape. `scalarInit_initRefines`: `_init_l_d` meets the initializer premise
`EndToEnd.OnceInitRefines` of the cold claim `EndToEnd.OnceColdCallRefines` at the value
`.scalar (.uint8 7)`.
-/

open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLeanTest.Certify.Once

namespace CertiLeanTest.Certify.OnceLock

/-- The warmed memory of `onceInput` with 1 stored into the lock word of the cell:
`{state = 1, lock = 1}`. -/
def lockedMemory : Option Memory.State :=
  warmedMemory.bind fun memory => memory.store .int32 .one 4 (.int 1)

/-- The memory after the store of 0 into the lock word of `lockedMemory`. -/
def releasedMemory : Option Memory.State :=
  lockedMemory.bind fun memory => memory.store .int32 .one 4 (.int 0)

/-- The initial memory of `onceInput` with 1 stored into the lock word of the cell:
`{state = 0, lock = 1}`. -/
def coldLockedMemory : Option Memory.State :=
  (Global.initialMemory onceInput).bind fun memory => memory.store .int32 .one 4 (.int 1)

theorem lockedMemory_isSome : lockedMemory.isSome = true := by
  decide +kernel

theorem releasedMemory_isSome : releasedMemory.isSome = true := by
  decide +kernel

theorem coldLockedMemory_isSome : coldLockedMemory.isSome = true := by
  decide +kernel

/-- The state, the lock word and the slot of `lockedMemory`: 1, 1 and the word of
`lean_box(42)`. -/
theorem lockedMemory_loads :
    lockedMemory.bind (fun memory => memory.load .int32 .one 0) = some (.int 1) ∧
      lockedMemory.bind (fun memory => memory.load .int32 .one 4) = some (.int 1) ∧
      lockedMemory.bind (fun memory => memory.load .int64 (.bit0 .one) 0) =
        some (.long (taggedWord 42)) := by
  decide +kernel

/-- The state and the lock word of `coldLockedMemory`: 0 and 1. -/
theorem coldLockedMemory_loads :
    coldLockedMemory.bind (fun memory => memory.load .int32 .one 0) = some (.int 0) ∧
      coldLockedMemory.bind (fun memory => memory.load .int32 .one 4) = some (.int 1) := by
  decide +kernel

/-- The lock word of `warmedMemory` loads 0 and is writable, and the slot of `releasedMemory` holds
the word of `lean_box(42)`. -/
theorem warmedMemory_unlocked :
    warmedMemory.bind (fun memory => memory.load .int32 .one 4) = some (.int 0) ∧
      warmedMemory.map (fun memory => memory.validAccess .int32 .one 4 .writable) = some true ∧
      releasedMemory.bind (fun memory => memory.load .int64 (.bit0 .one) 0) =
        some (.long (taggedWord 42)) := by
  decide +kernel

/-- **No call of a once cold path starts from the cell `{state = 1, lock = 1}`.** In
`lockedMemory` the state of the cell loads 1 and the slot the word of `lean_box(42)`, but the lock
word loads 1, and the contract `OnceColdRuntimeLayer.Call` has no rule on `&l_c` and `&l_c_once`
from it, for every runtime `base`, program `input`, initializer meaning `initRun`, external
(`lean_obj_once_cold` or the cold path of a scalar once read), argument `init`, trace, result and
final memory. -/
theorem lockedMemory_rejected :
    ∃ locked, lockedMemory = some locked ∧
      locked.load .int32 .one 0 = some (.int 1) ∧
      locked.load .int64 (.bit0 .one) 0 = some (.long (taggedWord 42)) ∧
      ∀ (base : Runtime.Interface) (input : Clight.ProgramInput)
        (initRun : Value → Memory.State → Memory.State → Value → Prop)
        (external : Clight.ExternalFunction) (init : Value) (trace : base.Trace)
        (result : Value) (final : Memory.State),
        ¬ OnceColdRuntimeLayer.Call base input initRun external
          [.pointer (.bit0 .one) Offset.zero, .pointer .one Offset.zero, init] locked trace result
          final := by
  obtain ⟨locked, lockedEq⟩ := Option.isSome_iff_exists.mp lockedMemory_isSome
  obtain ⟨state, lock, slot⟩ := lockedMemory_loads
  rw [lockedEq, Option.bind_some] at state lock slot
  exact ⟨locked, lockedEq, state, slot, fun _ _ _ _ _ _ _ _ call =>
    absurd (lock.symm.trans call.onceCellUnlocked.1.1) (by decide)⟩

/-- **No call of a once cold path starts from the cell `{state = 0, lock = 1}`.** In
`coldLockedMemory` the state of the cell loads 0 and the lock word 1, and the contract
`OnceColdRuntimeLayer.Call` has no rule on `&l_c` and `&l_c_once` from it. -/
theorem coldLockedMemory_rejected :
    ∃ locked, coldLockedMemory = some locked ∧
      locked.load .int32 .one 0 = some (.int 0) ∧
      ∀ (base : Runtime.Interface) (input : Clight.ProgramInput)
        (initRun : Value → Memory.State → Memory.State → Value → Prop)
        (external : Clight.ExternalFunction) (init : Value) (trace : base.Trace)
        (result : Value) (final : Memory.State),
        ¬ OnceColdRuntimeLayer.Call base input initRun external
          [.pointer (.bit0 .one) Offset.zero, .pointer .one Offset.zero, init] locked trace result
          final := by
  obtain ⟨locked, lockedEq⟩ := Option.isSome_iff_exists.mp coldLockedMemory_isSome
  obtain ⟨state, lock⟩ := coldLockedMemory_loads
  rw [lockedEq, Option.bind_some] at state lock
  exact ⟨locked, lockedEq, state, fun _ _ _ _ _ _ _ _ call =>
    absurd (lock.symm.trans call.onceCellUnlocked.1.1) (by decide)⟩

/-- The facts of a warm call from `warmedMemory`: its cell is unlocked, the store of 1 into the lock
word leads to `lockedMemory`, where the state loads 1, and the store of 0 back to
`releasedMemory`, where the slot loads the word of `lean_box(42)`. -/
theorem warmedMemory_warm :
    ∃ warmed locked final, warmedMemory = some warmed ∧ releasedMemory = some final ∧
      OnceCellUnlocked warmed .one ∧ warmed.store .int32 .one 4 (.int 1) = some locked ∧
      locked.load .int32 .one 0 = some (.int 1) ∧
      locked.store .int32 .one 4 (.int 0) = some final ∧
      final.load .int64 (.bit0 .one) 0 = some (.long (taggedWord 42)) := by
  obtain ⟨warmed, warmedEq⟩ := Option.isSome_iff_exists.mp warmedMemory_isSome
  obtain ⟨locked, lockedEq⟩ := Option.isSome_iff_exists.mp lockedMemory_isSome
  obtain ⟨final, finalEq⟩ := Option.isSome_iff_exists.mp releasedMemory_isSome
  have acquire : warmed.store .int32 .one 4 (.int 1) = some locked := by
    rw [← lockedEq, lockedMemory, warmedEq, Option.bind_some]
  have release : locked.store .int32 .one 4 (.int 0) = some final := by
    rw [← finalEq, releasedMemory, lockedEq, Option.bind_some]
  obtain ⟨state, -, -⟩ := lockedMemory_loads
  obtain ⟨lock, writable, slot⟩ := warmedMemory_unlocked
  rw [lockedEq, Option.bind_some] at state
  rw [warmedEq, Option.bind_some] at lock
  have unlocked : OnceCellUnlocked warmed .one := by
    rw [warmedEq] at writable
    exact ⟨lock, Option.some.inj writable⟩
  rw [finalEq, Option.bind_some] at slot
  exact ⟨warmed, locked, final, warmedEq, finalEq, unlocked, acquire, state, release, slot⟩

/-- **The `warm` rule from the cell `{state = 1, lock = 0}`.** From `warmedMemory`, the call of the
external `lean_obj_once_cold` (at every signature) on `&l_c`, `&l_c_once` and every `init` is a
call of the contract `OnceColdRuntimeLayer.Call` for every runtime, program and initializer
meaning: it stores 1 into the lock word (to `lockedMemory`), reads the state 1, stores 0 into the
lock word and returns the word of `lean_box(42)` with the empty trace. -/
theorem warmedMemory_call :
    ∃ warmed final, warmedMemory = some warmed ∧ releasedMemory = some final ∧
      ∀ (base : Runtime.Interface) (input : Clight.ProgramInput)
        (initRun : Value → Memory.State → Memory.State → Value → Prop)
        (signature : Clight.Signature) (init : Value),
        OnceColdRuntimeLayer.Call base input initRun
          (ToClight.externalFunction LP64ClightContext.context "lean_obj_once_cold" signature)
          [.pointer (.bit0 .one) Offset.zero, .pointer .one Offset.zero, init] warmed
          base.emptyTrace (.long (taggedWord 42)) final := by
  obtain ⟨warmed, _, final, warmedEq, finalEq, unlocked, acquire, state, release, slot⟩ :=
    warmedMemory_warm
  exact ⟨warmed, final, warmedEq, finalEq, fun _ _ _ signature _ =>
    .warm ⟨signature, rfl⟩ unlocked acquire state release slot⟩

/-- **The `scalarWarm` rule from the cell `{state = 1, lock = 0}`.** From `warmedMemory`, the call
of the cold path `kind.onceColdName` (at every signature) of every scalar once read whose slot is
read as a 64-bit word (`kind.chunk = .int64`: `uint64` and `usize`) on `&l_c`, `&l_c_once` and
every `init` is a call of the contract through the same memories as `warmedMemory_call`, and returns
the 64-bit word the slot holds. -/
theorem warmedMemory_scalarCall :
    ∃ warmed final, warmedMemory = some warmed ∧ releasedMemory = some final ∧
      ∀ (base : Runtime.Interface) (input : Clight.ProgramInput)
        (initRun : Value → Memory.State → Memory.State → Value → Prop)
        (kind : OnceHeaderClight.ScalarOnceKind), kind.chunk = .int64 →
        ∀ (signature : Clight.Signature) (init : Value),
        OnceColdRuntimeLayer.Call base input initRun
          (ToClight.externalFunction LP64ClightContext.context kind.onceColdName signature)
          [.pointer (.bit0 .one) Offset.zero, .pointer .one Offset.zero, init] warmed
          base.emptyTrace (.long (taggedWord 42)) final := by
  obtain ⟨warmed, _, final, warmedEq, finalEq, unlocked, acquire, state, release, slot⟩ :=
    warmedMemory_warm
  exact ⟨warmed, final, warmedEq, finalEq, fun _ _ _ kind chunk signature _ =>
    .scalarWarm (chunk ▸ kind.mem_scalarColdPaths) ⟨signature, rfl⟩ unlocked acquire state release
      (chunk ▸ slot)⟩

example : OnceHeaderClight.ScalarOnceKind.uint64.chunk = .int64 := rfl
example : OnceHeaderClight.ScalarOnceKind.usize.chunk = .int64 := rfl

-- The cold paths of the float once reads are the paths of the kinds `float32` and `float` of
-- `scalarColdPaths`, at the `float` and `double` chunks.
example : ("lean_float32_once_cold", Clight.MemoryChunk.float32) ∈ scalarColdPaths :=
  OnceHeaderClight.ScalarOnceKind.float32.mem_scalarColdPaths
example : ("lean_float_once_cold", Clight.MemoryChunk.float64) ∈ scalarColdPaths :=
  OnceHeaderClight.ScalarOnceKind.float.mem_scalarColdPaths

/-- The memory after the cold path of `lean_uint64_once_cold` from `coldLockedMemory` for an
initializer that returns the 64-bit word 7 without a store: 7 stored into the slot, then 1 into the
state, then 0 into the lock word. -/
def scalarStoredMemory : Option Memory.State :=
  coldLockedMemory.bind fun memory => memory.store .int64 (.bit0 .one) 0 (.long 7)

/-- `scalarStoredMemory` with 1 stored into the state. -/
def scalarPublishedMemory : Option Memory.State :=
  scalarStoredMemory.bind fun memory => memory.store .int32 .one 0 (.int 1)

/-- `scalarPublishedMemory` with 0 stored into the lock word. -/
def scalarFinalMemory : Option Memory.State :=
  scalarPublishedMemory.bind fun memory => memory.store .int32 .one 4 (.int 0)

theorem scalarMemories_isSome :
    scalarStoredMemory.isSome = true ∧ scalarPublishedMemory.isSome = true ∧
      scalarFinalMemory.isSome = true := by
  decide +kernel

/-- The lock word of the initial memory of `onceInput` loads 0 and is writable, and the slot of
`scalarFinalMemory` loads the 64-bit word 7. -/
theorem scalarMemories_loads :
    (Global.initialMemory onceInput).bind (fun memory => memory.load .int32 .one 4) =
        some (.int 0) ∧
      (Global.initialMemory onceInput).map
          (fun memory => memory.validAccess .int32 .one 4 .writable) = some true ∧
      scalarFinalMemory.bind (fun memory => memory.load .int64 (.bit0 .one) 0) =
        some (.long 7) := by
  decide +kernel

/-- **The `scalarCold` rule from the cell `{state = 0, lock = 0}`.** From the initial memory of
`onceInput`, the call of `lean_uint64_once_cold` (at every signature) on `&l_c`, `&l_c_once` and
every `init`, for the initializer meaning that returns the word 7 and leaves the memory unchanged,
is a call of the contract: it stores 1 into the lock word (to `coldLockedMemory`), reads the state
0, runs the initializer, stores 7 into the slot, 1 into the state and 0 into the lock word (to
`scalarFinalMemory`) and returns 7 with the empty trace. -/
theorem initialMemory_scalarCold :
    ∃ initial final, Global.initialMemory onceInput = some initial ∧
      scalarFinalMemory = some final ∧
      ∀ (base : Runtime.Interface) (input : Clight.ProgramInput) (signature : Clight.Signature)
        (init : Value),
        OnceColdRuntimeLayer.Call base input
          (fun _ memory initialized value => initialized = memory ∧ value = .long 7)
          (ToClight.externalFunction LP64ClightContext.context
            OnceHeaderClight.ScalarOnceKind.uint64.onceColdName signature)
          [.pointer (.bit0 .one) Offset.zero, .pointer .one Offset.zero, init] initial
          base.emptyTrace (.long 7) final := by
  obtain ⟨initial, initialEq⟩ := Option.isSome_iff_exists.mp initialMemory_isSome
  obtain ⟨locked, lockedEq⟩ := Option.isSome_iff_exists.mp coldLockedMemory_isSome
  obtain ⟨storedSome, publishedSome, finalSome⟩ := scalarMemories_isSome
  obtain ⟨stored, storedEq⟩ := Option.isSome_iff_exists.mp storedSome
  obtain ⟨published, publishedEq⟩ := Option.isSome_iff_exists.mp publishedSome
  obtain ⟨final, finalEq⟩ := Option.isSome_iff_exists.mp finalSome
  have acquire : initial.store .int32 .one 4 (.int 1) = some locked := by
    rw [← lockedEq, coldLockedMemory, initialEq, Option.bind_some]
  have storeSlot : locked.store .int64 (.bit0 .one) 0 (.long 7) = some stored := by
    rw [← storedEq, scalarStoredMemory, lockedEq, Option.bind_some]
  have storeState : stored.store .int32 .one 0 (.int 1) = some published := by
    rw [← publishedEq, scalarPublishedMemory, storedEq, Option.bind_some]
  have release : published.store .int32 .one 4 (.int 0) = some final := by
    rw [← finalEq, scalarFinalMemory, publishedEq, Option.bind_some]
  obtain ⟨state, -⟩ := coldLockedMemory_loads
  obtain ⟨lock, writable, slot⟩ := scalarMemories_loads
  rw [lockedEq, Option.bind_some] at state
  rw [initialEq, Option.bind_some] at lock
  rw [initialEq, Option.map_some] at writable
  rw [finalEq, Option.bind_some] at slot
  exact ⟨initial, final, initialEq, finalEq, fun _ _ signature _ =>
    .scalarCold OnceHeaderClight.ScalarOnceKind.uint64.mem_scalarColdPaths ⟨signature, rfl⟩
      ⟨lock, Option.some.inj writable⟩ acquire state ⟨rfl, rfl⟩ storeSlot storeState release
      slot⟩

/-- **A second call returns the word of the first.** From `scalarFinalMemory`, the memory after
the cold call of `initialMemory_scalarCold`, the call of `lean_uint64_once_cold` on the same
arguments is a call of the contract that returns 7 again (the `scalarWarm` rule, by
`Call.rewarm`, since the slot and the cell are distinct blocks). -/
theorem initialMemory_scalarCold_again :
    ∃ final, scalarFinalMemory = some final ∧
      ∀ (base : Runtime.Interface) (input : Clight.ProgramInput) (signature : Clight.Signature)
        (init : Value), ∃ again,
        OnceColdRuntimeLayer.Call base input
          (fun _ memory initialized value => initialized = memory ∧ value = .long 7)
          (ToClight.externalFunction LP64ClightContext.context
            OnceHeaderClight.ScalarOnceKind.uint64.onceColdName signature)
          [.pointer (.bit0 .one) Offset.zero, .pointer .one Offset.zero, init] final
          base.emptyTrace (.long 7) again := by
  obtain ⟨_, final, _, finalEq, call⟩ := initialMemory_scalarCold
  exact ⟨final, finalEq, fun base input signature init =>
    (call base input signature init).rewarm (by decide)⟩

-- The lock premise of the `scalarCold` rule stays an open goal when it is left out.
/--
error: unsolved goals
base : Interface
input : Clight.ProgramInput
initial locked stored published final : Memory.State
signature : Clight.Signature
init : Value
acquire : initial.store Clight.MemoryChunk.int32 Clight.Positive.one 4 (Value.int 1) = some locked
state : locked.load Clight.MemoryChunk.int32 Clight.Positive.one 0 = some (Value.int 0)
storeSlot : locked.store Clight.MemoryChunk.int64 Clight.Positive.one.bit0 0 (Value.long 7) = some stored
storeState : stored.store Clight.MemoryChunk.int32 Clight.Positive.one 0 (Value.int 1) = some published
release : published.store Clight.MemoryChunk.int32 Clight.Positive.one 4 (Value.int 0) = some final
slot : final.load Clight.MemoryChunk.int64 Clight.Positive.one.bit0 0 = some (Value.long 7)
⊢ OnceCellUnlocked initial Clight.Positive.one
-/
#guard_msgs in
example {base : Runtime.Interface} {input : Clight.ProgramInput}
    {initial locked stored published final : Memory.State} {signature : Clight.Signature}
    {init : Value}
    (acquire : initial.store .int32 .one 4 (.int 1) = some locked)
    (state : locked.load .int32 .one 0 = some (.int 0))
    (storeSlot : locked.store .int64 (.bit0 .one) 0 (.long 7) = some stored)
    (storeState : stored.store .int32 .one 0 (.int 1) = some published)
    (release : published.store .int32 .one 4 (.int 0) = some final)
    (slot : final.load .int64 (.bit0 .one) 0 = some (.long 7)) :
    OnceColdRuntimeLayer.Call base input
      (fun _ memory initialized value => initialized = memory ∧ value = .long 7)
      (ToClight.externalFunction LP64ClightContext.context
        OnceHeaderClight.ScalarOnceKind.uint64.onceColdName signature)
      [.pointer (.bit0 .one) Offset.zero, .pointer .one Offset.zero, init] initial
      base.emptyTrace (.long 7) final := by
  refine .scalarCold OnceHeaderClight.ScalarOnceKind.uint64.mem_scalarColdPaths ⟨signature, rfl⟩
    ?_ acquire state ⟨rfl, rfl⟩ storeSlot storeState release slot

/-- THE BAR instance of `OnceColdRuntimeLayer.InitSilent`: every function of every program is
silent in `EndToEnd.dispatcher program`, the runtime of certify's claims (the generated runtime
over `Runtime.Interface.empty`), whose only trace is the `()` of the empty interface. -/
theorem initSilent_dispatcher (program : CheckedProgram) (function : Clight.Function) :
    OnceColdRuntimeLayer.InitSilent program (EndToEnd.dispatcher program) function :=
  .of_trace_eq fun _ => rfl

/-- The identifiers of `lean_uint8_once` and its cold path `lean_uint8_once_cold`, with the
parameters and the once-cell members of `onceIds`. -/
def scalarIds : OnceHeaderClight.Identifiers :=
  { onceIds with
    once := LP64ClightContext.sourceIdentifier "lean_uint8_once"
    onceCold := LP64ClightContext.sourceIdentifier "lean_uint8_once_cold" }

/-- `static uint8_t _init_l_d(void) { return 7; }`: the initializer of the closed term `l_d`. -/
def scalarInit : Clight.Function where
  returnType := ScalarClight.uint8Type
  callingConvention := Clight.defaultCallingConvention
  parameters := []
  variables := []
  temporaries := []
  body := .return (some (.constInt 7 ScalarClight.uint8Type))

/-- The external `lean_uint8_once_cold` of the unit, at the signature of its parameter types. -/
def scalarColdExternal : Clight.ExternalFunction :=
  ToClight.externalFunction LP64ClightContext.context "lean_uint8_once_cold"
    (ToClight.externalSignature
      (OnceHeaderClight.typedParameterTypes scalarIds ScalarClight.uint8Type)
      ScalarClight.uint8Type Clight.defaultCallingConvention)

/-- The program of the once cell `l_d_once` (block `.one`), the `uint8_t` slot `l_d`
(block `.bit0 .one`), the initializer `_init_l_d` (block `.bit1 .one`), the external
`lean_uint8_once_cold` and the once read `lean_uint8_once`. -/
def scalarColdInput : Clight.ProgramInput where
  compositeTypes := [OnceCellClight.composite LP64ClightContext.onceCellIdentifiers]
  definitions := [
    (LP64ClightContext.sourceIdentifier "l_d_once", .variable
      { info := OnceCellClight.type LP64ClightContext.onceCellIdentifiers
        initializers := OnceCellClight.initializerData
        readonly := false
        volatile := false }),
    (LP64ClightContext.sourceIdentifier "l_d", .variable
      { info := ScalarClight.uint8Type
        initializers := [.space 1]
        readonly := false
        volatile := false }),
    (LP64ClightContext.sourceIdentifier "_init_l_d", .function (.internal scalarInit)),
    (scalarIds.onceCold, .function (.external scalarColdExternal
      (OnceHeaderClight.typedParameterTypes scalarIds ScalarClight.uint8Type)
      ScalarClight.uint8Type Clight.defaultCallingConvention)),
    (scalarIds.once, .function (.internal
      (OnceHeaderClight.clight1TypedFunction scalarIds ScalarClight.uint8Type)))]
  publicNames := []
  main := LP64ClightContext.sourceIdentifier "l_d"

/-- The checked program of `scalarColdInput`. -/
def scalarColdProgram : CheckedProgram where
  input := scalarColdInput
  composites :=
    (buildCompositeEnvironment scalarColdInput.compositeTypes).toOption.getD
      CompositeEnvironment.empty
  compositeCheck := by kernel_rfl

/-- The external of `scalarColdInput` is the lowering of the trusted spec of
`lean_uint8_once_cold` (`RuntimeHeaderClight.scalarOnceColdSpec`). -/
theorem scalarColdExternal_spec :
    RuntimeHeaderClight.externalFundef LP64ClightContext.context
        (RuntimeHeaderClight.scalarOnceColdSpec LP64ClightContext.context .uint8) =
      .external scalarColdExternal
        (OnceHeaderClight.typedParameterTypes scalarIds ScalarClight.uint8Type)
        ScalarClight.uint8Type Clight.defaultCallingConvention :=
  rfl

/-- The function pointer `&_init_l_d` designates `_init_l_d` in the concrete model of every
runtime. -/
theorem scalarInit_found (runtime : Runtime.Interface) :
    (clightModel scalarColdProgram runtime).findFunction
        (.pointer (.bit1 .one) Offset.zero) = some (.internal scalarInit) :=
  rfl

/-- For every runtime, the call of `_init_l_d` with no argument computes the `int` value 7 (the
return statement casts the constant 7 to `uint8_t`). -/
theorem scalarInit_computes (runtime : Runtime.Interface) :
    Runtime.Header.Inline.Computes scalarColdProgram runtime scalarInit [] (.int 7) := by
  refine Runtime.Header.Inline.computes_of_execStmt? .nil (fun _ member => nomatch member) rfl
    trivial fun _ _ => ?_
  header_exec [scalarInit]

/-- **`_init_l_d` is silent in every runtime** (`InitSilent`, at every trace type): a run of its
call from a caller frame with the empty continuation is the entry, the return of 7, the return
into the caller and the caller's exit, four steps with the empty trace, after which no step
leaves. The body calls no function, so no step of the run is an external call. -/
theorem scalarInit_initSilent (runtime : Runtime.Interface) :
    OnceColdRuntimeLayer.InitSilent scalarColdProgram runtime scalarInit := by
  intro caller temporary callerLocals callerTemps memory traces later steps
  rcases steps with _ | ⟨enter, steps⟩
  · exact fun _ member => nomatch member
  cases enter
  refine List.forall_mem_cons.mpr ⟨rfl, ?_⟩
  rcases steps with _ | ⟨exit, steps⟩
  · exact fun _ member => nomatch member
  cases exit
  refine List.forall_mem_cons.mpr ⟨rfl, ?_⟩
  rcases steps with _ | ⟨back, steps⟩
  · exact fun _ member => nomatch member
  cases back
  refine List.forall_mem_cons.mpr ⟨rfl, ?_⟩
  rcases steps with _ | ⟨callerExit, steps⟩
  · exact fun _ member => nomatch member
  cases callerExit
  refine List.forall_mem_cons.mpr ⟨rfl, ?_⟩
  rcases steps with _ | ⟨stuck, steps⟩
  · exact fun _ member => nomatch member
  cases stuck

/-- The initial memory of `scalarColdInput` exists. -/
theorem scalarColdInput_initialMemory_isSome :
    (Global.initialMemory scalarColdInput).isSome = true := by
  decide +kernel

/-- In the initial memory of `scalarColdInput`, the state and the lock word of the cell load 0
and are writable, the slot is writable as a `uint8_t`, and the next block is the sixth. -/
theorem scalarColdInput_loads :
    (Global.initialMemory scalarColdInput).map (fun memory =>
        (memory.load .int32 .one 0, memory.load .int32 .one 4,
          memory.validAccess .int32 .one 0 .writable, memory.validAccess .int32 .one 4 .writable,
          memory.validAccess .int8Unsigned (.bit0 .one) 0 .writable, memory.nextBlock.toNat)) =
      some (some (.int 0), some (.int 0), true, true, true, 6) := by
  decide +kernel

/-- **The `InitRun` witness of `_init_l_d`.** In every runtime and from every memory, the call of
the function at `&_init_l_d` (the block `.bit1 .one`) of `scalarColdProgram` with no argument
runs back to a caller frame with the `int` value 7, the word of the `uint8_t` 7, with empty
traces, in a memory that preserves every block of the calling memory. -/
theorem scalarInit_initRun (runtime : Runtime.Interface) (memory : Memory.State) :
    ∃ initialized, memory.PreservesExistingBlocks initialized ∧
      OnceColdRuntimeLayer.InitRun scalarColdProgram runtime
        (.pointer (.bit1 .one) Offset.zero) memory initialized (.int 7) := by
  obtain ⟨initialized, preservation, steps⟩ := (scalarInit_computes runtime).callReturn memory
  obtain ⟨traces, steps⟩ := steps scalarInit scalarIds.callTemporary
    (ClightSemantics.emptyLocalEnvironment _) (ClightSemantics.createUndefinedTemps _ []) .stop
  exact ⟨initialized, preservation, scalarInit, scalarInit, scalarIds.callTemporary, _, _, .stop,
    traces, scalarInit_found runtime, steps, scalarInit_initSilent runtime _ _ _ _ _ _ _ steps⟩

/-- The one-entry table of the closed term `l_d`: its slot `l_d` and its cell `l_d_once`, with the
stored value `.scalar (.uint8 7)` that `_init_l_d` computes. -/
abbrev scalarStatics : OnceStatics :=
  OnceStatics.mk [(`l_d, LP64ClightContext.sourceIdentifier "l_d",
    LP64ClightContext.sourceIdentifier "l_d_once")] fun _ => .scalar (.uint8 7)

/-- The runtime of `scalarOnce_coldRead`: `base` extended by the contract of the cold paths of the
once reads, with the initializer meaning `InitRun` in `base`. -/
abbrev scalarColdRuntime (base : Runtime.Interface) : Runtime.Interface :=
  OnceColdRuntimeLayer.extend base scalarColdInput
    (OnceColdRuntimeLayer.InitRun scalarColdProgram base)

/--
**THE BAR instance of `OnceColdRuntimeLayer.clight1ScalarOnceCold_callReturn`: the cold read of
`lean_uint8_once` in a program.** For every base runtime `base`, in `scalarColdProgram` with the
runtime `scalarColdRuntime base`, from the initial memory of `scalarColdInput` (the cell
`{state = 0, lock = 0}` of `LEAN_ONCE_CELL_INITIALIZER`), the call of the Clight1 once read
`lean_uint8_once` on `&l_d`, `&l_d_once` and `&_init_l_d` returns to every caller frame with the
`int` value 7 in the result temporary, the word of the `uint8_t` value 7 that `_init_l_d` returns
(`scalarInit_initRun`), in eleven steps with the empty trace `base.emptyTrace`. With every valid
block of the initial memory reserved, the final memory keeps those other than the slot and the
cell (the blocks 3 to 5 of `_init_l_d`, `lean_uint8_once_cold` and `lean_uint8_once`), the
one-entry table of `l_d` with the stored value `.scalar (.uint8 7)` is warm in it, the cell is
unlocked again, and a world extending the entry world of the initial memory relates the empty
source state, in which the word 7 represents `.scalar (.uint8 7)`, for all projection
identifiers. The premises of the theorem hold here: `initRefines` by
`ClightCallRun.of_computes` with the body of `_init_l_d` (`scalarInit_computes`), the silence
premise by `scalarInit_initSilent` (step inversion, at the trace type of `base`), and the lock
premise and the state 0 by `scalarColdInput_loads`.
-/
theorem scalarOnce_coldRead (base : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    ∃ initial finalAllocation finalMemory, Global.initialMemory scalarColdInput = some initial ∧
      (BlockAllocation.entry initial.nextBlock).Extends finalAllocation ∧
      finalAllocation.ValueRelation (.scalar (.uint8 7)) (.int 7) ∧
      initial.PreservesReservedBlocks
        (fun block => initial.validBlock block ∧ block ≠ .bit0 .one ∧ block ≠ .one) finalMemory ∧
      scalarStatics.Warm scalarColdInput initial.validBlock finalAllocation finalMemory ∧
      OnceCellUnlocked finalMemory .one ∧
      AllocationStateRelation projectionIds initial.validBlock finalAllocation
        CertiLean.Runtime.State.empty finalMemory ∧
      ∀ (caller : Clight.Function) (result : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment
          (clightModel scalarColdProgram (scalarColdRuntime base)))
        (callerTemps : ClightSemantics.TempEnvironment
          (clightModel scalarColdProgram (scalarColdRuntime base)))
        (continuation : ClightSemantics.Continuation
          (clightModel scalarColdProgram (scalarColdRuntime base))),
        ClightSemantics.Steps (clightModel scalarColdProgram (scalarColdRuntime base))
          (Laws.Clight1FunctionEntry scalarColdProgram (scalarColdRuntime base))
          (.calling (.internal
              (OnceHeaderClight.clight1TypedFunction scalarIds ScalarClight.uint8Type))
            [.pointer (.bit0 .one) Offset.zero, .pointer .one Offset.zero,
              .pointer (.bit1 .one) Offset.zero]
            (.call (some result) caller callerLocals callerTemps continuation) initial)
          (List.replicate 11 base.emptyTrace)
          (.executing caller .skip continuation callerLocals (callerTemps.set result (.int 7))
            finalMemory) := by
  obtain ⟨initial, initialEq⟩ := Option.isSome_iff_exists.mp scalarColdInput_initialMemory_isSome
  have loads := scalarColdInput_loads
  simp only [initialEq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at loads
  obtain ⟨cold, lock, cellWritable, lockWritable, slotWritable, next⟩ := loads
  have slotValid : initial.validBlock (.bit0 .one) := by show _ < _; rw [next]; decide
  have cellValid : initial.validBlock .one := by show _ < _; rw [next]; decide
  obtain ⟨target, finalAllocation, finalMemory, extension, related, outside, warm, unlocked, final,
      steps⟩ :=
    OnceColdRuntimeLayer.clight1ScalarOnceCold_callReturn (program := scalarColdProgram)
      (base := base) (projectionIds := projectionIds) (ids := scalarIds)
      (name := `l_d) (external := scalarColdExternal)
      (slotIdent := LP64ClightContext.sourceIdentifier "l_d")
      (cellIdent := LP64ClightContext.sourceIdentifier "l_d_once")
      (slot := .bit0 .one) (cell := .one) (initBlock := .bit1 .one) (memory := initial)
      (Header.ClightCallRun.of_computes (resultTyped := fun _ => True)
        (state := CertiLean.Runtime.State.empty)
        (fun _ _ related => by
          cases related
          exact ⟨_, scalarInit_computes _, fun _ => ⟨.uint8 7, trivial⟩⟩)
        trivial)
      (scalarInit_initSilent base) rfl (scalarInit_found base) (.scalar (.uint8 7)) rfl
      (by simp [ToClight.ofType, ScalarClight.uint8Type, Pure.pure, Except.pure])
      (GeneratedValueType.mem_scalarColdPaths (kind := .uint8) (.scalar (.uint8 7)) rfl)
      ⟨_, rfl⟩ (by decide +kernel)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..))))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) slotValid cellValid (by decide)
      (AllocationStateRelation.ofEmptyHeap rfl rfl) (fun _ valid => valid) ⟨lock, lockWritable⟩
      cold slotWritable cellWritable
  have representation := related.representation
  cases representation
  exact ⟨initial, finalAllocation, finalMemory, initialEq, extension, related, outside, warm,
    unlocked, final, steps⟩

/-- At the runtime of certify's claims, `EndToEnd.dispatcher scalarColdProgram`, the runtime of
`scalarOnce_coldRead` is the runtime with the cold paths of the claim shape,
`EndToEnd.onceColdDispatcher scalarColdProgram`. -/
theorem scalarColdRuntime_dispatcher :
    scalarColdRuntime (EndToEnd.dispatcher scalarColdProgram) =
      EndToEnd.onceColdDispatcher scalarColdProgram :=
  rfl

/--
**THE BAR instance of the cold claim shape `EndToEnd.OnceColdCallReturn`, and of its caller world
`OnceStatics.ColdOrWarm` at a scalar cell.** In `scalarColdProgram`, at the runtime
`EndToEnd.onceColdDispatcher scalarColdProgram` (`scalarColdRuntime_dispatcher`), the initial memory
of `scalarColdInput` is cold for the one-entry table `scalarStatics` of `l_d` with every source cell
empty, at the entry world and every valid block reserved: the cell is unlocked and loads state 0,
and the `uint8_t` slot is writable at the chunk of the stored value `.scalar (.uint8 7)`. From that
memory, the call of `lean_uint8_once` on `&l_d`, `&l_d_once` and `&_init_l_d` has the outcome
`OnceColdCallReturn` for all projection identifiers, with the empty source state and the result
`.scalar (.uint8 7)`: it returns the word 7 to every caller frame, keeps the valid blocks other than
the slot and the cell (`OnceStatics.OutsideCells`), leaves the table warm and the cell unlocked,
and relates the empty source state (`scalarOnce_coldRead` at the base runtime
`EndToEnd.dispatcher scalarColdProgram`).
-/
theorem scalarOnce_coldCallReturn (projectionIds : ProjectionHeaderClight.Identifiers) :
    ∃ initial, Global.initialMemory scalarColdInput = some initial ∧
      scalarStatics.ColdOrWarm scalarColdInput (fun _ => none) initial.validBlock
        (BlockAllocation.entry initial.nextBlock) initial ∧
      EndToEnd.OnceColdCallReturn scalarColdProgram scalarStatics projectionIds initial.validBlock
        (BlockAllocation.entry initial.nextBlock) initial
        (OnceHeaderClight.clight1TypedFunction scalarIds ScalarClight.uint8Type)
        [.pointer (.bit0 .one) Offset.zero, .pointer .one Offset.zero,
          .pointer (.bit1 .one) Offset.zero]
        CertiLean.Runtime.State.empty (.scalar (.uint8 7)) := by
  obtain ⟨initial, finalAllocation, finalMemory, initialEq, extension, related, outside, warm,
      unlocked, final, steps⟩ :=
    scalarOnce_coldRead (EndToEnd.dispatcher scalarColdProgram) projectionIds
  have loads := scalarColdInput_loads
  simp only [initialEq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at loads
  obtain ⟨cold, lock, cellWritable, lockWritable, slotWritable, next⟩ := loads
  have slotSymbol : (Global.ofProgram scalarColdInput).findSymbol
      (LP64ClightContext.sourceIdentifier "l_d") = some (.bit0 .one) := by decide +kernel
  have cellSymbol : (Global.ofProgram scalarColdInput).findSymbol
      (LP64ClightContext.sourceIdentifier "l_d_once") = some .one := by decide +kernel
  refine ⟨initial, initialEq, ?_, ?_⟩
  · intro entry member
    simp only [List.mem_singleton] at member
    subst member
    exact ⟨.bit0 .one, .one, slotSymbol, by show _ < _; rw [next]; decide, cellSymbol,
      by show _ < _; rw [next]; decide, ⟨lock, lockWritable⟩,
      .inl ⟨rfl, by decide, cold, slotWritable, cellWritable⟩⟩
  · intro caller callerLocals callerTemps continuation temporary
    refine ⟨.int 7, finalMemory, finalAllocation, _,
      steps caller temporary callerLocals callerTemps continuation, extension, outside.mono ?_,
      warm, ?_, final, related⟩
    · rintro block ⟨valid, distinct⟩
      obtain ⟨slotNe, cellNe⟩ := distinct _ (List.mem_singleton_self _)
      exact ⟨valid, fun same => slotNe (by rw [same]; exact slotSymbol),
        fun same => cellNe (by rw [same]; exact cellSymbol)⟩
    · intro entry member cell found
      simp only [List.mem_singleton] at member
      subst member
      obtain rfl : cell = .one := Option.some.inj (found.symm.trans cellSymbol)
      exact unlocked

/-- **The concrete instance of the initializer premise `EndToEnd.OnceInitRefines` of the cold
claim.** `_init_l_d` has no parameter, and at the runtime of certify's claims,
`EndToEnd.dispatcher scalarColdProgram`, every call of it with no argument returns to the caller's
frame with the word 7, related to `.scalar (.uint8 7)` in every world, keeping every block of the
calling memory (`ClightCallRun.of_computes` with `scalarInit_computes`). -/
theorem scalarInit_initRefines :
    EndToEnd.OnceInitRefines scalarColdProgram scalarInit (.scalar (.uint8 7)) :=
  ⟨rfl, fun _ => Header.ClightCallRun.of_computes
    (fun _ _ related => by
      cases related
      exact ⟨_, scalarInit_computes _, fun _ => ⟨.uint8 7, trivial⟩⟩)
    trivial⟩

/-- **The initializer premises of depth 0 of a once read whose initializer reads once cells, at
the table without entries.** `_init_l_d` reads no once cell: `scalarInit_initRefines` gives
`EndToEnd.OnceInitReadsRefines` at depth 0 for the empty inner table
(`EndToEnd.OnceInitReadsRefines.of_initRefines`), and that table is cold or warm at every world
(`OnceStatics.ColdOrWarm.nil`). These are the premises `initReads` and `innerRelated` of
`LocatedRecursiveWith.onceInitReadLet`; its premises `slotApart`, `cellApart` and `keptApart`
quantify over the entries of the inner table and hold there at once. -/
theorem scalarInit_initReads :
    EndToEnd.OnceInitReadsRefines scalarColdProgram 0 ⟨[], fun _ => .scalar (.uint8 7)⟩
        scalarInit (.scalar (.uint8 7)) ∧
      ∀ {cells reserved allocation memory},
        OnceStatics.ColdOrWarm scalarColdProgram.input ⟨[], fun _ => .scalar (.uint8 7)⟩ cells
          reserved allocation memory :=
  ⟨EndToEnd.OnceInitReadsRefines.of_initRefines rfl scalarInit_initRefines,
    OnceStatics.ColdOrWarm.nil rfl⟩

/-- **The initializer premise with no final fact at depth 0.** `scalarInit_initRefines` gives
`EndToEnd.OnceInitRunsWith` at depth 0 for the empty inner table with no final fact
(`EndToEnd.OnceInitRunsWith.of_initRefines`): the premise `initReads` of
`Closing.Input.CalleeEntryReady.onceInitRunsCallRefines` and of
`Closing.Input.CalleeEntryReady.onceInitialRefinesAt` at a read whose initializer is `_init_l_d`. -/
theorem scalarInit_initRuns :
    EndToEnd.OnceInitRunsWith scalarColdProgram 0 ⟨[], fun _ => .scalar (.uint8 7)⟩
      (fun _ _ _ => True) scalarInit (.scalar (.uint8 7)) :=
  EndToEnd.OnceInitRunsWith.of_initRefines rfl scalarInit_initRefines

/-- info: #assert_axioms: checked 29, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms lockedMemory_isSome releasedMemory_isSome coldLockedMemory_isSome
  lockedMemory_loads coldLockedMemory_loads warmedMemory_unlocked lockedMemory_rejected
  coldLockedMemory_rejected warmedMemory_warm warmedMemory_call warmedMemory_scalarCall
  scalarMemories_isSome scalarMemories_loads initialMemory_scalarCold
  initialMemory_scalarCold_again initSilent_dispatcher scalarColdExternal_spec scalarInit_found
  scalarInit_computes scalarInit_initSilent scalarColdInput_initialMemory_isSome
  scalarColdInput_loads scalarInit_initRun scalarOnce_coldRead scalarColdRuntime_dispatcher
  scalarOnce_coldCallReturn scalarInit_initRefines scalarInit_initReads scalarInit_initRuns

end CertiLeanTest.Certify.OnceLock
