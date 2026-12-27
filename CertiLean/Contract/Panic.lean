/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Array.Written
public import CertiLean.Simulation.Claim.Fresh
public import CertiLean.Simulation.Concrete.Layers.CountedIncrement

/-!
# The contract of `lean_panic_fn_borrowed`

`panicCore` is the extern `lean_panic_fn_borrowed`, a function of the runtime library (lean.h:442
declares it, `LEAN_EXPORT`). In Lean it is `default` (Init/Prelude.lean). In object.cpp:203-212 of
Lean 4.37.0 it takes a new reference to the default value (`lean_inc`), prints the message on
standard error if enabled (`lean_panic_impl`), gives up its reference to the message (`lean_dec`)
and returns the default value.

* `PanicReturns`: the calls that the contract admits, with these two changes of counts in this order.
  The message is a string object. When the call holds its last reference, the message is freed.
* `panicEntry`: the entry `lean_object * lean_panic_fn_borrowed(lean_object *, lean_object *)` with
  that rule (the rule reads no MPZ object, so it ignores the ghost).
* `panic_exists` proves existence when the message has a writable count and survives the decrement.
  The default is tagged or points to a distinct block with a writable count. The attribute
  `contract_row` records the entry as the row of `panicCore`.

The contract says nothing about the text on the standard error stream. It is about a process that
continues after a panic and uses the runtime’s own error stream when printing is enabled.

* neither `LEAN_ABORT_ON_PANIC` nor the exit on a panic (`lean_set_exit_on_panic`) is on, since
  otherwise the process ends in the call;
* the program has not replaced the standard error stream of the thread (`IO.setStderr`). The runtime
  writes the message with `lean_io_eprintln`, which runs the closures of the stream of the thread,
  and those of a stream of the program can change its objects.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (stringObjectRep)

/-- **The calls of `lean_object * lean_panic_fn_borrowed(b_lean_obj_arg default_val, lean_obj_arg msg)`**
(object.cpp:209) that the contract admits: the message is a string object. The default value gains one
reference (`lean_inc`, `IncrementWord`), then the message loses one and is freed when that was its last
(`lean_dec`, `DecrementWord`), and the result is the default value. The two can be one object. -/
def PanicReturns (arguments : List Value) (memory : Memory.State) (result : Value)
    (finalMemory : Memory.State) : Prop :=
  ∃ message text middle, arguments = [result, message] ∧ stringObjectRep.holds memory text message ∧
    IncrementWord memory result middle ∧ DecrementWord middle message finalMemory

/-- The registry entry of `lean_object * lean_panic_fn_borrowed(lean_object *, lean_object *)`, with
the rule `PanicReturns` at every ghost. -/
def panicEntry : Entry where
  spec :=
    ⟨"lean_panic_fn_borrowed",
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      RuntimeHeaderClight.objectPointerType LP64ClightContext.context⟩
  rule _ := PanicReturns

/-- **Non-vacuity of `PanicReturns`.** A call exists for a message with a writable count that
survives the decrement (`RcModel.decRef`) and a default that is tagged or points to another
block with a writable count. -/
theorem panic_exists {memory : Memory.State} {result : Value} {block : Block} {text : String}
    {rc rc' : Int32} (message : stringObjectRep.holds memory text (.pointer block Offset.zero))
    (count : DecRef.CountAt memory block Offset.zero rc)
    (writable : memory.validAccess .int32 block 0 .writable = true)
    (kept : CertiLean.Runtime.RcModel.decRef rc = some rc')
    (object : (∃ w : UInt64, result = .long w ∧ w % 2 = 1) ∨
      ∃ other count, result = .pointer other Offset.zero ∧ other ≠ block ∧
        DecRef.CountAt memory other Offset.zero count ∧
          memory.validAccess .int32 other 0 .writable = true) :
    ∃ finalMemory,
      PanicReturns [result, .pointer block Offset.zero] memory result finalMemory := by
  rcases object with ⟨w, rfl, odd⟩ | ⟨other, _, rfl, different, otherCount, otherWritable⟩
  · obtain ⟨finalMemory, release, -⟩ :=
      DecRefRuntimeLayer.exists_release_of_decRef count writable kept
    exact ⟨finalMemory, _, text, memory, rfl, message, .inl ⟨w, rfl, odd, rfl⟩,
      .inr ⟨block, rfl, release⟩⟩
  · obtain ⟨middle, increment⟩ :=
      RefCountRuntimeLayer.exists_incrementMemory (n := 1) otherCount otherWritable
    have later : DecRef.CountAt middle block Offset.zero rc ∧
        middle.validAccess .int32 block 0 .writable = true := by
      obtain ⟨_, -, stored | ⟨-, rfl⟩⟩ := increment
      · exact ⟨count.of_store_ne (Ne.symm different) stored,
          (Memory.State.validAccess_store stored .int32 block 0 .writable).trans writable⟩
      · exact ⟨count, writable⟩
    obtain ⟨finalMemory, release, -⟩ :=
      DecRefRuntimeLayer.exists_release_of_decRef later.1 later.2 kept
    exact ⟨finalMemory, _, text, middle, rfl, message, .inr ⟨other, rfl, increment⟩,
      .inr ⟨block, rfl, release⟩⟩

/-! The contract row of `lean_panic_fn_borrowed`: the entry `panicEntry`, which has a call by
`panic_exists`, for `panicCore`. -/
attribute [contract_row "lean_panic_fn_borrowed" panic_exists panicCore] panicEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
