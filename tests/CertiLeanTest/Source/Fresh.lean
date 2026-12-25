/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Claim.Fresh
import CertiLean.Source.ClaimExternal
import CertiLean.Simulation.Dispatcher
import CertiLean.Tactic.Axioms

/-!
# Fresh heap results: the total correctness route and the string layout

Uses of `CertiLean/Simulation/Claim/Fresh.lean`:

* for every layout `M`, `MemRep.freshOutputs M` are outputs of the total correctness route
  `totalCorrect_of_externalCallsClosed_memory`: its premise `continuation` holds by `id`, so a
  run whose result is a fresh object gives total correctness with that result relation;
* for every string `text` that fits and every memory, the literal memory of
  `exists_literalStringArgumentMemory` and the model `stringAllocationMemory` of
  `lean_mk_string_unchecked` on it give a fresh string `text`, and after the release of its block
  by `Memory.State.mallocFree` the same pointer is not a fresh result
  (`stringAllocationMemory_mallocFree`);
* the instance `"hi"` from `Memory.empty`;
* NON-VACUITY of `StringModelRuntimeLayer.fresh_of_externalCall`: the interface without external
  calls (`Runtime.Interface.empty`) has no `lean_mk_string_unchecked` call, and from
  `Memory.empty` the literal `"hi"` gives a call of `lean_mk_string_unchecked` in
  `StringModelRuntimeLayer.extend Runtime.Interface.empty`, whose result is a fresh string.

No goal of the toolchain corpus is proved here: the string runtime layer on the routes constrains
a string call only by `ObjectAllocationMemory` (see the module documentation of `Fresh.lean`).
-/

namespace CertiLeanTest.Source.Fresh

open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Claim

/-- For every layout `M`, the outputs `MemRep.freshOutputs M` are those of the total correctness route
`totalCorrect_of_externalCallsClosed_memory`, with its premise `continuation` by `id`. -/
example {A B : Type} {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {S : Clight.Function → Prop} {E : Clight.ExternalFunction → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program runtime) E)
    {function : Clight.Function} (hfunction : S function)
    {I : Inputs A (ClightCall program runtime)}
    (stop : ∀ a x, I.Rep a x → I.Rep a { x with continuation := .stop })
    (M : MemRep B) {f : A → B}
    (h : ReturnsCorrectly (clightMemoryRun program runtime function) I
      (M.freshOutputs program runtime) f) :
    TotalCorrect (clightMemorySystem program runtime function) (I.atCalls stop)
      (M.freshOutputs program runtime) f :=
  totalCorrect_of_externalCallsClosed_memory closed functional hfunction stop
    (fun _ _ _ fresh => fresh) h

/-- For every string `text` that fits and every memory, a literal memory and the memory after
`stringAllocationMemory` on it hold a fresh string `text` at the next block of the literal
memory, and after `Memory.State.mallocFree` of that block the pointer is not a fresh result. -/
example (memory : Memory.State) (text : String)
    (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :
    ∃ literal finalMemory,
      stringRep.Fresh literal finalMemory text (.pointer literal.nextBlock Offset.zero) ∧
      ∀ released, finalMemory.mallocFree literal.nextBlock = some released →
        ¬ stringRep.Fresh literal released text (.pointer literal.nextBlock Offset.zero) := by
  obtain ⟨literal, argumentMemory, -⟩ := exists_literalStringArgumentMemory memory text
  obtain ⟨block, finalMemory, -, allocated, fresh⟩ :=
    stringAllocationMemory_fresh argumentMemory fits
  exact ⟨literal, finalMemory, fresh, fun _ free =>
    stringAllocationMemory_mallocFree allocated free⟩

/-- The instance `"hi"` from `Memory.empty`. -/
example : ∃ literal finalMemory,
    stringRep.Fresh literal finalMemory "hi" (.pointer literal.nextBlock Offset.zero) :=
  exists_stringFresh Memory.empty "hi" (by decide)

/-- The interface without external calls has no `lean_mk_string_unchecked` call. -/
example : StringRuntimeLayer.Layer Runtime.Interface.empty := ⟨fun _ call => call⟩

/-- From `Memory.empty`, the literal `"hi"` gives a call of `lean_mk_string_unchecked` in the string
model layer over `Runtime.Interface.empty` (both premises of
`StringModelRuntimeLayer.fresh_of_externalCall` hold), and its result is a fresh string. -/
example : ∃ literal finalMemory block,
    (StringModelRuntimeLayer.extend Runtime.Interface.empty).externalCall
      (LiteralCallExecution.stringExternal LP64ClightContext.context)
      [.pointer block Offset.zero, .long (UInt64.ofNat 2), .long (UInt64.ofNat 2)] literal ()
      (.pointer literal.nextBlock Offset.zero) finalMemory ∧
    ∃ text, stringRep.Fresh literal finalMemory text (.pointer literal.nextBlock Offset.zero) := by
  obtain ⟨literal, argumentMemory, -⟩ := exists_literalStringArgumentMemory Memory.empty "hi"
  obtain ⟨block, finalMemory, pointer_eq, allocated, -⟩ :=
    stringAllocationMemory_fresh argumentMemory (by decide)
  rw [pointer_eq] at argumentMemory
  have call : (StringModelRuntimeLayer.extend Runtime.Interface.empty).externalCall
      (LiteralCallExecution.stringExternal LP64ClightContext.context)
      [.pointer block Offset.zero, .long (UInt64.ofNat 2), .long (UInt64.ofNat 2)] literal ()
      (.pointer literal.nextBlock Offset.zero) finalMemory :=
    Or.inr (.string argumentMemory ⟨rfl, rfl⟩ allocated)
  exact ⟨literal, finalMemory, block, call,
    StringModelRuntimeLayer.fresh_of_externalCall ⟨fun _ call => call⟩ call⟩

/-- info: #assert_axioms: checked 16, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms MemRep.Fresh MemRep.Fresh.readable MemRep.Fresh.not_free
  MemRep.Fresh.not_mallocFree MemRep.freshOutputs stringRep stringAllocationMemory_fresh
  stringAllocationMemory_sizeWord stringAllocationMemory_mallocFree
  exists_literalStringArgumentMemory exists_stringFresh StringModelRuntimeLayer.Call
  StringModelRuntimeLayer.Call.string StringModelRuntimeLayer.extend
  StringModelRuntimeLayer.Call.stringLayer StringModelRuntimeLayer.fresh_of_externalCall

end CertiLeanTest.Source.Fresh
