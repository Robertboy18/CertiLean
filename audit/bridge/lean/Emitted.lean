/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.EndToEnd.KeepOpt.Certificate
import LeanCodegen.EndToEnd.ToneOf.Certificate
import LeanCodegen.Simulation.Concrete.Layers.RefCount
import LeanCodegen.Tactic.Kernel

/-!
# Emitted programs for the Rocq re-check

The Clight program inputs of the `toneOf` and `keepOpt` end-to-end
certificates (`LeanCodegen/EndToEnd/ToneOf/Certificate.lean`,
`LeanCodegen/EndToEnd/KeepOpt/Certificate.lean`), as closed literals, and the
contract of the runtime function `lean_inc` that `keepOpt` calls.
`audit/bridge/run.sh` compiles this file outside the Lake build and exports
`toneOfInput`, `keepOptInput`, `incExternal`, `IncCall` and `IncIncludes` with
the step roots into one import universe (`rocq/ImportStep.v`);
`rocq/Emitted.v` and `rocq/KeepOpt.v` build the checked programs of these
inputs and state the S7 theorems of `rocq/Layout.v` at them.  Both programs
declare the external functions of the runtime header; `tone` and `toneOf`
call none of them, and `keepOpt` calls `lean_inc`.

* `toneOfInput`, `keepOptInput`: the inputs of `EndToEnd.ToneOf.checked` and
  `EndToEnd.KeepOpt.checked`, computed by the interpreter; the kernel checks
  `toneOfInput_eq`, `keepOptInput_eq` and `keepOptInput_checked`.
* `leanIncName`, `leanIncSignature`, `incExternal`: the name, the signature
  (a literal, `leanIncSignature_eq`) and the external function of
  `void lean_inc(lean_object *)`; `unaryExternal_lean_inc` states that
  `incExternal` is the external function of the reference-count rules at
  `lean_inc` (`RefCountRuntimeLayer.unaryExternal`).
* `incOne`, `IncOneMemory`: `RcModel.incRefN rc 1` and
  `RefCountRuntimeLayer.IncrementMemory memory block 1` without the `USize`
  amount (`incRefN_one`, `incrementMemory_one_iff`).
* `IncCall`: the rules `taggedInc` and `heapInc` of
  `RefCountRuntimeLayer.Call`, the two rules at `lean_inc`, without their
  external function and with `IncOneMemory`; `call_incExternal_iff` proves
  that `Call` at `incExternal` is `IncCall` with the empty trace.
* `IncIncludes runtime`: `runtime` has every call of `IncCall` at
  `incExternal` with its empty trace.  `incIncludes_of_includes` derives it
  from `RefCountRuntimeLayer.Includes`, and `incIncludes_extend` gives it at
  every `RefCountRuntimeLayer.extend base`.

The export takes `IncCall` and `IncIncludes` and not `Call` and `Includes`:
the constructors of `Call` name their external functions through
`LP64ClightContext.context` and `ToClight.externalFunction`, whose closure
holds Lean's UTF-8 string functions down to `Char.utf8Size` and
`UInt32.ofNatLT`; Rocq's kernel checks `UInt32.ofNatLT` only by comparing
`UInt32.size` with `2 ^ 32` in the unary `Nat` of the import, which does not
end (`audit/bridge/README.md`, "Nat and Int literals").  The `USize` amount
of `IncrementMemory` brings in `UInt32.toUSize`, `USize.ofNat32` and
`USize.size_eq`, which compare `2 ^ 32` with `4294967296` in the same way.
`IncCall`, `IncIncludes`, `incExternal` and `keepOptInput` keep both closures
out.
-/

namespace BridgeEmitted

open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.EmitC
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime

/-- The input of `EndToEnd.ToneOf.checked` as a literal. -/
kernel_eval toneOfInput : Clight.ProgramInput := EndToEnd.ToneOf.checked.input

/--
The input of `EndToEnd.KeepOpt.checked` as a literal (`keepOptInput_checked`), computed from
the computable forms of the LP64 helpers and the replacement header: the constants
`lp64Helpers` and `lp64InlineClosureHeader` of the certificate have no compiled code.
-/
kernel_eval keepOptInput : Clight.ProgramInput :=
  match Program.helperDefinitions EndToEnd.Config.lp64.context,
      EndToEnd.Config.lp64InlineClosure.header with
  | .ok helpers, .ok header =>
      Program.assembled helpers header EndToEnd.KeepOpt.clight.lowered EndToEnd.KeepOpt.strings
        EndToEnd.main
  | _, _ => { compositeTypes := [], definitions := [], publicNames := [], main := EndToEnd.main }

/-- `keepOptInput` is the input of `EndToEnd.KeepOpt.checked`. -/
theorem keepOptInput_checked : EndToEnd.KeepOpt.checked.input = keepOptInput := by
  rw [← keepOptInput_eq, EndToEnd.lp64Helpers_eq, EndToEnd.lp64InlineClosureHeader_eq]
  rfl

/-- The name of the runtime function `lean_inc`. -/
def leanIncName : String := "lean_inc"

/-- The signature of `void lean_inc(lean_object *)` as a literal. -/
kernel_eval leanIncSignature : Clight.Signature :=
  ToClight.externalSignature [RuntimeHeaderClight.objectPointerType LP64ClightContext.context]
    .void Clight.defaultCallingConvention

/-- The external function `void lean_inc(lean_object *)`. -/
noncomputable def incExternal : Clight.ExternalFunction := .external leanIncName leanIncSignature

/-- `incExternal` is the external function of the reference-count rules at `lean_inc`. -/
theorem unaryExternal_lean_inc :
    RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc" = incExternal := by
  rw [incExternal, ← leanIncSignature_eq]
  rfl

/--
`RcModel.incRefN rc 1` (`incRefN_one`), the count after `lean_inc_ref(o)` (`lean.h`): a
single-threaded count goes up by one, an unstuck thread-shared one (above `LEAN_RC_STICKY` read as
unsigned) down by one, and the others stay.
-/
def incOne (rc : Int32) : Int32 :=
  if LeanCodegen.Runtime.RcModel.isSt rc then rc + 1
  else if rc.toUInt32 > LeanCodegen.Runtime.RcModel.LEAN_RC_STICKY.toUInt32 then rc - 1
  else rc

/-- The count after an increment by one is `incOne`. -/
theorem incRefN_one (rc : Int32) : LeanCodegen.Runtime.RcModel.incRefN rc 1 = incOne rc := by
  have le : (1 : USize) ≤ LeanCodegen.Runtime.RcModel.LEAN_RC_INC_MAX := by
    rw [USize.le_iff_toNat_le, USize.toNat_one, LeanCodegen.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]
    decide
  have one : (1 : USize).toUInt32.toInt32 = 1 := by
    rw [USize.toUInt32, USize.toNat_one]
    rfl
  rw [LeanCodegen.Runtime.RcModel.incRefN_of_le le, one, incOne]

/--
`RefCountRuntimeLayer.IncrementMemory memory block 1 finalMemory` with the count `incOne`:
`incrementMemory_one_iff`.
-/
def IncOneMemory (memory : Memory.State) (block : Block) (finalMemory : Memory.State) : Prop :=
  ∃ rc : Int32,
    DecRef.CountAt memory block Offset.zero rc ∧
      (memory.store .int32 block 0 (.int (incOne rc).toUInt32) = some finalMemory ∨
        (incOne rc = rc ∧ finalMemory = memory))

theorem incrementMemory_one_iff {memory : Memory.State} {block : Block}
    {finalMemory : Memory.State} :
    RefCountRuntimeLayer.IncrementMemory memory block 1 finalMemory ↔
      IncOneMemory memory block finalMemory := by
  simp only [RefCountRuntimeLayer.IncrementMemory, IncOneMemory, incRefN_one]

/--
The contract of `lean_inc` (`lean.h`): the rules `taggedInc` and `heapInc` of
`RefCountRuntimeLayer.Call` without their external function.  On a tagged scalar word (odd)
the call keeps the memory; on the object at `block` it is the increment by one,
`IncOneMemory memory block`.  The result is undefined (`void`).
-/
inductive IncCall : List Value → Memory.State → Value → Memory.State → Prop
  | tagged {memory : Memory.State} {word : UInt64} (odd : word % 2 = 1) :
      IncCall [.long word] memory .undefined memory
  | heap {memory finalMemory : Memory.State} {block : Block}
      (increment : IncOneMemory memory block finalMemory) :
      IncCall [.pointer block Offset.zero] memory .undefined finalMemory

/-- The name of an external function of the form `.external name signature`. -/
private def externalName : Clight.ExternalFunction → String
  | .external name _ => name
  | _ => ""

/--
The reference-count rules at `incExternal` are the contract of `lean_inc` with the empty trace:
the other rules of `RefCountRuntimeLayer.Call` are at other external functions.
-/
theorem call_incExternal_iff {base : Runtime.Interface} {arguments : List Value}
    {memory : Memory.State} {trace : base.Trace} {result : Value} {finalMemory : Memory.State} :
    RefCountRuntimeLayer.Call base incExternal arguments memory trace result finalMemory ↔
      trace = base.emptyTrace ∧ IncCall arguments memory result finalMemory := by
  constructor
  · suffices ∀ {external}, RefCountRuntimeLayer.Call base external arguments memory trace result
        finalMemory → externalName external = leanIncName →
          trace = base.emptyTrace ∧ IncCall arguments memory result finalMemory from
      fun call => this call rfl
    intro external call named
    cases call with
    | taggedInc odd => exact ⟨rfl, .tagged odd⟩
    | heapInc _ increment => exact ⟨rfl, .heap (incrementMemory_one_iff.mp increment)⟩
    | taggedIncN => exact absurd named (by decide +kernel)
    | heapIncN external_eq =>
        rcases external_eq with rfl | rfl <;> exact absurd named (by decide +kernel)
    | decRefCold => exact absurd named (by decide +kernel)
    | taggedDel => exact absurd named (by decide +kernel)
    | heapDel => exact absurd named (by decide +kernel)
    | taggedDec => exact absurd named (by decide +kernel)
    | heapDec external_eq =>
        rcases external_eq with rfl | rfl <;> exact absurd named (by decide +kernel)
  · rintro ⟨rfl, call⟩
    rw [← unaryExternal_lean_inc]
    cases call with
    | tagged odd => exact .taggedInc odd
    | heap increment => exact .heapInc (.inl rfl) (incrementMemory_one_iff.mpr increment)

/--
`runtime` has every call of the contract of `lean_inc` at `incExternal`, with its empty trace:
`RefCountRuntimeLayer.Includes` at `lean_inc` (`incIncludes_of_includes`).
-/
def IncIncludes (runtime : Runtime.Interface) : Prop :=
  ∀ {arguments : List Value} {memory : Memory.State} {result : Value} {finalMemory : Memory.State},
    IncCall arguments memory result finalMemory →
      runtime.externalCall incExternal arguments memory runtime.emptyTrace result finalMemory

/-- A runtime that includes the reference-count rules has the calls of `lean_inc`. -/
theorem incIncludes_of_includes {runtime : Runtime.Interface}
    (includes : RefCountRuntimeLayer.Includes runtime) : IncIncludes runtime :=
  fun call => includes.call (call_incExternal_iff.mpr ⟨rfl, call⟩)

/-- Every runtime extended by the reference-count rules has the calls of `lean_inc`. -/
theorem incIncludes_extend (base : Runtime.Interface) :
    IncIncludes (RefCountRuntimeLayer.extend base) :=
  incIncludes_of_includes (RefCountRuntimeLayer.includes_extend base)

/-! ## The function at `toneOf`'s block

`rocq/Initial.v` (`tone_of_function_lean`) proves that the function that `toneOfInput` has at the
block of `toneOf`'s identifier is `.internal toneOfFunction`, and `toneOfFunction_eq` identifies
`toneOfFunction` with the lowering of `toneOf`.  The export takes `toneOfFunction` and not
`toneOfFunction_eq`: the closure of `EndToEnd.ToneOf.toneOfLowered` holds the code generator and
Lean's UTF-8 string functions down to `UInt32.ofNatLT` (`audit/bridge/README.md`, "G1 and G2").
-/

/-- The lowering `EndToEnd.ToneOf.toneOfLowered.function` of `toneOf` as a literal. -/
kernel_eval toneOfFunction : Clight.Function := EndToEnd.ToneOf.toneOfLowered.function

end BridgeEmitted
