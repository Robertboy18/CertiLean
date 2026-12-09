/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.PairWith.ClosureRun
import LeanCodegen.EndToEnd.PairWith.PapLet
import LeanCodegen.Simulation.Concrete.Layers.ClosureApplication

/-!
# `lean_apply_1` on the closure of `pairWith`

`applyTo f y` applies the closure `f = pap pair x` that `pairWith` builds with
`lean_apply_1(f, y)`, which calls `pair`'s C function back. This module runs that call as an
external call of the runtime `applyDispatcher`, the dispatcher of the closed theorems extended with
the rule of `ClosureApplicationRuntimeLayer` over it:

* `applyDispatcher`: `ClosureApplicationRuntimeLayer.extend checked (dispatcher checked)`; it keeps
  every call of `dispatcher checked` (the left side of its `externalUnion`) and includes
  the closure layer (`closureRuntimeIncludes_applyDispatcher`).
* `pairDefinition`, `pairLowered`, `pairFunction_mem`, `pairLowered_functionType`: the C
  definition the emitter produces for `pair`, its Clight lowering, the membership of the lowered
  function in `checked` under `pairIdentifier` (`Program.Certificate.function_mem`), and
  its type, the callee type of a closure of arity 2 (`calleeFunctionType 2`).
* `pair_symbol`, `pair_findFunction`, `pairCode_pair`: `pairIdentifier` has a global block, the
  pointer with offset zero to it resolves to `pairLowered.function` in every runtime, and
  `pairCode` sends `pair` to that pointer.
* `closure_applyOne`: for a tagged natural `x`, the closure's construction runs in
  `applyDispatcher`, and for every silent run of `pairLowered.function` in
  `clightModel checked (dispatcher checked)` on the fixed argument and the applied one, from the
  memory after the construction to a returning state that keeps the closure block, `lean_apply_1`
  on the closure and the argument is an external call of `applyDispatcher` with the empty trace
  that returns the callee's result.

The run of `pair`'s function and the Clight steps of `applyTo` and `pairWith` around the call are
not part of this module.
-/

namespace LeanCodegen.EndToEnd.PairWith

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC

/--
The runtime of `pairWith`'s closure application: `dispatcher checked` extended with the rule of
`lean_apply_1` (`ClosureApplicationRuntimeLayer.Call`) whose callee runs in
`clightModel checked (dispatcher checked)`.
-/
noncomputable def applyDispatcher : Runtime.Interface :=
  ClosureApplicationRuntimeLayer.extend checked (dispatcher checked)

/-- Every closure rule (`lean_alloc_closure`, `lean_closure_set`) is a call of `applyDispatcher`. -/
theorem closureRuntimeIncludes_applyDispatcher :
    ClosureRuntimeLayer.Includes applyDispatcher :=
  (closureRuntimeIncludes_dispatcher checked).lift
    (ClosureApplicationRuntimeLayer.Call checked (dispatcher checked))

/-- The C definition the emitter produces for `pair`. -/
def pairDefinition : Surface.FunctionDefinition :=
  (okValue
      (Direct.emitFunctionDefinition (resolved.context runtime) internalPairDeclaration)
      (by decide +kernel)).get
    (by decide +kernel)

/-- The emitter produces `pairDefinition` for `pair`. -/
theorem pairDefinition_eq :
    Direct.emitFunctionDefinition (resolved.context runtime) internalPairDeclaration =
      .ok (some pairDefinition) := by
  rw [eq_okValue
    (Direct.emitFunctionDefinition (resolved.context runtime) internalPairDeclaration)
    (by decide +kernel)]
  simp [pairDefinition]

/-- The C name of `pairDefinition` is the one `pairWith`'s partial application refers to. -/
private theorem pairDefinition_name : pairDefinition.name = pairInfo.cName := by
  kernel_rfl

/-- The checked Clight lowering of `pairDefinition`. -/
def pairLowered : ToClight.LoweredFunction :=
  okValue (ToClight.lowerFunction clightContext pairDefinition {}) (by decide +kernel)

/-- The lowering of `pairDefinition` gives `pairLowered.function` at every input string table. -/
theorem pairLowering_function :
    (fun stringTable =>
        (ToClight.lowerFunction clightContext pairDefinition stringTable).map
          ToClight.LoweredFunction.function) =
      fun _ => .ok pairLowered.function := by
  kernel_rfl

/-- The assembled program defines `pairIdentifier` as `pairLowered.function`. -/
theorem pairFunction_mem :
    (pairIdentifier, .function (.internal pairLowered.function)) ∈
      checked.input.definitions := by
  rw [checked_input]
  exact programCertificate.function_mem (declaration := internalPairDeclaration)
    (List.mem_cons_self ..) pairDefinition_eq
    (by rw [pairDefinition_name]; exact pairSource.identifierResolution)
    pairLowering_function

/-- The type of `pairLowered.function` is `calleeFunctionType 2`: two object pointers to an
object pointer. -/
theorem pairLowered_functionType :
    ClightSemantics.functionType pairLowered.function =
      ClosureApplicationRuntimeLayer.calleeFunctionType 2 := by
  kernel_rfl

/-- The definitions of `checked` have pairwise distinct names. -/
private theorem checked_definitionNamesNodup :
    (checked.input.definitions.map Prod.fst).Nodup := by
  rw [checked_input]
  exact programCertificate.definitionNamesNodup

/-- `pairIdentifier` has a global block in the Clight model of `checked` over every runtime. -/
theorem pair_symbol (runtime : Runtime.Interface) :
    ∃ functionBlock,
      (clightModel checked runtime).findSymbol pairIdentifier = some functionBlock := by
  obtain ⟨functionBlock, symbol, _⟩ :=
    Global.ofDefinitions_member_resolution checked.input.publicNames checked.input.definitions
      checked_definitionNamesNodup pairIdentifier _ pairFunction_mem
  exact ⟨functionBlock, symbol⟩

/--
The pointer with offset zero to the global block of `pairIdentifier` resolves to the internal
function `pairLowered.function`, in the Clight model of `checked` over every runtime.
-/
theorem pair_findFunction {runtime : Runtime.Interface} {functionBlock : Block}
    (symbol : (clightModel checked runtime).findSymbol pairIdentifier = some functionBlock) :
    (clightModel checked runtime).findFunction (.pointer functionBlock Offset.zero) =
      some (.internal pairLowered.function) := by
  obtain ⟨resolvedBlock, resolvedSymbol, definition⟩ :=
    Global.ofDefinitions_member_resolution checked.input.publicNames checked.input.definitions
      checked_definitionNamesNodup pairIdentifier _ pairFunction_mem
  have block_eq : resolvedBlock = functionBlock :=
    Option.some.inj (resolvedSymbol.symm.trans symbol)
  subst block_eq
  have definition' :
      (Global.ofProgram checked.input).findDefinition resolvedBlock =
        some (.function (.internal pairLowered.function)) := definition
  show (Global.ofProgram checked.input).findFunction (.pointer resolvedBlock Offset.zero) = _
  simp [Global.Environment.findFunction, Global.Environment.findFunctionPointer, definition']

/-- `pairCode interface` sends `pair` to the pointer with offset zero to the global block of
`pairIdentifier`. -/
theorem pairCode_pair {interface : Runtime.Interface} {functionBlock : Block}
    (symbol : (clightModel checked interface).findSymbol pairIdentifier = some functionBlock) :
    pairCode interface ``pair = .pointer functionBlock Offset.zero := by
  simp only [pairCode, ↓reduceIte, symbol]

/--
`lean_apply_1` on the closure `pap pair x` of `pairWith`, for `x = .tagged payload` below the
small-natural bound, every memory `memory` and every argument `argument`, in `applyDispatcher`
with the code map `pairCode applyDispatcher`: `lean_alloc_closure(pairCode applyDispatcher pair,
2, 1)` returns the fresh block `memory.nextBlock` and `lean_closure_set(p, 0, taggedWord payload)`
stores `x` (both external calls with the empty trace), and for every run of `pairLowered.function`
in `clightModel checked (dispatcher checked)` on `[taggedWord payload, argument]` from its calling
state under the stop continuation in the memory after the setter, with only empty traces, to the
returning state with `result` in a memory `returnMemory` that agrees with that memory on the
closure block, `lean_apply_1(p, argument)` is an external call of `applyDispatcher` from the
memory after the setter with the empty trace that returns `result`.
-/
theorem closure_applyOne (memory : Memory.State) {payload : Nat}
    (fits : payload < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64)
    (argument : Value) :
    ∃ allocatedMemory finalMemory : Memory.State,
      applyDispatcher.externalCall
          (ClosureRuntimeLayer.allocationExternal LP64ClightContext.context)
          [pairCode applyDispatcher ``pair, constructorNaturalValue 2, constructorNaturalValue 1]
          memory applyDispatcher.emptyTrace (.pointer memory.nextBlock Offset.zero)
          allocatedMemory ∧
        ClosureRuntimeLayer.SetterCalls applyDispatcher memory.nextBlock 0
          [.long (taggedWord payload)] allocatedMemory finalMemory ∧
        ∀ {calleeTraces : List (clightModel checked (dispatcher checked)).Trace}
          {result : Value} {returnMemory : Memory.State},
          ClightSemantics.Steps (clightModel checked (dispatcher checked))
              (ClightSemantics.FunctionEntry1 (clightModel checked (dispatcher checked))
                (allocator checked (dispatcher checked)))
              (.calling (.internal pairLowered.function) [.long (taggedWord payload), argument]
                .stop finalMemory)
              calleeTraces (.returning result .stop returnMemory) →
            (∀ calleeTrace ∈ calleeTraces, calleeTrace = (dispatcher checked).emptyTrace) →
            finalMemory.AgreesAt returnMemory memory.nextBlock →
            ∃ exitMemory,
              applyDispatcher.externalCall
                (ClosureApplicationRuntimeLayer.applyOneExternal LP64ClightContext.context)
                [.pointer memory.nextBlock Offset.zero, argument] finalMemory
                applyDispatcher.emptyTrace result exitMemory := by
  obtain ⟨functionBlock, symbol⟩ := pair_symbol applyDispatcher
  obtain ⟨allocatedMemory, finalMemory, -, -, allocation, setters, _, call, release⟩ :=
    closure_applyOneCall closureRuntimeIncludes_applyDispatcher (pairCode_pair symbol) memory
      fits argument
  refine ⟨allocatedMemory, finalMemory, allocation, setters, ?_⟩
  intro calleeTraces result returnMemory run silent agreement
  obtain ⟨exitMemory, freed⟩ := release returnMemory agreement
  have lookup :
      (clightModel checked (dispatcher checked)).findFunction (pairCode applyDispatcher ``pair) =
        some (.internal pairLowered.function) := by
    rw [pairCode_pair symbol]
    exact pair_findFunction symbol
  exact ⟨exitMemory,
    ClosureApplicationRuntimeLayer.exclusive_external rfl call lookup pairLowered_functionType run
      silent freed⟩

end LeanCodegen.EndToEnd.PairWith
