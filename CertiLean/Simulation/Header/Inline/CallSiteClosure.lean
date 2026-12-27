/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.CallSiteFrom
public import CertiLean.Simulation.Concrete.Layers.Closure

/-!
# The call of `lean_alloc_closure` at a call site, from a set of states

`lean_alloc_closure(function, arity, numFixed)` (`lean.h:985`) returns the fresh pointer
`.pointer memory.nextBlock Offset.zero`, a value of the memory it is called from
(`ClosureRuntimeLayer.Call.allocation`), so a call-site premise that holds for every memory with
one fixed result (`CallsReturn.external`) cannot state it. `CallsReturnFrom.external`
(`Runtime.Header.Inline.CallSiteFrom`) takes the result per state; this module gives its
instance for the allocation.

* `allocation_externalCall`: the call premise of `CallsReturnFrom.external` for the allocation,
  from every state of a set; it is the call of `CallsReturnOwned` by
  `CallsReturnOwned.externalPreserving`.
* `CallsReturnFrom.allocation`: at every runtime that includes the closure layer
  (`ClosureRuntimeLayer.Includes`), the call `result = lean_alloc_closure(args)` of the external
  definition of `lean_alloc_closure`, followed by the statements `pending`, returns `w` from every
  state of `S` at which `args` evaluate to some function value, the arity and the fixed count, when
  for every memory of the allocation (`closureAllocationMemory`) the state with the fresh pointer in
  `result` is a state of `S'`, from which the pending statements return `w`. The allocation
  succeeds from every memory (`exists_closureAllocationMemory`) and preserves its blocks
  (`closureAllocationMemory_preservesExistingBlocks`).
-/

@[expose] public section

namespace CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

/-- **The call of `lean_alloc_closure`, from a set of states.** At every runtime `runtime` that
includes the closure layer, with `0 < arity`, `numFixed < arity` and `arity < UInt32.size`: when
from every state `(memory, var, temps)` of `S` the arguments `args` evaluate at `argumentTypes` to
`[code, arity, numFixed]` for some `code` (the arity and the fixed count as
`constructorNaturalValue`), and for every memory `callMemory` of the allocation
`closureAllocationMemory memory code arity numFixed` the state of `callMemory`, `var` and `temps`
with the fresh pointer in `result` (`setOptionalTemp`) is a state of `S'`, then from every state of
`S` the arguments evaluate and the external call of `lean_alloc_closure` returns, in a memory that
preserves every block of the calling memory (`closureAllocationMemory_preservesExistingBlocks`), a
state of `S'` (the call premise of `CallsReturnFrom.external`; the allocation succeeds from every
memory, `exists_closureAllocationMemory`). -/
theorem allocation_externalCall {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {result : Option Clight.Ident}
    {argumentTypes : List Clight.CType} {args : List Clight.Expr}
    {S S' : Memory.State →
      (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
        TempEnvironment (clightModel program runtime) → Prop}
    {arity numFixed : Nat}
    (includes : Concrete.Runtime.ClosureRuntimeLayer.Includes runtime)
    (arityPositive : 0 < arity) (numFixedFit : numFixed < arity)
    (arityFit : arity < UInt32.size)
    (hargs : ∀ memory var temps, S memory var temps → ∃ code : Concrete.Value,
      evalArgs? (clightModel program runtime) var temps memory args argumentTypes =
          some [code, Concrete.Runtime.constructorNaturalValue arity,
            Concrete.Runtime.constructorNaturalValue numFixed] ∧
        ∀ callMemory,
          Concrete.Runtime.closureAllocationMemory memory code arity numFixed = some callMemory →
            S' callMemory var
              (setOptionalTemp result (.pointer memory.nextBlock Concrete.Offset.zero) temps)) :
    ∀ memory var temps, S memory var temps → ∃ vs,
      evalArgs? (clightModel program runtime) var temps memory args argumentTypes = some vs ∧
      ∃ trace callMemory v, memory.PreservesExistingBlocks callMemory ∧
        (clightModel program runtime).externalCall
            (Concrete.Runtime.ClosureRuntimeLayer.allocationExternal LP64ClightContext.context)
            vs memory trace v callMemory ∧
          S' callMemory var (setOptionalTemp result v temps) := by
  intro memory var temps hS
  obtain ⟨code, evaluated, next⟩ := hargs memory var temps hS
  obtain ⟨callMemory, transition⟩ :=
    Concrete.Runtime.exists_closureAllocationMemory memory code arity numFixed
  exact ⟨_, evaluated, runtime.emptyTrace, callMemory, _,
    Concrete.Runtime.closureAllocationMemory_preservesExistingBlocks transition,
    includes.allocation arityPositive numFixedFit arityFit transition,
    next callMemory transition⟩

/-- **The call of `lean_alloc_closure` from a set of states.** Let `runtime` include the closure
layer and `identifier` name the external definition of `lean_alloc_closure` (`ExternalTarget`) at
the types `argumentTypes`, `resultType` and `convention`, with `0 < arity`, `numFixed < arity` and
`arity < UInt32.size`. When from every state `(memory, var, temps)` of `S` the arguments `args`
evaluate at `argumentTypes` to `[code, arity, numFixed]` for some `code` (the arity and the fixed
count as `constructorNaturalValue`), and for every memory `callMemory` of the allocation
`closureAllocationMemory memory code arity numFixed` the state of `callMemory`, `var` and `temps`
with the fresh pointer `.pointer memory.nextBlock Offset.zero` in `result` (`setOptionalTemp`) is
a state of `S'`, from which the pending statements return `w`, then the call followed by
`pending` returns `w` from every state of `S` (`CallsReturnFrom.external`, with the call of
`ClosureRuntimeLayer.Includes.allocation` from each memory, `allocation_externalCall`). -/
theorem CallsReturnFrom.allocation {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)} {result : Option Clight.Ident}
    {identifier : Clight.Ident} {argumentTypes : List Clight.CType} {resultType : Clight.CType}
    {convention : Clight.CallingConvention} {args : List Clight.Expr}
    {pending : List Clight.Statement}
    {S S' : Memory.State →
      (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
        TempEnvironment (clightModel program runtime) → Prop}
    {w : (clightModel program runtime).Value} {arity numFixed : Nat}
    (includes : Concrete.Runtime.ClosureRuntimeLayer.Includes runtime)
    (target : ExternalTarget program function identifier
      (Concrete.Runtime.ClosureRuntimeLayer.allocationExternal LP64ClightContext.context)
      argumentTypes resultType convention)
    (arityPositive : 0 < arity) (numFixedFit : numFixed < arity)
    (arityFit : arity < UInt32.size)
    (hargs : ∀ memory var temps, S memory var temps → ∃ code : Concrete.Value,
      evalArgs? (clightModel program runtime) var temps memory args argumentTypes =
          some [code, Concrete.Runtime.constructorNaturalValue arity,
            Concrete.Runtime.constructorNaturalValue numFixed] ∧
        ∀ callMemory,
          Concrete.Runtime.closureAllocationMemory memory code arity numFixed = some callMemory →
            S' callMemory var
              (setOptionalTemp result (.pointer memory.nextBlock Concrete.Offset.zero) temps))
    (hrest : CallsReturnFrom program runtime function locals .skip pending S' w) :
    CallsReturnFrom program runtime function locals
      (.call result (.variable identifier (.function argumentTypes resultType convention)) args)
      pending S w :=
  .external target (allocation_externalCall includes arityPositive numFixedFit arityFit hargs)
    hrest

end CertiLean.Runtime.Header.Inline
