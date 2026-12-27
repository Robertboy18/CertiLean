/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Unbox
public import CertiLean.Runtime.Header.Inline.CallSite
public import CertiLean.Runtime.Header.Inline.Nat.CompareDefinitions
public import CertiLean.Simulation.Contract

/-!
# The call of `lean_unbox` at either header

A Clight1 body of `lean.h` that calls `lean_unbox` (`size_t lean_unbox(lean_object *)`, lean.h:368)
calls the inline header's Clight1 body (`Clight1Header.unboxFunction`) in a program built with the
inline closure, and the external of the contract header in a program of the contract route, whose
call the contract `Contract.unboxEntry` admits. `UnboxCall` is either of the two at an identifier,
and its two theorems run the call of either: `UnboxCall.callsReturn` as a `CallsReturn` step of the
caller, and `UnboxCall.steps` as the steps of the callee from every caller frame. Both return
`w >>> 1` on every word `w` and leave the memory with its blocks.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Unbox

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- The global `identifier` that `function` calls at the type `size_t (pointer)`
(`NatCompareClight.unboxType pointer`) is `lean_unbox`: either the inline header's Clight1 body
over identifiers whose `lean_object *` is `pointer` (`internal`), or the external
`Contract.unboxEntry.external` of the contract header at a runtime that includes the contracts of
the registry at some ghost (`external`), so that every call on a word `w` returns `w >>> 1` with
the memory unchanged. -/
inductive UnboxCall (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (function : Clight.Function) (identifier : Clight.Ident) (pointer : Clight.CType) : Prop
  | internal {headerIds : InlineHeaderClight.Identifiers}
      (pointer_eq : InlineHeaderClight.objectPointerType headerIds = pointer)
      (target : CallTarget program function identifier (Clight1Header.unboxFunction headerIds))
  | external {ghost : MpzGhost}
      (target : ExternalTarget program function identifier Contract.unboxEntry.external [pointer]
        ScalarClight.uint64Type Clight.defaultCallingConvention)
      (contracts : ContractLayer.Includes runtime ghost)

/-- The global `lean_unbox` of `UnboxCall` is no parameter or local variable of its caller. -/
theorem UnboxCall.absent {function : Clight.Function} {identifier : Clight.Ident}
    {pointer : Clight.CType} (unbox : UnboxCall program runtime function identifier pointer) :
    identifier ∉ (function.parameters ++ function.variables).map Prod.fst := by
  cases unbox with
  | internal _ target => exact target.absent
  | external target _ => exact target.absent

/-- **The call of `lean_unbox` as a step of its caller.** When `identifier` is `lean_unbox`
(`UnboxCall`) and the arguments `args` evaluate to `[.long w]` in every memory, the call
`result = identifier(args)` at the type `size_t (pointer)`, followed by `pending`, returns `v`
when `skip` followed by `pending` returns `v` with `w >>> 1` in `result`. -/
theorem UnboxCall.callsReturn {function : Clight.Function} {identifier : Clight.Ident}
    {pointer : Clight.CType} (unbox : UnboxCall program runtime function identifier pointer)
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    {result : Clight.Ident} {args : List Clight.Expr} {pending : List Clight.Statement}
    {temps : TempEnvironment (clightModel program runtime)} {w : UInt64}
    {v : (clightModel program runtime).Value}
    (hargs : ∀ memory, evalArgs? (clightModel program runtime) var temps memory args [pointer] =
      some [.long w])
    (hrest : CallsReturn program runtime function var .skip pending
      (temps.set result (.long (w >>> 1))) v) :
    CallsReturn program runtime function var
      (.call (some result) (.variable identifier (NatCompareClight.unboxType pointer)) args)
      pending temps v := by
  cases unbox with
  | internal pointer_eq target =>
      subst pointer_eq
      exact .call target hargs (computes_unbox _ w) hrest
  | external target contracts =>
      exact .external target hargs
        (fun memory => ⟨_, memory, .refl memory,
          contracts.exact Contract.unboxEntry_mem_registry ⟨w, rfl, rfl, rfl⟩⟩) hrest

/-- **The call of `lean_unbox` from every caller frame.** When `identifier` is `lean_unbox`
(`UnboxCall`) and no local of `locals` is named `identifier`, in every memory `memory` the global
`identifier` at the type `size_t (pointer)` evaluates to a function value that finds a function of
that type, and, on every word `w`, the call of that function from every caller frame
`.call (some target) caller callerLocals callerTemps continuation` runs back to the caller, which
executes `skip` with `w >>> 1` in `target`, in a memory that preserves every block of `memory`. -/
theorem UnboxCall.steps {function : Clight.Function} {identifier : Clight.Ident}
    {pointer : Clight.CType} (unbox : UnboxCall program runtime function identifier pointer)
    {locals : LocalEnvironment (clightModel program runtime)} (absent : locals identifier = none)
    (w : UInt64) (memory : Memory.State) :
    ∃ value fundef,
      (∀ temps : TempEnvironment (clightModel program runtime),
        EvalExpr (clightModel program runtime) locals temps memory
          (.variable identifier (NatCompareClight.unboxType pointer)) value) ∧
      (clightModel program runtime).findFunction value = some fundef ∧
      fundefType fundef = .function [pointer] ScalarClight.uint64Type
        Clight.defaultCallingConvention ∧
      ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
        ∀ (caller : Clight.Function) (target : Clight.Ident)
          (callerLocals : LocalEnvironment (clightModel program runtime))
          (callerTemps : TempEnvironment (clightModel program runtime))
          (continuation : Continuation (clightModel program runtime)),
          ∃ traces, Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
            (.calling fundef [.long w]
              (.call (some target) caller callerLocals callerTemps continuation) memory)
            traces
            (.executing caller .skip continuation callerLocals
              (callerTemps.set target (.long (w >>> 1))) finalMemory) := by
  cases unbox with
  | internal pointer_eq target =>
      subst pointer_eq
      let resolved := (Laws.globalEnvironment program runtime memory).resolveFunctionMember
        target.namesNodup target.member locals absent
      obtain ⟨finalMemory, preservation, run⟩ :=
        (computes_unbox (program := program) (runtime := runtime) _ w).callReturn memory
      exact ⟨resolved.value, _, resolved.evaluation, resolved.findFunction, rfl, finalMemory,
        preservation, run⟩
  | external target contracts =>
      let resolved := (Laws.globalEnvironment program runtime memory).resolveFunctionMember
        target.namesNodup target.member locals absent
      exact ⟨resolved.value, _, resolved.evaluation, resolved.findFunction, rfl, memory,
        .refl memory, fun _ _ _ _ _ => ⟨_, .cons (.externalFunction
          (contracts.exact Contract.unboxEntry_mem_registry ⟨w, rfl, rfl, rfl⟩))
          (.cons .returnState (.refl _))⟩⟩

end CertiLean.Tactic.Header.Unbox
