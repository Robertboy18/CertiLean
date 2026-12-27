/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Nat.Arith
public import CertiLean.Contract.Rows.Nat.Add
public import CertiLean.Contract.Rows.Nat.Sub

/-!
# The Clight bodies of `lean_nat_add` and `lean_nat_sub` on the fast path of `NatArith.Inline`

`Contract.NatArith.Inline runtime op x y memory result finalMemory` is the meaning of the inline
function of `op` (lean.h:1731-1749 for `add` and `sub`): its fast path on two tagged words
(`NatArith.fastPath`), with the memory unchanged, or the call of its runtime function. This module
runs the Clight1 bodies on the first branch:

* `computes_natAdd_inline_fast`: on every pair of values on which the fast path of
  `NatArith.add` is taken with the result `result`, the Clight1 `lean_nat_add`
  (`NatAddClight.clight1NatAddFunction`) has an execution returning `result`
  (`NatAdd.computes_natAdd_small`, through `NatArith.fastPath_some`);
* `computes_natSub_inline_fast`: the same for `NatArith.sub` and the Clight1 `lean_nat_sub`
  (`NatSubClight.clight1NatSubFunction`, `NatSub.computes_natSub_small`).

The premises are those of `computes_natAdd_small` and `computes_natSub_small`: the call targets
of the functions the bodies call, at every runtime that includes the adapted `lean_is_scalar`. The
second branch of `Inline`, the call of the runtime function under its contract, is not run here.

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every
continuation, some finite execution returns the stated value to `continuation.callContinuation`
in that final memory. Nothing is said about the other executions.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.NatArithFast

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

/-- `usizeToNat initIds literalIds` is the Clight1 `lean_usize_to_nat` of LP64. -/
local notation "usizeToNat" => Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- **`lean_nat_add` on the fast path of `NatArith.Inline`.** Under the premises of
`NatAdd.computes_natAdd_small`, on two words with their low bit set on which the fast path of
`NatArith.add` returns `result` (the first branch of `NatArith.Inline`, whose final memory is the
initial one), the Clight1 `lean_nat_add` has an execution returning `result`. -/
theorem computes_natAdd_inline_fast {ids : NatAddClight.Identifiers}
    {headerIds : InlineHeaderClight.Identifiers}
    (initIds : InitializationHeaderClight.Identifiers)
    {literalIds : LiteralInlineClight.Identifiers}
    (first_ne_second : ids.first ≠ ids.second)
    (unbox_ne : ids.firstUnboxTemporary ≠ ids.secondUnboxTemporary)
    (parameter_ne_first : literalIds.parameter ≠ literalIds.firstCallTemporary)
    (parameter_ne_second : literalIds.parameter ≠ literalIds.secondCallTemporary)
    (isScalarTarget : ExternalTarget program
      (NatAddClight.clight1NatAddFunction (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (unboxCall : Unbox.UnboxCall program runtime
      (NatAddClight.clight1NatAddFunction (objectPointer headerIds) ids) ids.unbox
      (objectPointer headerIds))
    (usizeTarget : CallTarget program
      (NatAddClight.clight1NatAddFunction (objectPointer headerIds) ids)
      ids.usizeToNat (usizeToNat initIds literalIds))
    (boxTarget : CallTarget program (usizeToNat initIds literalIds) initIds.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context initIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {x y result : Value}
    {memory finalMemory : Memory.State}
    (fast : ∃ wx wy w, x = .long wx ∧ y = .long wy ∧ wx % 2 = 1 ∧ wy % 2 = 1 ∧
      Contract.NatArith.add.fastPath wx wy = some w ∧ result = .long w ∧
        finalMemory = memory) :
    Computes program runtime (NatAddClight.clight1NatAddFunction (objectPointer headerIds) ids)
      [x, y] result := by
  obtain ⟨wx, wy, w, rfl, rfl, oddX, oddY, taken, rfl, -⟩ := fast
  obtain ⟨a, b, -, -, rfl, rfl, small, rfl⟩ := Contract.NatArith.fastPath_some oddX oddY taken
  exact NatAdd.computes_natAdd_small initIds first_ne_second unbox_ne parameter_ne_first
    parameter_ne_second isScalarTarget unboxCall usizeTarget boxTarget boxPointer isScalar small

/-- **`lean_nat_sub` on the fast path of `NatArith.Inline`.** Under the premises of
`NatSub.computes_natSub_small`, on two words with their low bit set on which the fast path of
`NatArith.sub` returns `result` (the first branch of `NatArith.Inline`, whose final memory is the
initial one), the Clight1 `lean_nat_sub` has an execution returning `result`. -/
theorem computes_natSub_inline_fast {ids : NatSubClight.Identifiers}
    {headerIds : InlineHeaderClight.Identifiers}
    (boxIds : InitializationHeaderClight.Identifiers)
    (distinct : [ids.first, ids.second, ids.firstValue, ids.secondValue].Nodup)
    (isScalarTarget : ExternalTarget program
      (NatSubClight.clight1NatSubFunction (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (unboxCall : Unbox.UnboxCall program runtime
      (NatSubClight.clight1NatSubFunction (objectPointer headerIds) ids) ids.unbox
      (objectPointer headerIds))
    (boxTarget : CallTarget program
      (NatSubClight.clight1NatSubFunction (objectPointer headerIds) ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {x y result : Value}
    {memory finalMemory : Memory.State}
    (fast : ∃ wx wy w, x = .long wx ∧ y = .long wy ∧ wx % 2 = 1 ∧ wy % 2 = 1 ∧
      Contract.NatArith.sub.fastPath wx wy = some w ∧ result = .long w ∧
        finalMemory = memory) :
    Computes program runtime (NatSubClight.clight1NatSubFunction (objectPointer headerIds) ids)
      [x, y] result := by
  obtain ⟨wx, wy, w, rfl, rfl, oddX, oddY, taken, rfl, -⟩ := fast
  obtain ⟨a, b, fa, fb, rfl, rfl, -, rfl⟩ := Contract.NatArith.fastPath_some oddX oddY taken
  exact NatSub.computes_natSub_small boxIds distinct isScalarTarget unboxCall boxTarget
    boxPointer isScalar fa fb

end CertiLean.Tactic.Header.NatArithFast
