/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Rows.Log2
import CertiLean.Tactic.Axioms
import CertiLean.Contract.Nat.Arith
import CertiLean.Simulation.Concrete.Body.Ground
import CertiLean.EndToEnd.Rows.NatArithLeaf
import CertiLeanTest.Header.NatArithRun
import CertiLean.Contract.Rows.Nat.Bitwise
import CertiLeanTest.Header.NatArithBig
import CertiLean.Contract.Rows.Nat.Compare

section

/-!
# Tests for `lean_uintN_log2`

* The theorems of `Runtime.Header.Inline.Loop` and `Simulation.Rows.Log2` depend on no axiom
  outside `propext`, `Classical.choice` and `Quot.sound`.
* `UIntType.computes_log2` at the parameter `1` and the variable `2` (so `distinct` holds), at
  `uint8_t`, `uint16_t`, `uint32_t` and `uint64_t` (`UIntType.Platform` is `True`) and at `size_t`
  when `System.Platform.numBits = 64`: the body `UIntHeaderClight.log2` on `a` has an execution
  returning `a.log2`.
* The body on `200` has an execution returning `7` at `uint8_t`, on `0` and `1` one returning `0` at
  `uint16_t`, and on `2 ^ 63` one returning `63` at `uint64_t`.

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Tactic.Header

#assert_axioms CertiLean.Runtime.Header.Inline.Runs.sound
  CertiLean.Runtime.Header.Inline.Runs.frame
  CertiLean.Runtime.Header.Inline.computes_of_runs
  CertiLean.Tactic.Header.UIntType.toNat_add_one
  CertiLean.Tactic.Header.UIntType.toNat_div_two
  CertiLean.Tactic.Header.UIntType.probe_ge
  CertiLean.Tactic.Header.UIntType.probe_add
  CertiLean.Tactic.Header.UIntType.probe_div
  CertiLean.Tactic.Header.UIntType.probe_zero
  CertiLean.Tactic.Header.UIntType.runs_log2Loop
  CertiLean.Tactic.Header.UIntType.computes_log2

namespace CertiLeanTest.Header.Log2

variable (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)

example (a : UInt8) :
    Computes program runtime (UIntHeaderClight.log2 .uint8 .one (.bit0 .one))
      [.int a.toUInt32] (.int a.log2.toUInt32) :=
  UIntType.computes_log2 .uint8 trivial (by decide) a

example (a : UInt16) :
    Computes program runtime (UIntHeaderClight.log2 .uint16 .one (.bit0 .one))
      [.int a.toUInt32] (.int a.log2.toUInt32) :=
  UIntType.computes_log2 .uint16 trivial (by decide) a

example (a : UInt32) :
    Computes program runtime (UIntHeaderClight.log2 .uint32 .one (.bit0 .one))
      [.int a] (.int a.log2) :=
  UIntType.computes_log2 .uint32 trivial (by decide) a

example (a : UInt64) :
    Computes program runtime (UIntHeaderClight.log2 .uint64 .one (.bit0 .one))
      [.long a] (.long a.log2) :=
  UIntType.computes_log2 .uint64 trivial (by decide) a

-- `size_t` on 64-bit targets: the body of `uint64_t`, on the `UInt64` of the word.
example (numBits : System.Platform.numBits = 64) (a : USize) :
    Computes program runtime (UIntHeaderClight.log2 .uint64 .one (.bit0 .one))
      [.long a.toUInt64] (.long a.log2.toUInt64) :=
  UIntType.computes_log2 .usize numBits (by decide) a

-- `log2 200 = 7`.
example : Computes program runtime (UIntHeaderClight.log2 .uint8 .one (.bit0 .one))
    [.int (200 : UInt8).toUInt32] (.int (7 : UInt8).toUInt32) := by
  have h : Computes program runtime (UIntHeaderClight.log2 .uint8 .one (.bit0 .one))
      [.int (200 : UInt8).toUInt32] (.int (UInt8.log2 200).toUInt32) :=
    UIntType.computes_log2 .uint8 trivial (by decide) 200
  rw [show UInt8.log2 200 = 7 by decide] at h
  exact h

-- `log2 0 = log2 1 = 0`.
example : Computes program runtime (UIntHeaderClight.log2 .uint16 .one (.bit0 .one))
    [.int (0 : UInt16).toUInt32] (.int (0 : UInt16).toUInt32) := by
  have h : Computes program runtime (UIntHeaderClight.log2 .uint16 .one (.bit0 .one))
      [.int (0 : UInt16).toUInt32] (.int (UInt16.log2 0).toUInt32) :=
    UIntType.computes_log2 .uint16 trivial (by decide) 0
  rw [show UInt16.log2 0 = 0 by decide] at h
  exact h

example : Computes program runtime (UIntHeaderClight.log2 .uint16 .one (.bit0 .one))
    [.int (1 : UInt16).toUInt32] (.int (0 : UInt16).toUInt32) := by
  have h : Computes program runtime (UIntHeaderClight.log2 .uint16 .one (.bit0 .one))
      [.int (1 : UInt16).toUInt32] (.int (UInt16.log2 1).toUInt32) :=
    UIntType.computes_log2 .uint16 trivial (by decide) 1
  rw [show UInt16.log2 1 = 0 by decide] at h
  exact h

-- `log2 (2 ^ 63) = 63`.
example : Computes program runtime (UIntHeaderClight.log2 .uint64 .one (.bit0 .one))
    [.long 9223372036854775808] (.long 63) := by
  have h : Computes program runtime (UIntHeaderClight.log2 .uint64 .one (.bit0 .one))
      [.long 9223372036854775808] (.long (UInt64.log2 9223372036854775808)) :=
    UIntType.computes_log2 .uint64 trivial (by decide) 9223372036854775808
  rw [show UInt64.log2 9223372036854775808 = 63 by decide] at h
  exact h

end CertiLeanTest.Header.Log2

end

section

/-!
# Tests for the `Nat` arithmetic of `lean.h` under its contracts (`Contract.NatArith`)

* Every declaration of `Contract.NatArith` depends on no axiom outside `propext`,
  `Classical.choice` and `Quot.sound`.
* The fast paths on concrete words: `3 + 5`, `5 - 3`, `3 - 5`, `6 * 7`, `7 / 0`, `7 % 0`,
  `12 &&& 10`, `12 ||| 10`, `12 ^^^ 10` and `12 >>> 2` return their tagged words; the sum of two
  `2 ^ 62` and the product of `2 ^ 62` and `2` call the runtime.
* The family theorem at one operation: `fastPath_tagged` at `div`.
* Non-vacuity: at the extension of every runtime by the contracts at `MpzGhost.ofExtent`, the
  inline `lean_nat_add` on the tagged `3` and `5` from every memory has an outcome that returns
  `8`, the inline `lean_nat_shiftr` on the tagged `12` and `2`, inside its guard, one that returns
  `3`, the inline `lean_nat_sub` on the big `2 ^ 63` and the tagged `0` one that returns `2 ^ 63`,
  a call of `lean_nat_big_sub`, and the inline `lean_nat_mod` on the same arguments one that
  retains the big argument, a call of `lean_nat_big_mod`.
* The guard of `lean_nat_big_shiftr` holds at concrete numbers.
* The link to the source steps: from the empty state, the source step `Nat.add [3, 5]` and the
  inline `lean_nat_add` on the tagged `3` and `5` return `8` (`NatArith.inline_of_prim`).
* Non-vacuity on the contract route: at the route ghost `MpzGhost.withWord` over the entry world
  of the blocks of a memory, the family admits every call of its domains whose effect is ready
  (`Family.withWord_admits`).
-/

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract

#assert_axioms prefix CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatArith

/-! ## The fast paths on concrete words -/

example : NatArith.add.fastPath (taggedWord 3) (taggedWord 5) = some (taggedWord 8) := by decide
example : NatArith.sub.fastPath (taggedWord 5) (taggedWord 3) = some (taggedWord 2) := by decide
example : NatArith.sub.fastPath (taggedWord 3) (taggedWord 5) = some (taggedWord 0) := by decide
example : NatArith.mul.fastPath (taggedWord 6) (taggedWord 7) = some (taggedWord 42) := by decide
example : NatArith.div.fastPath (taggedWord 7) (taggedWord 0) = some (taggedWord 0) := by decide
example : NatArith.mod.fastPath (taggedWord 7) (taggedWord 0) = some (taggedWord 7) := by decide
example : NatArith.land.fastPath (taggedWord 12) (taggedWord 10) = some (taggedWord 8) := by
  decide
example : NatArith.lor.fastPath (taggedWord 12) (taggedWord 10) = some (taggedWord 14) := by
  decide
example : NatArith.xor.fastPath (taggedWord 12) (taggedWord 10) = some (taggedWord 6) := by
  decide
example : NatArith.shiftRight.fastPath (taggedWord 12) (taggedWord 2) = some (taggedWord 3) := by
  decide
example : NatArith.add.fastPath (taggedWord (2 ^ 62)) (taggedWord (2 ^ 62)) = none := by decide
example : NatArith.mul.fastPath (taggedWord (2 ^ 62)) (taggedWord 2) = none := by decide

/-! ## The family theorem at one operation -/

example {a b : Nat} (fa : a < CertiLean.Source.Model.bound)
    (fb : b < CertiLean.Source.Model.bound) :
    NatArith.div.fastPath (taggedWord a) (taggedWord b) = some (taggedWord (a / b)) := by
  rw [NatArith.fastPath_tagged .div fa fb]
  exact ite_eq_left (Nat.lt_of_le_of_lt (Nat.div_le_self a b) fa)

/-! ## Non-vacuity -/

/-- The extension of `base` by the contracts of the family at `MpzGhost.ofExtent`. -/
def arithRuntime (base : Runtime.Interface) : Runtime.Interface :=
  externalUnion base (ContractLayer.Call NatArith.family.entries MpzGhost.ofExtent base)

example (base : Runtime.Interface) (memory : Memory.State) :
    ∃ result finalMemory,
      NatArith.add.Inline (arithRuntime base) (.long (taggedWord 3)) (.long (taggedWord 5)) memory
          result finalMemory ∧
        NatArith.Returns MpzGhost.ofExtent memory .built 8 result finalMemory :=
  NatArith.inline_returns (NatArith.family.includes_ofExtent base)
    (NatArith.family.ofExtent_admits memory) .add
    (MpzGhost.natOf_taggedWord _ _ (by decide)) (MpzGhost.natOf_taggedWord _ _ (by decide)) trivial
    trivial

/-! The guard of `lean_nat_big_shiftr` (a shift below `2 ^ 32`, or one to `0`). -/

example : NatArith.shiftRight.Guard 1 (2 ^ 40) := .inr (by decide)
example : NatArith.shiftRight.Guard (2 ^ 40) (2 ^ 32) := .inr (by decide)

example (base : Runtime.Interface) (memory : Memory.State) :
    ∃ result finalMemory,
      NatArith.shiftRight.Inline (arithRuntime base) (.long (taggedWord 12))
          (.long (taggedWord 2)) memory result finalMemory ∧
        NatArith.Returns MpzGhost.ofExtent memory .built 3 result finalMemory :=
  NatArith.inline_returns (NatArith.family.includes_ofExtent base)
    (NatArith.family.ofExtent_admits memory) .shiftRight
    (MpzGhost.natOf_taggedWord _ _ (by decide)) (MpzGhost.natOf_taggedWord _ _ (by decide))
    (.inl (by decide)) trivial

/-- A memory with one block, which `MpzGhost.ofExtent` reads as `2 ^ 63`. -/
def bigMemory : Memory.State :=
  (Memory.empty.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).1

theorem bigMemory_reads :
    MpzGhost.ofExtent.natOf bigMemory (.pointer Memory.empty.nextBlock Offset.zero) =
      some (2 ^ 63) := by
  simp only [MpzGhost.natOf, ite_true, bigMemory, MpzGhost.ofExtent_allocate]
  exact ite_eq_left (Nat.le_refl _)

example (base : Runtime.Interface) :
    ∃ result finalMemory,
      NatArith.sub.Inline (arithRuntime base) (.pointer Memory.empty.nextBlock Offset.zero)
          (.long (taggedWord 0)) bigMemory result finalMemory ∧
        NatArith.Returns MpzGhost.ofExtent bigMemory .built (2 ^ 63) result finalMemory :=
  NatArith.inline_returns (NatArith.family.includes_ofExtent base)
    (NatArith.family.ofExtent_admits bigMemory) .sub bigMemory_reads
    (MpzGhost.natOf_taggedWord _ _ (by decide)) trivial trivial

/-- The block of `bigMemory` has a writable count. -/
theorem bigMemory_writable :
    bigMemory.validAccess .int32 Memory.empty.nextBlock 0 .writable = true := by
  decide

/-- `bigMemory` with the count `1` stored in its block. -/
def countedMemory : Memory.State :=
  (bigMemory.store .int32 Memory.empty.nextBlock 0 (.int (1 : Int32).toUInt32)).get
    (Option.isSome_iff_exists.mpr (DecRef.store_some _ bigMemory_writable))

theorem countedMemory_stored :
    bigMemory.store .int32 Memory.empty.nextBlock 0 (.int (1 : Int32).toUInt32) =
      some countedMemory :=
  (Option.some_get _).symm

theorem countedMemory_ready :
    CountReady countedMemory (.pointer Memory.empty.nextBlock Offset.zero) :=
  ⟨_, 1, rfl, DecRef.CountAt.of_store countedMemory_stored,
    fun _ => by rw [Memory.State.validAccess_store countedMemory_stored]; exact bigMemory_writable⟩

theorem countedMemory_reads :
    MpzGhost.ofExtent.natOf countedMemory (.pointer Memory.empty.nextBlock Offset.zero) =
      some (2 ^ 63) := by
  rw [← bigMemory_reads]
  simp only [MpzGhost.natOf, MpzGhost.ofExtent_store countedMemory_stored]

/-- The remainder of the big `2 ^ 63` by the tagged `0` retains its first argument: the result is
that pointer, and the memory changes only by the increment of its count. -/
example (base : Runtime.Interface) :
    ∃ result finalMemory,
      NatArith.mod.Inline (arithRuntime base) (.pointer Memory.empty.nextBlock Offset.zero)
          (.long (taggedWord 0)) countedMemory result finalMemory ∧
        NatArith.Returns MpzGhost.ofExtent countedMemory
          (.retained (.pointer Memory.empty.nextBlock Offset.zero)) (2 ^ 63) result finalMemory :=
  NatArith.inline_returns (NatArith.family.includes_ofExtent base)
    (NatArith.family.ofExtent_admits countedMemory) .mod countedMemory_reads
    (MpzGhost.natOf_taggedWord _ _ (by decide)) trivial countedMemory_ready

example {ghost : MpzGhost} {memory finalMemory : Memory.State} {v result : Value} {n : Nat}
    (returns : NatArith.Returns ghost memory (.retained v) n result finalMemory) : result = v :=
  returns.2.1

/-! ## Non-vacuity on the contract route -/

/-- At the ghost of the contract route over the entry world of the blocks of `memory`, the family
admits every call of its domains whose effect is ready from `memory`. -/
example (memory : Memory.State) (heap : CertiLean.Runtime.Heap) :
    NatArith.family.Admits (MpzGhost.withWord (BlockAllocation.identity memory) heap) memory :=
  NatArith.family.withWord_admits fun _ below =>
    (BlockAllocation.identity memory).embedding.maps_below below

/-! ## The link to the source steps -/

/-- A `Nat` literal that evaluates to the tagged `m` is `m`. -/
theorem tagged_of_evaluation {state finalState : CertiLean.Runtime.State} {n m : Nat}
    (evaluation : CertiLean.Runtime.LiteralEvaluation CertiLean.RuntimeLimits.lean64 (.nat n)
      state finalState (.tagged m)) : n = m := by
  generalize result : CertiLean.Runtime.Value.tagged m = value at evaluation
  cases evaluation with
  | natImmediate _ => cases result; rfl
  | natMPZ _ => cases result

/-- From the empty state, the source step `Nat.add [3, 5]` returns the tagged `8`, and the inline
`lean_nat_add` on the tagged words of `3` and `5` has an outcome that returns `8`, at the extension
of every runtime by the contracts at `MpzGhost.ofExtent`, from every memory. -/
example (base : Runtime.Interface) (memory : Memory.State) (allocation : BlockAllocation) :
    ∃ target finalMemory,
      NatArith.add.Inline (arithRuntime base) (.long (taggedWord 3)) (.long (taggedWord 5)) memory
          target finalMemory ∧
        NatArith.Returns MpzGhost.ofExtent memory .built 8 target finalMemory := by
  have ties : MpzGhost.ofExtent.Ties allocation CertiLean.Runtime.State.empty.heap memory :=
    fun _ _ _ _ found => by simp [CertiLean.Runtime.State.empty,
      CertiLean.Runtime.Heap.empty] at found
  have step : CertiLean.Source.Model.Prim NatArith.add.source [.tagged 3, .tagged 5]
      CertiLean.Runtime.State.empty CertiLean.Runtime.State.empty (.tagged 8) :=
    .natAdd (a := 3) (b := 5) (Or.inl ⟨by decide, rfl⟩) (Or.inl ⟨by decide, rfl⟩)
      (.natImmediate (by decide))
  obtain ⟨a, b, evaluation, target, finalMemory, inline, returns⟩ :=
    NatArith.inline_of_prim (NatArith.family.includes_ofExtent base) ties
      (NatArith.family.ofExtent_admits memory) (Or.inl rfl) step
      ⟨.tagged 3 (by decide), trivial⟩ ⟨.tagged 5 (by decide), trivial⟩
  exact ⟨target, finalMemory, inline, tagged_of_evaluation evaluation ▸ returns⟩

end

section

/-!
# The call premises of an extern `let` of `Nat.add` under the covered fact with big-number leaves

Scope: `Tactic.Header.NatArithRun.leafCovered_primLet` and `prim_leafPremises` at `Nat.add`, at
`fullAddProgram`, the runtime `routeRuntime` and the route ghost
`MpzGhost.withWord entry entryHeap`.

* `natAdd_leafCalls`: for every module that declares no name whose canonical name is `Nat.add`,
  every owned locals and every frame, the premises `noBody` and `calls`
  of `CoveredLeafReady.primLet` hold at `Nat.add` and the function map
  `functions .add (clight1NatAddFunction pointer ids)`, at the further premise `MpzTied` of the
  route ghost (the tie that always holds beside it). The premise `returns` is
  `natAdd_returns`.
* `natAdd_leafCalls_empty`: its calls at the empty module, the headroom 0, no owned locals and the
  empty frame.
* `natAdd_leafPremises`: the premises `resultTyped`, `prim`, `grows` and `resultBoxed` of
  `CoveredLeafReady.primLet` at `Nat.add` and a `let` of type `tobj`
  (`Tactic.Header.NatArithRun.prim_leafPremises`).
* `natAdd_leafExterns`: the extern check `leafExtern` of every profile and every call table over
  that function map is `LeafExternsChecked` at the same premise
  (`Tactic.Header.NatArithRun.leafExtern_checked` at the one operation `Nat.add`, whose premise
  `ops` is `functions_lookup`).
* `natAdd_selectedExterns`: the same at `sliceProgram .add`, the map `selectedFunctions [.add]`
  and a runtime with the data rules of `DataRuntime base` and the contracts at the route ghost
  (`Tactic.Header.NatArithRun.selectedFunctions_ops`, `contractLayer_extend_includes`).
-/

namespace CertiLeanTest.Header.NatArithLeaf

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Tactic.Header.NatArithRun
open CertiLean.EmitC.NatAddClight (clight1NatAddFunction)
open CertiLeanTest.Header.NatArithBig (fullAddProgram ids pointer)
open CertiLeanTest.Header.NatArithRun
  (routeRuntime natAdd_returns sliceProgram slice_sliceProgram)

/-- **The call premises of an extern `let` of `Nat.add`.** At `fullAddProgram` and
`routeRuntime base entry entryHeap`, for every module `P` that declares no name whose canonical
name is `Nat.add`, the owned locals `owned` and the frame `frame`: no declaration of `P` named
`Nat.add` has a body, and, at every `headroom` with room above the count 1, the typed calls of
`Nat.add` run `lean_nat_add` under the counts, `LeafCovered` and
`MpzTied (MpzGhost.withWord entry entryHeap) entry`. -/
theorem natAdd_leafCalls (base : Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap)
    (projectionIds : CertiLean.EmitC.ProjectionHeaderClight.Identifiers)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, CertiLean.Source.canonical d.name ≠ ``Nat.add)
    (owned : List Lean.FVarId) (frame : List CertiLean.Runtime.Value) {headroom : Nat} :
    (∀ d ∈ P, d.name = ``Nat.add → ∀ body, d.value ≠ .code body) ∧
      (1 + headroom < 2 ^ 31 → ∀ arguments state finalState result,
        typedCalls P CertiLean.Source.Model.prim ``Nat.add arguments state finalState result →
          ModuleCallRunAt (WithCounts headroom fun allocation state memory =>
              CertiLean.Runtime.LeafCovered (owned.filterMap state.read ++ frame) state ∧
                MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
                  True)
            fullAddProgram (routeRuntime base entry entryHeap) projectionIds P
            (functions .add (clight1NatAddFunction pointer ids)) ``Nat.add arguments state
            finalState result) :=
  leafCovered_primLet (op := .add) (Or.inl rfl) (natAdd_returns base entry entryHeap)
    (tie := fun _ _ _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    undeclared rfl owned frame

/-- The calls of `natAdd_leafCalls` at the empty module, the headroom 0, no owned locals and the
empty frame. -/
theorem natAdd_leafCalls_empty (base : Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap)
    (projectionIds : CertiLean.EmitC.ProjectionHeaderClight.Identifiers) :
    ∀ arguments state finalState result,
      typedCalls [] CertiLean.Source.Model.prim ``Nat.add arguments state finalState result →
          ModuleCallRunAt (WithCounts 0 fun allocation state memory =>
              CertiLean.Runtime.LeafCovered (([] : List Lean.FVarId).filterMap state.read ++ [])
                  state ∧
                MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
                  True)
            fullAddProgram (routeRuntime base entry entryHeap) projectionIds []
            (functions .add (clight1NatAddFunction pointer ids)) ``Nat.add arguments state
            finalState result :=
  (natAdd_leafCalls base entry entryHeap projectionIds (fun _ member => by cases member) [] []).2
    (by decide)

/-- **The step premises of an extern `let` of `Nat.add`.** At a `let` of type `tobj`, at every
local `id` of every context and every module `P`: `prim_leafPremises` at `Nat.add`. -/
theorem natAdd_leafPremises (context : CertiLean.EmitC.Direct.Context) (id : Lean.FVarId)
    (P : List (Lean.Compiler.LCNF.Decl .impure)) :
    (∀ arguments state finalState result,
      CertiLean.Source.Model.prims.call ``Nat.add arguments state finalState result →
        ModuleResultTyped P ``Nat.add result →
          GeneratedValueType result Lean.Compiler.LCNF.ImpureType.tobject) ∧
      (∀ (values : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
          (result : CertiLean.Runtime.Value),
          CertiLean.Source.Model.prims.call ``Nat.add values state finalState result →
            CertiLean.Source.Model.Prim ``Nat.add values state finalState result ∧
              ¬ (finalState = state ∧ values = [result])) ∧
      (∀ (values : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
          (result : CertiLean.Runtime.Value),
          CertiLean.Source.Model.prims.call ``Nat.add values state finalState result →
            (finalState = state ∧ ∀ address, result ≠ .heap address) ∨
              ∃ n, (finalState, result) =
                state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)) ∧
      ∀ (values : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
        (scalar : CertiLean.Runtime.Scalar),
        CertiLean.Source.Model.prims.call ``Nat.add values state finalState (.scalar scalar) →
          ScalarLocal context id :=
  prim_leafPremises (op := .add) (Or.inl rfl) rfl
    (CertiLean.EmitC.Direct.ofImpureType_of_isObjectType _ rfl) context id P

/-- **The extern check of the leaf `let`s at `Nat.add`.** At `fullAddProgram` and
`routeRuntime base entry entryHeap`, for every module `P` that declares no name whose canonical
name is `Nat.add`, every profile and every call table over
`functions .add (clight1NatAddFunction pointer ids)`: `leafExtern` is `LeafExternsChecked` at
`MpzTied (MpzGhost.withWord entry entryHeap) entry` beside the tie that always holds. -/
theorem natAdd_leafExterns (base : Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap)
    (projectionIds : CertiLean.EmitC.ProjectionHeaderClight.Identifiers)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, CertiLean.Source.canonical d.name ≠ ``Nat.add)
    {runtimeHeader : CertiLean.EmitC.Program.HeaderBoundary}
    {primitives : CertiLean.Runtime.Primitives}
    (profile :
      BodyProfile fullAddProgram (routeRuntime base entry entryHeap) projectionIds runtimeHeader
        primitives)
    (module : BodyModule fullAddProgram (functions .add (clight1NatAddFunction pointer ids)))
    (directContext : CertiLean.EmitC.Direct.Context) (caller : Clight.Function) :
    LeafExternsChecked fullAddProgram (routeRuntime base entry entryHeap) projectionIds primitives
      directContext caller P (functions .add (clight1NatAddFunction pointer ids))
      (fun allocation state memory =>
        MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧ True)
      (leafExtern profile module P directContext caller) :=
  leafExtern_checked (tie := fun _ _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ lookup => ⟨.add, Or.inl rfl, (functions_lookup lookup).1,
      (functions_lookup lookup).2 ▸ natAdd_returns base entry entryHeap, undeclared⟩)
    profile module directContext caller

/-- The runtime of the data rules over `base` at `sliceProgram .add` and `projectionIds`, with the
contracts of `Contract.NatArith.family` and then those of the layer at the route ghost
`MpzGhost.withWord entry entryHeap` (the shape of `EndToEnd.headerNatArithRuntime`). -/
noncomputable abbrev selectionRuntime (base : Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap)
    (projectionIds : CertiLean.EmitC.ProjectionHeaderClight.Identifiers) : Interface :=
  ContractLayer.extend
    (CertiLean.Tactic.Header.NatArithRun.extend
      (DataRuntime base (sliceProgram .add) projectionIds) (MpzGhost.withWord entry entryHeap))
    (MpzGhost.withWord entry entryHeap)

/-- **The extern check of the leaf `let`s at the selection of `Nat.add`, at a runtime with the
data rules and the contracts.** At `sliceProgram .add` and `selectionRuntime base entry entryHeap
projectionIds`, which keeps the data rules of `DataRuntime base` and includes the contracts at the
route ghost (`contractLayer_extend_includes`), for every module `P` that declares no name whose
canonical name is `Nat.add`, every profile and every call table over `selectedFunctions [.add]`:
`leafExtern` is `LeafExternsChecked` at `MpzTied (MpzGhost.withWord entry entryHeap) entry` beside
the tie that always holds (`leafExtern_checked`, whose premise `ops` is `selectedFunctions_ops` at
`slice_sliceProgram .add`). -/
theorem natAdd_selectedExterns (base : Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap)
    (projectionIds : CertiLean.EmitC.ProjectionHeaderClight.Identifiers)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, CertiLean.Source.canonical d.name ≠ ``Nat.add)
    {runtimeHeader : CertiLean.EmitC.Program.HeaderBoundary}
    {primitives : CertiLean.Runtime.Primitives}
    (profile :
      BodyProfile (sliceProgram .add) (selectionRuntime base entry entryHeap projectionIds)
        projectionIds runtimeHeader primitives)
    (module : BodyModule (sliceProgram .add) (selectedFunctions [.add]))
    (directContext : CertiLean.EmitC.Direct.Context) (caller : Clight.Function) :
    LeafExternsChecked (sliceProgram .add) (selectionRuntime base entry entryHeap projectionIds)
      projectionIds primitives directContext caller P (selectedFunctions [.add])
      (fun allocation state memory =>
        MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧ True)
      (leafExtern profile module P directContext caller) :=
  have includes := contractLayer_extend_includes
    (DataRuntimeIncludes.dataRuntime base (sliceProgram .add) projectionIds)
    (MpzGhost.withWord entry entryHeap)
  leafExtern_checked (tie := fun _ _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (selectedFunctions_ops (by decide)
      (fun _ mem => by obtain rfl := List.mem_singleton.mp mem; exact slice_sliceProgram .add)
      includes.1.isScalar includes.2.1 includes.2.2 (MpzGhost.withWord_framed entry entryHeap)
      (fun d inP _ mem => by obtain rfl := List.mem_singleton.mp mem; exact undeclared d inP))
    profile module directContext caller

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms natAdd_leafCalls natAdd_leafCalls_empty natAdd_leafPremises natAdd_leafExterns
  natAdd_selectedExterns

end CertiLeanTest.Header.NatArithLeaf

end

section

/-!
# `lean_nat_land` and `lean_nat_lor` in checked programs, under the contracts

Scope: `Tactic.Header.NatBitwise.computes_natBitwise_small` and `natBitwise_callReturn`.

* `bitwiseProgram op`: a checked program with the adapted external `lean_is_scalar`, the external
  of the contract of the slow path of `op` and the Clight1 function of `op`
  (`NatArithClight.TaggedBitwise.function`) at the identifiers of `NatArithBig.subIds`.
* `natBitwise_computes`: the premises of `computes_natBitwise_small` hold there, for both
  operations and the tagged words of every `a < 2 ^ 63` and `b < 2 ^ 63`; `natLand_computes` and
  `natLor_computes` are its instances on `12` and `10`, with the results `8` and `14`.
* `natBitwise_tagged_returns` and `natBitwise_heap_returns`: the premises of
  `natBitwise_callReturn` hold there, on the tagged words of every `a, b < 2 ^ 63` (the fast
  path), and on the block that `MpzGhost.ofExtent` reads as `2 ^ 63` and the tagged `3` (the
  slow path).
-/

namespace CertiLeanTest.Header.NatBitwise

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.Tactic.Header.NatBitwise
open CertiLean.Tactic.Header.NatArithBig (CallReturnsNat)
open CertiLean.EmitC.NatArithClight (TaggedBitwise)
open CertiLeanTest.Header.NatArithBig (headerIds pointer testRuntime subIds natSubId)

/-- The program input of the adapted `lean_is_scalar`, the external of the contract of the slow
path of `op` and the function of `op`. -/
def bitwiseInput (op : TaggedBitwise) : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(subIds.isScalar, .function (AdaptedHeader.isScalarFundef pointer)),
      (subIds.big, .function (.external
        (Contract.NatArith.family.entry (.big op.contract)).external [pointer, pointer] pointer
        Clight.defaultCallingConvention)),
      (natSubId, .function (.internal (op.function pointer subIds)))]
  publicNames := []
  main := natSubId

/-- The checked program of `bitwiseInput op`. -/
def bitwiseProgram (op : TaggedBitwise) : CheckedProgram where
  input := bitwiseInput op
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- The names of `bitwiseInput op` are distinct. -/
theorem names_nodup (op : TaggedBitwise) :
    ((bitwiseProgram op).input.definitions.map Prod.fst).Nodup := by
  cases op <;> decide

/-- **The satisfiability instance of `computes_natBitwise_small`.** At every runtime
`IsScalarRuntimeLayer.extend base`, the function of `op` in `bitwiseProgram op` has an execution
returning `taggedWord (op.contract.apply a b)` on `taggedWord a` and `taggedWord b` for every
`a < 2 ^ 63` and `b < 2 ^ 63`. -/
theorem natBitwise_computes (op : TaggedBitwise) (base : Interface) {a b : Nat}
    (firstSmall : a < 2 ^ 63) (secondSmall : b < 2 ^ 63) :
    Computes (bitwiseProgram op) (IsScalarRuntimeLayer.extend base) (op.function pointer subIds)
      [.long (taggedWord a), .long (taggedWord b)]
      (.long (taggedWord (op.contract.apply a b))) :=
  computes_natBitwise_small op (by decide) ⟨names_nodup op, .head _, by cases op <;> decide⟩
    (IsScalarRuntimeLayer.includes_extend base) firstSmall secondSmall

/-- **`lean_nat_land` on `12` and `10`**: it has an execution returning the tagged `8`. -/
theorem natLand_computes (base : Interface) :
    Computes (bitwiseProgram .land) (IsScalarRuntimeLayer.extend base)
      (TaggedBitwise.land.function pointer subIds)
      [.long (taggedWord 12), .long (taggedWord 10)] (.long (taggedWord 8)) :=
  natBitwise_computes .land base (a := 12) (b := 10) (by decide) (by decide)

/-- **`lean_nat_lor` on `12` and `10`**: it has an execution returning the tagged `14`. -/
theorem natLor_computes (base : Interface) :
    Computes (bitwiseProgram .lor) (IsScalarRuntimeLayer.extend base)
      (TaggedBitwise.lor.function pointer subIds)
      [.long (taggedWord 12), .long (taggedWord 10)] (.long (taggedWord 14)) :=
  natBitwise_computes .lor base (a := 12) (b := 10) (by decide) (by decide)

/-- **The satisfiability instance of `natBitwise_callReturn` on the fast path.** At
`testRuntime base`, from every memory, on the tagged words of `a < 2 ^ 63` and `b < 2 ^ 63`, the
function of `op` runs back to every caller with a result that `ofExtent` reads in the final
memory as `op.contract.apply a b`. -/
theorem natBitwise_tagged_returns (op : TaggedBitwise) (base : Interface) (memory : Memory.State)
    {a b : Nat} (firstSmall : a < 2 ^ 63) (secondSmall : b < 2 ^ 63) :
    CallReturnsNat (bitwiseProgram op) (testRuntime base) MpzGhost.ofExtent
      (op.function pointer subIds) [.long (taggedWord a), .long (taggedWord b)] memory
      (op.contract.apply a b) :=
  natBitwise_callReturn op (program := bitwiseProgram op) (runtime := testRuntime base)
    (ids := subIds) (headerIds := headerIds) (by decide)
    ⟨names_nodup op, .head _, by cases op <;> decide⟩
    ⟨names_nodup op, .tail _ (.head _), by cases op <;> decide⟩
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.NatArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed memory fun later _ =>
      ⟨Contract.NatArith.family.ofExtent_admits later,
        MpzGhost.natOf_taggedWord _ _ firstSmall, MpzGhost.natOf_taggedWord _ _ secondSmall⟩

/-- **The satisfiability instance of `natBitwise_callReturn` on a heap argument.** At
`testRuntime base`, from the memory after an allocation on `[0, 16 + code (2 ^ 63))`, whose block
`MpzGhost.ofExtent` reads as `2 ^ 63`, on the pointer to that block and the tagged `3`, the function of `op` runs back to every caller with a
result that `ofExtent` reads in the final memory as `op.contract.apply (2 ^ 63) 3`. -/
theorem natBitwise_heap_returns (op : TaggedBitwise) (base : Interface) (start : Memory.State) :
    CallReturnsNat (bitwiseProgram op) (testRuntime base) MpzGhost.ofExtent
      (op.function pointer subIds) [.pointer start.nextBlock Offset.zero, .long (taggedWord 3)]
      (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).1
      (op.contract.apply (2 ^ 63) 3) := by
  have valid := start.allocate_validBlock_new 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))
  have fresh : (start.allocate 0 (16 + MpzGhost.code ((2 ^ 63 : Nat) : Int))).2 =
      start.nextBlock := rfl
  rw [fresh] at valid
  refine natBitwise_callReturn op (program := bitwiseProgram op) (runtime := testRuntime base)
    (ids := subIds) (headerIds := headerIds) (by decide)
    ⟨names_nodup op, .head _, by cases op <;> decide⟩
    ⟨names_nodup op, .tail _ (.head _), by cases op <;> decide⟩
    ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (Contract.NatArith.family.includes_ofExtent (IsScalarRuntimeLayer.extend base))
    MpzGhost.ofExtent_framed _ fun later preservation =>
      ⟨Contract.NatArith.family.ofExtent_admits later, ?_,
        MpzGhost.natOf_taggedWord _ _ (by decide)⟩
  simp only [MpzGhost.natOf, ite_true]
  rw [MpzGhost.ofExtent_preserved preservation valid, MpzGhost.ofExtent_allocate]
  rfl

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms natBitwise_computes natLand_computes natLor_computes natBitwise_tagged_returns
  natBitwise_heap_returns

end CertiLeanTest.Header.NatBitwise

end

section

/-!
# The `Nat` and `Int` comparisons on two small tagged words in a checked program

Scope: `Tactic.Header.NatCompare.computes_intDec_small`, `computes_natDec_small` and
`computes_natTest_small`.

* `testProgram`: a checked program with the adapted external `lean_is_scalar`, the inline
  header's `lean_unbox` (`Clight1Header.unboxFunction` at the generated-main identifiers),
  `lean_scalar_to_int`, and three comparisons with their `dec` wrappers: `lean_int_lt` (fast path
  on the two `int`s of `lean_scalar_to_int`) at the identifiers `NatCompareClight.sliceIdentifiers`,
  and `lean_nat_le` and `lean_int_eq` (fast path on the two words) at `natLeIds` and `intEqIds`.
* `intDecLt_computes`, `intDecEq_computes`: at every runtime `IsScalarRuntimeLayer.extend base`,
  `lean_int_dec_lt` and `lean_int_dec_eq` have executions returning the `uint8_t` of `a < b` and
  `a = b` on the scalar objects of two `Int`s between `-2 ^ 31` and `2 ^ 31`; `natDecLe_computes`:
  `lean_nat_dec_le` has an execution returning that of `m ≤ n` on the scalar objects of two `Nat`s
  below `Source.Model.bound`; `natTestLe_computes`: the same at `computes_natTest_small`, with the
  result `decide (m ≤ n)` of `Nat.decLe`. The premises of the three theorems hold at that program
  and runtime (the satisfiability instances).

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

namespace CertiLeanTest.Header.NatCompareSmall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.Tactic.Header.NatCompare
open CertiLean.EmitC.NatCompareClight (clight1CompareFunction clight1DecFunction
  clight1ScalarToIntFunction)
open CertiLean.Source.Model (IntSmall intPayload bound)

/-- The generated-main header identifiers. -/
abbrev headerIds : InlineHeaderClight.Identifiers := Laws.GeneratedMain.Clight1Execution.ids

/-- The identifiers `1` to `13` of `lean_int_lt` and the functions it calls. -/
abbrev ids : NatCompareClight.Identifiers := NatCompareClight.sliceIdentifiers

/-- The identifiers of `lean_nat_le`: those of `ids` with the comparison at `15`. -/
abbrev natLeIds : NatCompareClight.Identifiers :=
  { NatCompareClight.sliceIdentifiers with compare := .bit1 (.bit1 (.bit1 .one)) }

/-- The identifiers of `lean_int_eq`: those of `ids` with the comparison at `17`. -/
abbrev intEqIds : NatCompareClight.Identifiers :=
  { NatCompareClight.sliceIdentifiers with compare := .bit1 (.bit0 (.bit0 (.bit0 .one))) }

/-- The identifier `14` of `lean_int_dec_lt`. -/
abbrev intDecLtId : Clight.Ident := .bit0 (.bit1 (.bit1 .one))

/-- The identifier `16` of `lean_nat_dec_le`. -/
abbrev natDecLeId : Clight.Ident := .bit0 (.bit0 (.bit0 (.bit0 .one)))

/-- The identifier `18` of `lean_int_dec_eq`. -/
abbrev intDecEqId : Clight.Ident := .bit0 (.bit1 (.bit0 (.bit0 .one)))

/-- The program input of the adapted `lean_is_scalar`, the header's `lean_unbox`,
`lean_scalar_to_int`, `lean_int_lt`, `lean_int_dec_lt`, `lean_nat_le`, `lean_nat_dec_le`,
`lean_int_eq` and `lean_int_dec_eq`. -/
def testInput : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(ids.isScalar, .function
        (AdaptedHeader.isScalarFundef (InlineHeaderClight.objectPointerType headerIds))),
      (ids.unbox, .function (.internal (Clight1Header.unboxFunction headerIds))),
      (ids.scalarToInt, .function (.internal (clight1ScalarToIntFunction
        (InlineHeaderClight.objectPointerType headerIds) ids.unbox ids.first ids.callTemporary))),
      (ids.compare, .function (.internal
        (clight1CompareFunction .int .less (InlineHeaderClight.objectPointerType headerIds) ids))),
      (intDecLtId, .function (.internal
        (clight1DecFunction (InlineHeaderClight.objectPointerType headerIds) ids))),
      (natLeIds.compare, .function (.internal
        (clight1CompareFunction .word .lessEqual (InlineHeaderClight.objectPointerType headerIds)
          natLeIds))),
      (natDecLeId, .function (.internal
        (clight1DecFunction (InlineHeaderClight.objectPointerType headerIds) natLeIds))),
      (intEqIds.compare, .function (.internal
        (clight1CompareFunction .word .equal (InlineHeaderClight.objectPointerType headerIds)
          intEqIds))),
      (intDecEqId, .function (.internal
        (clight1DecFunction (InlineHeaderClight.objectPointerType headerIds) intEqIds)))]
  publicNames := []
  main := intDecLtId

/-- The checked program of `testInput`. -/
def testProgram : CheckedProgram where
  input := testInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- **The satisfiability instance of `computes_intDec_small` at the fast path `.int`.** At every
runtime `IsScalarRuntimeLayer.extend base`, `lean_int_dec_lt` of `testProgram` has an execution
returning the `uint8_t` of `a < b` on the scalar objects of two `Int`s `a` and `b` between `-2 ^ 31`
and `2 ^ 31`. The statement is `Computes`: for every initial memory there exists a final memory
preserving its existing blocks such that, for every continuation, some finite execution returns the
stated value to `continuation.callContinuation` in that final memory. -/
theorem intDecLt_computes (base : Interface) {a b : Int} (smallA : IntSmall a)
    (smallB : IntSmall b) :
    Computes testProgram (IsScalarRuntimeLayer.extend base)
      (clight1DecFunction (InlineHeaderClight.objectPointerType headerIds) ids)
      [.long (taggedWord (intPayload a)),
        .long (taggedWord (intPayload b))]
      (.int (if decide (a < b) then 1 else 0)) :=
  computes_intDec_small .intLt rfl ⟨by decide, .tail _ (.tail _ (.tail _ (.head _))), by decide⟩
    ⟨by decide, .head _, by decide⟩ (fun _ => ⟨by decide, .tail _ (.tail _ (.head _)), by decide⟩)
    (fun _ => ⟨by decide, .tail _ (.head _), by decide⟩)
    (IsScalarRuntimeLayer.includes_extend base) (by decide) (fun _ => by decide) smallA smallB

/-- **The satisfiability instance of `computes_intDec_small` at the fast path `.word`.** At every
runtime `IsScalarRuntimeLayer.extend base`, `lean_int_dec_eq` of `testProgram` has an execution
returning the `uint8_t` of `a = b` on the scalar objects of two `Int`s `a` and `b` between `-2 ^ 31`
and `2 ^ 31`. The statement is `Computes`: for every initial memory there exists a final memory
preserving its existing blocks such that, for every continuation, some finite execution returns the
stated value to `continuation.callContinuation` in that final memory. -/
theorem intDecEq_computes (base : Interface) {a b : Int} (smallA : IntSmall a)
    (smallB : IntSmall b) :
    Computes testProgram (IsScalarRuntimeLayer.extend base)
      (clight1DecFunction (InlineHeaderClight.objectPointerType headerIds) intEqIds)
      [.long (taggedWord (intPayload a)),
        .long (taggedWord (intPayload b))]
      (.int (if decide (a = b) then 1 else 0)) :=
  computes_intDec_small .intEq rfl
    ⟨by decide, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),
      by decide⟩
    ⟨by decide, .head _, by decide⟩ (fun word => nomatch word) (fun word => nomatch word)
    (IsScalarRuntimeLayer.includes_extend base) (by decide) (fun word => nomatch word) smallA
    smallB

/-- **The satisfiability instance of `computes_natDec_small`.** At every runtime
`IsScalarRuntimeLayer.extend base`, `lean_nat_dec_le` of `testProgram` has an execution returning
the `uint8_t` of `m ≤ n` on the scalar objects `taggedWord m` and `taggedWord n` of two `Nat`s below
`Source.Model.bound`. The statement is `Computes`: for every initial memory there exists a final
memory preserving its existing blocks such that, for every continuation, some finite execution
returns the stated value to `continuation.callContinuation` in that final memory. -/
theorem natDecLe_computes (base : Interface) {m n : Nat} (fitsM : m < bound)
    (fitsN : n < bound) :
    Computes testProgram (IsScalarRuntimeLayer.extend base)
      (clight1DecFunction (InlineHeaderClight.objectPointerType headerIds) natLeIds)
      [.long (taggedWord m), .long (taggedWord n)]
      (.int (if decide ((m : Int) ≤ n) then 1 else 0)) :=
  computes_natDec_small .le rfl
    ⟨by decide, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), by decide⟩
    ⟨by decide, .head _, by decide⟩ (IsScalarRuntimeLayer.includes_extend base) (by decide) fitsM
    fitsN

/-- **The satisfiability instance of `computes_natTest_small`.**
At every runtime `IsScalarRuntimeLayer.extend base`, `lean_nat_dec_le` of `testProgram` has an
execution returning the `uint8_t` of `decide (m ≤ n)`, the `Bool` of `Nat.decLe`, on the scalar
objects `taggedWord m` and `taggedWord n` of two `Nat`s below `Source.Model.bound`. The statement is
`Computes`: for every initial memory there exists a final memory preserving its existing blocks such
that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. -/
theorem natTestLe_computes (base : Interface) {m n : Nat} (fitsM : m < bound)
    (fitsN : n < bound) :
    Computes testProgram (IsScalarRuntimeLayer.extend base)
      (clight1DecFunction (InlineHeaderClight.objectPointerType headerIds) natLeIds)
      [.long (taggedWord m), .long (taggedWord n)]
      (.int (if decide (m ≤ n) then 1 else 0)) :=
  computes_natTest_small .le rfl
    ⟨by decide, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), by decide⟩
    ⟨by decide, .head _, by decide⟩ (IsScalarRuntimeLayer.includes_extend base) (by decide) fitsM
    fitsN

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms intDecLt_computes intDecEq_computes natDecLe_computes natTestLe_computes

end CertiLeanTest.Header.NatCompareSmall

end
