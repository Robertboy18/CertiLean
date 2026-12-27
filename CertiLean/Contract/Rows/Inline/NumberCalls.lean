/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Rows.Inline.Compare
public meta import CertiLean.Contract.Rows.Inline.IntArith
public meta import CertiLean.Contract.Rows.Inline.NatArith
public meta import CertiLean.Contract.Rows.Inline.ObjectBodies
public meta import CertiLean.Contract.Rows.Nat.AbsClosing

public import CertiLean.Contract.Rows.Inline.Compare
public import CertiLean.Contract.Rows.Inline.IntArith
public import CertiLean.Contract.Rows.Inline.NatArith
public import CertiLean.Contract.Rows.Inline.ObjectReads
public import CertiLean.Contract.Rows.Inline.Step
public import CertiLean.Contract.Rows.Nat.AbsClosing

/-!
# The claims of the number functions that call the arithmetic of `lean.h`

* `natAbs_refines`: `lean_nat_abs`, on every integer. It compares its argument with zero
  (`lean_int_lt`) and calls `lean_int_to_nat` on the negated argument (`lean_int_neg`) or on the
  argument with one more reference (`lean_inc`). `NatAbs.clightCallRunAt_countedRoute` proves the
  call from the program facts, which the code gives (`natAbs_targets`).
* `pred_refines`: `lean_nat_pred`, on every natural number. It calls `lean_nat_sub` on its argument
  and `lean_box(1)`.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract (NatComparison)
open CertiLean.EmitC
open CertiLean.Runtime.Header.Inline
open CertiLean.Tactic.Header.NatArithRun (lp64InitializationIds)
open ObjectBody (straight object t1 t2)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- `position% n`: the element at position `n` is in the list. -/
local macro "position% " n:num : term => do
  let mut proof ← `(List.Mem.head _)
  for _ in [0:n.getNat] do
    proof ← `(List.Mem.tail _ $proof)
  return proof

/-- A program with a code has every code whose definitions and fields are among those of the
code. -/
theorem Code.In.part {code part : Code} {program : CheckedProgram} (within : code.In program)
    (definitions : part.definitions ⊆ code.definitions) (fields : part.fields ⊆ code.fields)
    (sizes : part.sizes ⊆ code.sizes) : part.In program :=
  ⟨within.nodup, fun _ member => within.defines (definitions member),
    fun field member => within.offsets field (fields member),
    fun entry member => within.sizes entry (sizes member)⟩

/-! ## `Int.natAbs` -/

/-- `lean_nat_abs`, with `lean_int_neg`, `lean_int_lt` and `lean_int_to_nat` and what these
call. -/
def natAbs : Code where
  symbol := NatAbsClight.symbol
  function := NatAbsClight.function objectPointer Contract.NatAbs.lp64Identifiers
  callees := (IntArith.code .neg).definitions ++
    [((Compare.ids .intLt).big, .function (NatCompareClight.bigFundef objectPointer
        NatComparison.intLt.entry.external)),
      ((Compare.ids .intLt).compare, .function (.internal (NatCompareClight.clight1CompareFunction
        NatComparison.intLt.fastPath NatComparison.intLt.operation objectPointer
          (Compare.ids .intLt)))),
      ((Compare.ids .intLt).scalarToInt, .function (.internal
        (NatCompareClight.clight1ScalarToIntFunction objectPointer (Compare.ids .intLt).unbox
          (Compare.ids .intLt).first (Compare.ids .intLt).callTemporary))),
      (Contract.NatAbs.lp64Identifiers.inc, .function (.external
        (RefCountRuntimeLayer.unaryExternal LP64ClightContext.context "lean_inc") [objectPointer]
          .void Clight.defaultCallingConvention)),
      (Contract.NatAbs.lp64Identifiers.big, .function (NatAbsClight.bigFundef objectPointer
        (Contract.NatAbs.family.entry .bigIntToNat).external)),
      (Contract.NatAbs.lp64Identifiers.toNat, .function (.internal
        (NatAbsClight.toNatFunction objectPointer Contract.NatAbs.lp64Identifiers)))]
  contracts := Contract.NatAbs.family.entries ++ (IntArith.code .neg).contracts

/-- The code has what the comparison `lean_int_lt` reaches. -/
theorem compare_callees : (Compare.code .intLt).callees ⊆ natAbs.callees :=
  List.cons_subset.mpr ⟨position% 1, List.cons_subset.mpr ⟨position% 8, List.cons_subset.mpr
    ⟨position% 9, List.cons_subset.mpr ⟨position% 10, List.cons_subset.mpr
      ⟨position% 3, List.nil_subset _⟩⟩⟩⟩⟩

/-- A program with the code has the program facts of `lean_nat_abs`. -/
theorem natAbs_targets {program : CheckedProgram} (within : natAbs.In program) :
    NatAbs.Targets program Contract.NatAbs.lp64Identifiers lp64InitializationIds
      (Compare.ids .intLt) where
  slice := Contract.NatAbs.Slice.lp64 within.nodup (within.callee (position% 1))
  bigTarget := ⟨within.nodup, within.callee (position% 12), by decide +kernel⟩
  boxTarget := ⟨within.nodup, within.callee (position% 5), by decide +kernel⟩
  compareSlice := Compare.slice_of within.nodup fun _ member =>
    within.callee (compare_callees member)
  lessTarget := ⟨within.nodup, within.callee (position% 9), by decide +kernel⟩
  incTarget := ⟨within.nodup, within.callee (position% 11), by decide +kernel⟩
  negSlice :=
    { IntArith.slice (kind := .neg) (within.part (fun _ member =>
        .tail _ (List.mem_append_left _ member)) (List.nil_subset _) (List.nil_subset _)) with
      builds := rfl }
  negTarget := ⟨within.nodup, within.callee (position% 0), by decide +kernel⟩
  toNatTarget := ⟨within.nodup, within.callee (position% 13), by decide +kernel⟩

/-- **`lean_nat_abs` implements `Int.natAbs`**, on small and on big integers, over the contracts of
the big number functions. -/
@[inline_row Int.natAbs]
theorem natAbs_refines : Refines (Source.Model.Prim ``Int.natAbs) Counted natAbs where
  run := by
    intro program within ids runtime ghost entry route data contracts arguments state finalState
      result taken
    obtain ⟨_, _, _, rfl, -⟩ := NatAbs.prim_inv taken
    have targets := natAbs_targets within
    have layer : ContractLayer.Includes runtime ghost :=
      contracts.mono fun _ member => List.mem_append_right _ (List.mem_append_right _ member)
    exact NatAbs.clightCallRunAt_countedRoute targets.slice data.isScalar data.refCount
      targets.bigTarget targets.boxTarget targets.compareSlice targets.lessTarget
      targets.incTarget targets.negTarget rfl targets.toNatTarget layer
      (contracts.mono fun _ member => List.mem_append_left _ member)
      (targets.negSlice.returnsEval data.isScalar layer (contracts.mono fun _ member =>
        List.mem_append_right _ (List.mem_append_left _ member)) route.framed) taken trivial
  foreign := by decide +kernel
  covered := by
    obtain ⟨state, value, literal⟩ := Source.Model.natLiteral_exists Sample.state 0
    exact Sample.covers (by decide +kernel) (by decide +kernel) Sample.counted
      ⟨[.tagged 0], state, value, .intNatAbs (i := 0) Sample.intZero rfl literal, by passes⟩

/-! ## `Nat.pred` -/

/-- The result of a call from `memory` is new for a caller whose memory is earlier. -/
theorem ReturnsNat.earlier {ghost : MpzGhost} {before memory final : Memory.State} {n : Nat}
    {v : Value} (kept : before.PreservesExistingBlocks memory)
    (returns : ReturnsNat ghost memory n final v) : ReturnsNat ghost before n final v :=
  ⟨returns.1, fun large =>
    have ⟨block, same, above, rest⟩ := returns.2 large
    ⟨block, same, Nat.le_trans kept.frontierMonotone above, rest⟩⟩

/-- `lean_nat_pred` (lean.h:3792-3794): `return lean_nat_sub(n, lean_box(1));`. -/
def pred : Code where
  symbol := "lean_nat_pred"
  function := straight object [(cName "n", object)]
    [⟨t1, box.1, ObjectBody.box, [.constInt 1 ScalarClight.signedIntType]⟩,
      ⟨t2, cName NatArithClight.Kind.sub.symbol, NatArithRun.lp64Function .sub,
        [.variable (cName "n") object, .tempVariable t1 object]⟩]
    (.tempVariable t2 object)
  callees := (NatArith.code .sub).definitions
  contracts := (NatArith.code .sub).contracts

/-- On any representation of `n` the call to subtraction returns `n.pred`.
Keep the concrete return value for both the refinement and the source theorem. -/
theorem pred_returned {program : CheckedProgram} {runtime : Interface}
    {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost} {memory : Memory.State}
    (setting : Setting pred program runtime ids ghost memory) {n : Nat} {x : Value}
    (passed : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      ghost.natOf later x = some n) :
    Returned program runtime pred.function [x] memory (ReturnsNat ghost memory n.pred) := by
  have within := setting.within
  have casts : ∀ m, (clightModel program runtime).cast x object object m = some x :=
    NatArithBig.castedValue_of_natOf Program.GeneratedMainInlineHeader.identifiers
      (passed memory (.refl _))
  refine returned_of_bodyRuns (List.pairwise_singleton _ _)
    (fun _ member => by cases List.mem_singleton.mp member; exact .pointer _ _) rfl
    ⟨casts, trivial⟩ fun {_ temps bodyMemory} entered _ => ?_
  obtain ⟨_, boxed, keptBox, rfl, runBox⟩ :=
    (Bool.computes_box (program := program) (runtime := runtime) lp64InitializationIds 1).returned
      bodyMemory (R := fun _ v => v = .long (taggedWord 1)) fun _ => rfl
  have part : (NatArith.code .sub).In program :=
    within.part (fun _ member => .tail _ member) (List.nil_subset _) (List.nil_subset _)
  obtain ⟨v, after, keptSub, returns, runSub⟩ :=
    ((NatArith.slice part).returnsApply setting.data.isScalar
      (setting.contracts.mono fun _ member => List.mem_append_right _ member)
      (setting.contracts.mono fun _ member => List.mem_append_left _ member) setting.framed
      (by decide) boxed trivial fun later preserved =>
        have reached := entered.trans (keptBox.trans preserved)
        ⟨Contract.NatArith.family.admits_of_satisfiable (setting.ready later reached),
          passed later reached, MpzGhost.natOf_taggedWord (n := 1) _ _ (by decide)⟩).returned
  exact .sequence <| .sequence <| .sequence <| .next <|
    .callBack ⟨within.nodup, part.callee (position% 4), by decide +kernel⟩
      (HasValues.cons (.int 1 _) (fun _ => rfl) .nil bodyMemory (.refl _)) (keptBox.outside _)
      runBox <| .next <|
    .callBack ⟨within.nodup, within.callee (position% 0), by decide +kernel⟩
      (HasValues.cons (.first ObjectBody.object_same) casts
        (.cons (.temporary (ite_eq_left rfl)) (fun _ => rfl) .nil) boxed (.refl _))
      (keptSub.outside _) runSub <| .next <|
    .return (value?_set ..)
      (NatArithBig.castedValue_of_natOf Program.GeneratedMainInlineHeader.identifiers returns.1 _)
      fun final leaves => (returns.earlier keptBox).leaves setting.framed entered leaves

/-- **`lean_nat_pred` implements `Nat.pred`**, on small and on big numbers, over the contracts of
the big number functions. -/
@[inline_row Nat.pred]
theorem pred_refines : Refines (Step.unary Nat.pred) MpzTied pred :=
  refines_unary ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ rfl rfl
    fun setting _ _ passed => pred_returned setting passed

end CertiLean.Tactic.Header.Inline
