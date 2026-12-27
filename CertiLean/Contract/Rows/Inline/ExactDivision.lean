/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Rows.DivExactCalls
public meta import CertiLean.Contract.Rows.Inline.IntArith
public meta import CertiLean.Contract.Rows.Int.DivExact

public import CertiLean.Contract.Rows.DivExactCalls
public import CertiLean.Contract.Rows.Inline.IntArith

/-!
# The claims of the exact quotients of `lean.h`

`lean_nat_div_exact` and `lean_int_div_exact` are `static inline`: on small numbers they divide in
the body, on the others they call `lean_nat_big_div_exact` and `lean_int_big_div_exact`, which
`lean.h` declares only. `refines` states for both that the body implements the source step of its
extern on every pair of numbers, small or big, whose second divides the first, over the contracts of
the big number functions (`DivExact.contracts`).
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ExactDivision

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison (objectPointer)
open CertiLean.EmitC
open CertiLean.Source.Model (ExactOp)

/-- Both exact quotients. -/
def all : List ExactOp := [.nat, .int]

/-- The definition of the external function of a contract. -/
def external (entry : Contract.Entry) : Clight.GlobDef :=
  .function entry.fundef

/-- `lean_is_scalar` and `lean_unbox`. -/
def tests : List (Clight.Ident × Clight.GlobDef) :=
  [(LP64ClightContext.sourceIdentifier NatCompareClight.isScalarName,
      .function (AdaptedHeader.isScalarFundef objectPointer)),
    (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName,
      NatArithRun.unboxDefinition true)]

/-- The C code of an exact quotient: its body, the helpers of `lean.h` and the big number
functions. -/
def code (op : ExactOp) : Code where
  symbol := op.symbol
  function := DivExact.lp64Function op
  callees := tests ++ match op with
    | .nat =>
      [(NatDivExact.lp64Identifiers.big, external (Contract.NatDivExact.family.entry .bigDivExact)),
        (NatArithRun.lp64InitializationIds.box, .function (.internal
          (Clight1.InitializationHeader.boxFunction LP64ClightContext.context
            NatArithRun.lp64InitializationIds)))]
    | .int =>
      ((IntArithClight.divisionIdentifiersOf LP64ClightContext.context).scalarToInt,
        .function (.internal IntArithRun.lp64ScalarToIntFunction)) ::
      (IntDivExact.lp64Big, external (Contract.IntDivExact.family.entry .intBigDivExact)) ::
      IntArith.int64ToInt
  contracts := DivExact.contracts op ++ Contract.registry
  dropped := op.dropped

/-- A program with the code has the program facts of the quotient (`DivExact.Slice`). -/
theorem slice {op : ExactOp} {program : CheckedProgram} (within : (code op).In program) :
    DivExact.Slice program op := by
  cases op with
  | nat =>
    exact {
      namesNodup := within.nodup
      isScalarMember := within.callee (.head _)
      unboxMember := ⟨true, within.callee (.tail _ (.head _))⟩
      bigMember := within.callee (.tail _ (.tail _ (.head _)))
      boxMember := within.callee (.tail _ (.tail _ (.tail _ (.head _)))) }
  | int =>
    exact {
      namesNodup := within.nodup
      isScalarMember := within.callee (.head _)
      unboxMember := ⟨true, within.callee (.tail _ (.head _))⟩
      scalarToIntMember := within.callee (.tail _ (.tail _ (.head _)))
      bigMember := within.callee (.tail _ (.tail _ (.tail _ (.head _))))
      int64ToIntMember := within.callee (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      boxMember := within.callee (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      bigInt64ToIntMember :=
        within.callee (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) }

/-- **The bodies of the exact quotients of `lean.h` implement their externs**, on small and on big
numbers, over the contracts of the big number functions. -/
@[inline_family all ExactOp.name]
theorem refines (op : ExactOp) : Refines (ExactOp.table.Step op) MpzTied (code op) where
  run := by
    intro program within ids runtime ghost entry route data contracts arguments state finalState
      result taken
    exact DivExact.clightCallRunAt (slice within) data.isScalar
      (contracts.mono fun _ member => List.mem_append_right _ member)
      (contracts.mono fun _ member => List.mem_append_left _ member) taken trivial
  foreign := by cases op <;> decide +kernel
  covered := by
    refine Sample.covers (by cases op <;> decide +kernel) (by cases op <;> decide +kernel)
      Sample.mpzTied ?_
    cases op with
    | nat =>
      obtain ⟨final, value, literal⟩ := Source.Model.natLiteral_exists Sample.state (0 / 0)
      exact ⟨[.tagged 0, .tagged 0, .tagged 0], final, value, ⟨0, 0, _, _, _, rfl, Sample.natZero,
        Sample.natZero, ⟨0, rfl⟩, literal⟩, by passes⟩
    | int =>
      obtain ⟨final, value, built⟩ := Source.Model.IntResult.exists Sample.state (0 / 0)
      exact ⟨[.tagged 0, .tagged 0, .tagged 0], final, value, ⟨0, 0, _, _, _, rfl, Sample.intZero,
        Sample.intZero, ⟨0, rfl⟩, built⟩, by passes⟩

end CertiLean.Tactic.Header.Inline.ExactDivision
