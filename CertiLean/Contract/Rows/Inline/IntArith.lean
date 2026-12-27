/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Contract.Rows.Int.ArithRoute

public import CertiLean.Contract.Rows.Inline.Row
public import CertiLean.Contract.Rows.Inline.Sample
public import CertiLean.Contract.Rows.Int.ArithCounted

/-!
# The claims of the `Int` arithmetic of `lean.h`

`lean_int_neg`, `lean_int_add`, `lean_int_sub`, `lean_int_mul`, `lean_int_div`, `lean_int_mod`,
`lean_int_ediv` and `lean_int_emod` are `static inline`: on small numbers they compute in the body,
on the others they call `lean_int_big_add` and its siblings, which `lean.h` declares only.
`refines` states for each that its body implements the source step of its extern on every list of
integers, small or big, over the contracts of the big number functions
(`Contract.IntArith.family`). The remainders return a big first argument itself when the second is
`0`, with one more reference, so their claims are at the tie with the reference counts (`Counted`);
the others are at the tie of the big numbers (`MpzTied`).
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.IntArith

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison (objectPointer)
open CertiLean.EmitC
open CertiLean.EmitC.IntArithClight (Kind)
open CertiLean.Tactic.Header.IntArithRun

/-- The extern of an operation. -/
def source (kind : Kind) : Lean.Name :=
  (intOp kind).name

/-- The definition of the external function of a contract of the family. -/
def external (slow : Contract.IntArith.Slow) : Clight.GlobDef :=
  .function (RuntimeHeaderClight.externalFundef LP64ClightContext.context
    (Contract.IntArith.family.entry slow).spec)

/-- `lean_int64_to_int` and what it calls: `lean_box` and `lean_big_int64_to_int`. -/
def int64ToInt : List (Clight.Ident × Clight.GlobDef) :=
  [(lp64Identifiers.int64ToInt, .function (.internal
      (IntArithClight.clight1Int64ToIntFunction objectPointer lp64Identifiers))),
    (lp64Identifiers.box, .function (.internal (Clight1.InitializationHeader.boxFunction
      LP64ClightContext.context NatArithRun.lp64InitializationIds))),
    (lp64Identifiers.bigInt64ToInt, external .int64ToInt)]

/-- The helpers of `lean.h` that the `Int` arithmetic calls, and `lean_big_int64_to_int`. -/
def helpers : List (Clight.Ident × Clight.GlobDef) :=
  [(lp64Identifiers.isScalar, .function (AdaptedHeader.isScalarFundef objectPointer)),
    (lp64Identifiers.scalarToInt64, .function (.internal lp64ScalarToInt64Function)),
    (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName,
      NatArithRun.unboxDefinition true)] ++ int64ToInt

/-- The C code of an operation: its body, the helpers, the big number function and, for the
divisions that read their arguments as `int`, `lean_scalar_to_int`. -/
def code (kind : Kind) : Code where
  symbol := kind.symbol
  function := lp64Function kind
  callees := helpers ++ (lp64Big kind, external (slow kind)) ::
    if kind.callsScalarToInt then
      [((IntArithClight.divisionIdentifiersOf LP64ClightContext.context).scalarToInt,
        .function (.internal lp64ScalarToIntFunction))]
    else []
  contracts := Contract.IntArith.family.entries ++ Contract.registry

/-- A program with the code has the program facts of the operation (`IntArithRun.SliceCore`). -/
theorem slice {kind : Kind} {program : CheckedProgram} (within : (code kind).In program) :
    SliceCore program kind where
  namesNodup := within.nodup
  isScalarMember := within.callee (.head _)
  scalarToInt64Member := within.callee (.tail _ (.head _))
  unboxMember := ⟨true, within.callee (.tail _ (.tail _ (.head _)))⟩
  int64ToIntMember := within.callee (.tail _ (.tail _ (.tail _ (.head _))))
  boxMember := within.callee (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  bigInt64ToIntMember := within.callee (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  bigMember := within.callee (List.mem_append_right helpers (.head _))
  scalarToIntMember calls := within.callee
    (List.mem_append_right helpers (.tail _ (by rw [calls]; exact .head _)))

/-- The invariant of a caller: a remainder may return its first argument with one more reference. -/
def tie : Kind → Tie
  | .division .tmod | .division .emod => Counted
  | _ => MpzTied

/-- **The bodies of the `Int` arithmetic of `lean.h` implement their externs**, on small and on big
numbers, over the contracts of the big number functions. -/
@[inline_family IntArithClight.Kind.all source]
theorem refines (kind : IntArithClight.Kind) :
    Refines (Source.Model.Prim (source kind)) (tie kind) (code kind) where
  run := by
    intro program within ids runtime ghost entry route data contracts arguments state finalState
      result taken
    have slice := slice within
    have layer : ContractLayer.Includes runtime ghost :=
      contracts.mono fun _ member => List.mem_append_right _ member
    have arithmetic : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost :=
      contracts.mono fun _ member => List.mem_append_left _ member
    cases builds : kind.builds
    · have same : tie kind = Counted := by
        rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;> first | rfl | cases builds
      rw [same]
      exact slice.withCountsCallRunAtRoute data.isScalar layer arithmetic taken trivial
    · have same : tie kind = MpzTied := by
        rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;> first | rfl | cases builds
      rw [same]
      exact clightCallRunAt (retained?_intOp kind builds)
        (Slice.returnsEval { toSliceCore := slice, builds } data.isScalar layer arithmetic
          route.framed)
        (fun _ _ _ _ relation tied preserved =>
          NatArithRun.mpzTied_reads Contract.IntArith.family relation tied preserved)
        (MpzTied.of_preservesExistingBlocks route.framed)
        (fun _ _ allocates _ _ _ _ _ relation tied extension laterNext preserved reading _ _ => by
          subst allocates
          exact NatArithRun.mpzTied_grows rfl relation tied extension laterNext preserved reading)
        taken trivial
  foreign := by rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;> decide +kernel
  covered := by
    refine Sample.covers
      (by rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;> decide +kernel)
      (by rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;> decide +kernel)
      (by rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _) <;>
        first | exact Sample.mpzTied | exact Sample.counted) ?_
    have zero := Sample.intZero
    obtain ⟨is, i, vs, reps, eval, passed⟩ : ∃ is i vs, Source.Model.IntReps Sample.state is vs ∧
        (intOp kind).eval is = some i ∧ Sample.Passed (code kind) vs := by
      rcases kind with _ | (_ | _ | _) | (_ | _ | _ | _)
      · exact ⟨[0], _, [.tagged 0], .cons zero .nil, rfl, by passes⟩
      all_goals
        exact ⟨[0, 0], _, [.tagged 0, .tagged 0], .cons zero (.cons zero .nil), rfl, by passes⟩
    obtain ⟨final, value, result⟩ := Source.Model.IntOp.Result.exists Sample.state reps eval
    exact ⟨vs, final, value, .intArith reps eval result, passed⟩

end CertiLean.Tactic.Header.Inline.IntArith
