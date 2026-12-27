/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Inline.Row
public import CertiLean.Contract.Rows.Inline.Sample
public import CertiLean.Contract.Rows.Nat.ArithCounted

/-!
# The claims of the `Nat` arithmetic of `lean.h`

`lean_nat_add`, `lean_nat_sub`, `lean_nat_mul`, `lean_nat_div`, `lean_nat_mod`, `lean_nat_land`,
`lean_nat_lor`, `lean_nat_lxor` and `lean_nat_shiftr` are `static inline`: on small numbers they
compute in the body, on the others they call `lean_nat_big_add` and its siblings, which `lean.h`
declares only. `refines` states for each that its body implements the source step of its extern on
every pair of numbers, small or big, over the contracts of the big number functions
(`Contract.NatArith.family`). A step of `Nat.shiftRight` needs a shift below `2 ^ 32` or the result
`0`, the pairs on which `lean_nat_big_shiftr` returns the Lean result.

The body of `lean_nat_mod` returns a big first argument itself when the second is `0`, with one more
reference, so its claim is at the tie with the reference counts (`Counted`); the others are at
`MpzTied`.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.NatArith

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.NatArithClight (Kind)
open CertiLean.Tactic.Header.NatArithRun

/-- The extern of an operation. -/
def source (kind : Kind) : Lean.Name :=
  (kindOp kind).source

/-- The C code of an operation: its body, the helpers of `lean.h` and the big number functions. -/
def code (kind : Kind) : Code where
  symbol := kind.symbol
  function := lp64Function kind
  callees :=
    (LP64ClightContext.sourceIdentifier NatCompareClight.isScalarName,
      .function (AdaptedHeader.isScalarFundef Contract.NatComparison.objectPointer)) ::
    (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName, unboxDefinition true) ::
    (LP64ClightContext.sourceIdentifier kind.bigName, .function
      (RuntimeHeaderClight.externalFundef LP64ClightContext.context
        (Contract.NatArith.family.entry (.big (kindOp kind))).spec)) ::
    (lp64LiteralIds.usizeToNat, .function (.internal
      (Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context lp64InitializationIds
        lp64LiteralIds))) ::
    (lp64InitializationIds.box, .function (.internal
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context
        lp64InitializationIds))) ::
    (lp64LiteralIds.bigUSizeToNat, .function
      (RuntimeHeaderClight.externalFundef LP64ClightContext.context
        (Contract.NatArith.family.entry .usizeToNat).spec)) ::
    lp64Overflow kind
  contracts := Contract.NatArith.family.entries ++ Contract.registry

/-- The invariant of a caller: `lean_nat_mod` may return an argument with one more reference. -/
def tie : Kind → Tie
  | .mod => Counted
  | _ => MpzTied

/-- A program with the code has the program facts of the operation (`NatArithRun.Slice`). -/
theorem slice {kind : Kind} {program : CheckedProgram} (within : (code kind).In program) :
    Slice program kind where
  namesNodup := within.nodup
  isScalarMember := within.callee (.head _)
  unboxMember := ⟨true, within.callee (.tail _ (.head _))⟩
  bigMember := within.callee (.tail _ (.tail _ (.head _)))
  usizeToNatMember := within.callee (.tail _ (.tail _ (.tail _ (.head _))))
  boxMember := within.callee (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  bigUSizeToNatMember := within.callee (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  overflowMember := by
    rintro rfl
    exact within.callee (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))

/-- Every operation has a covered call on the two zeros. -/
theorem covered (kind : Kind) :
    Covers (Source.Model.Prim (source kind)) (tie kind) (code kind) := by
  refine Sample.covers (by cases kind <;> decide +kernel) (by cases kind <;> decide +kernel)
    (by cases kind <;> first | exact Sample.mpzTied | exact Sample.counted) ?_
  obtain ⟨final, value, literal⟩ := Source.Model.natLiteral_exists Sample.state 0
  have zero := Sample.natZero
  refine ⟨[.tagged 0, .tagged 0], final, value, ?_, by cases kind <;> passes⟩
  cases kind
  · exact .natAdd zero zero literal
  · exact .natSub zero zero literal
  · exact .natDiv zero zero literal
  · exact .natMod zero zero literal
  · exact .natMul zero zero literal
  · exact .natLand zero zero literal
  · exact .natLor zero zero literal
  · exact .natXor zero zero literal
  · exact .natShiftRight zero zero (.inl (by decide)) literal

/-- **The bodies of the `Nat` arithmetic of `lean.h` implement their externs**, on small and on big
numbers, over the contracts of the big number functions. -/
@[inline_family Kind.all source]
theorem refines (kind : Kind) :
    Refines (Source.Model.Prim (source kind)) (tie kind) (code kind) where
  run := by
    intro program within ids runtime ghost entry route data contracts arguments state finalState
      result taken
    have slice := slice within
    have arithmetic : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost :=
      contracts.mono fun _ member => List.mem_append_left _ member
    have layer : ContractLayer.Includes runtime ghost :=
      contracts.mono fun _ member => List.mem_append_right _ member
    by_cases remainder : kind = .mod
    · subst remainder
      obtain ⟨_, _, rfl⟩ := NatRemainder.prim_natMod_arguments taken
      exact natMod_withCountsCallRunAt
        (slice.modReturns data.isScalar layer arithmetic route.framed)
        (slice.retainsApply data.isScalar arithmetic) taken trivial
    · have stepped : (kindOp kind).Stepped := by
        cases kind <;> first | exact absurd rfl remainder | simp [Contract.NatArith.Stepped, kindOp]
      have same : tie kind = MpzTied := by
        cases kind <;> first | exact absurd rfl remainder | rfl
      obtain ⟨_, _, rfl⟩ := arguments_of_prim stepped taken
      rw [same]
      exact clightCallRunAt stepped
        (slice.returnsApply data.isScalar layer arithmetic route.framed remainder)
        (fun _ _ _ _ relation tied preserved =>
          mpzTied_reads Contract.NatArith.family relation tied preserved)
        (MpzTied.of_preservesExistingBlocks route.framed)
        (fun _ _ allocates _ _ _ _ _ relation tied extension laterNext preserved reading _ _ => by
          subst allocates
          exact mpzTied_grows rfl relation tied extension laterNext preserved reading)
        taken trivial
  foreign := by cases kind <;> decide +kernel
  covered := covered kind

/-- The calls of `Nat.modCore`: those of `Nat.mod`, with the value of `Nat.modCore`. -/
def ModCoreStep : Step := fun arguments state finalState result =>
  ∃ a b v w, arguments = [v, w] ∧ Source.Model.NatRep state a v ∧ Source.Model.NatRep state b w ∧
    Source.Model.NatModResult v w state (Nat.modCore a b) finalState result

/-- These calls are calls of `Nat.modCore`. -/
theorem ModCoreStep.within : ModCoreStep.Within (.calls Nat.modCore) := by
  rintro _ state finalState result wellFormed ⟨a, b, v, w, rfl, first, second, returned⟩
  refine ⟨a, v, _, rfl, .inr first, b, w, _, rfl, .inr second, rfl, ?_⟩
  show Source.Model.NatRep finalState (Nat.modCore a b) result
  unfold Source.Model.NatModResult at returned
  split at returned
  · next address kept =>
    obtain ⟨rfl, step⟩ := returned
    unfold Source.Model.natModRetained? at kept
    split at kept
    · cases kept
      obtain rfl : b = 0 := second.unique (.small (by decide))
      rw [Nat.modCore_eq_mod, Nat.mod_zero]
      obtain ⟨-, same⟩ | ⟨large, _, object, same, found, payload⟩ := first
      · cases same
      · cases same
        cases step with
        | heap lookup =>
          cases lookup.symm.trans found
          exact .inr ⟨large, _, object.withReferences (object.header.references.increment 1), rfl,
            by simp [CertiLean.Runtime.State.replaceObject], payload⟩
    · cases kept
  · exact (Source.Model.natLiteral_frame wellFormed.heapBelowNext returned).1

/-- `Nat.modCore` has the C function of `Nat.mod` and its value (`Nat.modCore_eq_mod`). -/
@[inline_row Nat.modCore]
theorem modCore_refines :
    Refines (.of _ ModCoreStep ModCoreStep.within) Counted (code .mod) :=
  (refines .mod).mono
    (fun ⟨a, b, _, _, same, first, second, returned⟩ => by
      subst same
      exact .natMod first second (Nat.modCore_eq_mod a b ▸ returned))
    (by
      obtain ⟨state, value, literal⟩ := Source.Model.natLiteral_exists Sample.state 0
      exact Sample.covers (by decide +kernel) (by decide +kernel) Sample.counted
        ⟨[.tagged 0, .tagged 0], state, value, ⟨0, 0, .tagged 0, .tagged 0, rfl, Sample.natZero,
          Sample.natZero, by rw [Nat.modCore_eq_mod]; exact literal⟩, by passes⟩)

end CertiLean.Tactic.Header.Inline.NatArith
