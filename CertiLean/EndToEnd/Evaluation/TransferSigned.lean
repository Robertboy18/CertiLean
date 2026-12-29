/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.TransferRemainder

/-!
# Signed operations consuming an intermediate

This covers both signed division conventions and their remainders.
Only the intermediate may be returned with an extra reference.
-/

@[expose] public section

namespace CertiLean.EmitC.ArithmeticChain

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open OwnedNumber

variable {p : CheckedProgram} {l : Layout}

/-- Ordinary arithmetic is valid in either order. For a remainder the
first intermediate must supply the numerator, including at divisor zero. -/
theorem Transfer.signed {k : IntArithClight.Kind} {a b r : Int}
    (slice : IntArithRun.SliceCore p k)
    (allowed : k.builds = true ∨ l.reverse = false)
    (abi : fundefType (.internal (IntArithRun.lp64Function k)) =
      .function [object, object] object Clight.defaultCallingConvention)
    (eqn : (IntArithRun.intOp k).eval [l.pick a b, l.pick b a] = some r) :
    Transfer p Numbers.int (IntArithRun.lp64Function k) l a b r := by
  by_cases builds : k.builds = true
  · exact .ofBinary (OwnedNumber.signed slice builds abi eqn)
  have forward := allowed.resolve_left builds
  rcases k with _ | _ | op
  · exact absurd rfl builds
  · exact absurd rfl builds
  have quotient : op.quotient = false := by cases op <;> first | rfl | contradiction
  simp only [Layout.pick, forward, Bool.false_eq_true, ↓reduceIte] at eqn
  have eq : op.contract.apply a b = r := by cases op <;> exact Option.some.inj eqn
  subst r
  refine ⟨abi, ?_, ?_⟩
  · intro d m v n h
    rcases Contract.NatComparison.read_shape (c := .intEq) h.value with
      ⟨_, rfl, _⟩ | ⟨_, rfl⟩ <;> trivial
  intro d m x y left right
  have scalar : IsScalarRuntimeLayer.Includes (chosenBase p d.ghost) :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  have targets := slice.divisionTargets (Code.registry p d.ghost)
  have arithmetic := IntArith.contracts p d.ghost
  have names := IntArithRun.divisionNames_nodup op
  simp only [Layout.pick, forward, Bool.false_eq_true, ↓reduceIte, true_and]
  refine transferRemainder Contract.IntArith.family left right (zero := 0) ?_ ?_ ?_
    (IntRemainder.intRemainder_retainsApply op quotient names targets.isScalarTarget
      targets.bigTarget scalar arithmetic)
  · exact Contract.IntArith.intOf_tagged d.ghost m (i := 0) (by decide)
  · rintro rfl
    cases op <;> first | contradiction | exact Int.tmod_zero _ | exact Int.emod_zero _
  · intro built
    have effect : op.contract.effect x y = .built := by cases op <;> first | rfl | exact built
    exact OwnedNumber.ofInt (targets.callReturn names scalar arithmetic d.ghost_framed effect m
      fun later h => ⟨Contract.IntArith.family.admits_of_satisfiable ((reader d).ready later),
        (left.preserved d.ghost_framed h).value, (right.preserved d.ghost_framed h).value⟩)

end CertiLean.EmitC.ArithmeticChain
