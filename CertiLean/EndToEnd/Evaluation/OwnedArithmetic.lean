/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.OwnedNumber

/-!
# Binary arithmetic with owned results

A certificate for a primitive supplies its Clight type and its behavior
on every pair of represented operands. The operations here build their
results. A remainder by zero can retain an input and requires a separate
rule for the corresponding reference count.
-/

@[expose] public section

namespace CertiLean.EmitC.OwnedNumber

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline Tactic.Header.Inline.Numbers
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement

variable {p : CheckedProgram} {A : Type}

/-- Inputs need not be distinct. A fresh heap result is disjoint from
both of them and from the caller's locals. -/
structure Binary (p : CheckedProgram) (e : Codec A) (fn : Clight.Function)
    (a b result : A) : Prop where
  abi : fundefType (.internal fn) =
    .function [object, object] object Clight.defaultCallingConvention
  cast : ∀ {d : DigitTable} {m v n}, Reads e d.ghost m v n → Scalar.CanonicalFor object v
  run : ∀ {d : DigitTable} {m x y}, Reads e d.ghost m x a → Reads e d.ghost m y b →
    Builds p d fn [x, y] m e result

/-- With a nonzero denominator, the remainder never retains the numerator. -/
private theorem modBuilt {g : MpzGhost} {m : Memory.State} {x y : Value} {n : Nat}
    (right : Reads nat g m y n) (nz : n ≠ 0) :
    Contract.NatArith.mod.effect x y = .built := by
  change Contract.Effect.remainder x y = .built
  unfold Contract.Effect.remainder
  split
  · split
    · rename_i zero
      subst_vars
      exact absurd (Option.some.inj (right.value.symm.trans
        (MpzGhost.natOf_taggedWord g m (n := 0) (by decide)))) nz
    · rfl
  · rfl

/-- A natural operation obeying the runtime guard and building a result. -/
theorem natural {k : NatArithClight.Kind} {a b : Nat}
    (slice : NatArithRun.Slice p k)
    (safe : (NatArithRun.kindOp k).Guard a b) (positive : k = .mod → b ≠ 0) :
    Binary p nat (NatArithRun.lp64Function k) a b ((NatArithRun.kindOp k).apply a b) := by
  refine ⟨by cases k <;> rfl, ?_, ?_⟩
  · intro d m v n h
    rcases Contract.NatComparison.natOf_shape h.value with ⟨_, rfl, _, _⟩ | ⟨_, rfl⟩ <;> trivial
  intro d m x y left right
  have scalar : IsScalarRuntimeLayer.Includes (chosenBase p d.ghost) :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  have layer := Code.registry p d.ghost
  have contracts := NatArith.contracts p d.ghost
  have reads : ∀ t, m.PreservesExistingBlocks t →
      Contract.NatArith.family.Admits d.ghost t ∧
      d.ghost.natOf t x = some a ∧ d.ghost.natOf t y = some b :=
    fun t h => ⟨Contract.NatArith.family.admits_of_satisfiable ((reader d).ready t),
      (left.preserved d.ghost_framed h).value, (right.preserved d.ghost_framed h).value⟩
  apply ofNat
  by_cases mod : k = .mod
  · subst k
    exact slice.modReturns scalar layer contracts d.ghost_framed m
      (modBuilt right (positive rfl)) reads
  exact slice.returnsApply scalar layer contracts d.ghost_framed mod m safe reads

/-- All signed binary operations that build their result, including both
division conventions even when the denominator is zero. -/
theorem signed {k : IntArithClight.Kind} {a b r : Int}
    (slice : IntArithRun.SliceCore p k) (builds : k.builds = true)
    (abi : fundefType (.internal (IntArithRun.lp64Function k)) =
      .function [object, object] object Clight.defaultCallingConvention)
    (eqn : (IntArithRun.intOp k).eval [a, b] = some r) :
    Binary p int (IntArithRun.lp64Function k) a b r := by
  refine ⟨abi, ?_, ?_⟩
  · intro d m v n h
    rcases Contract.NatComparison.read_shape (c := .intEq) h.value with
      ⟨_, rfl, _⟩ | ⟨_, rfl⟩ <;> trivial
  intro d m x y left right
  have scalar : IsScalarRuntimeLayer.Includes (chosenBase p d.ghost) :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  have targets : IntArithRun.Slice p k := ⟨slice, builds⟩
  have reads : Args int d.ghost m [x, y] [a, b] := .cons left (.cons right .nil)
  exact ofInt (targets.returnsEval scalar (Code.registry p d.ghost) (IntArith.contracts p d.ghost)
    d.ghost_framed m eqn fun t h =>
      ⟨Contract.IntArith.family.admits_of_satisfiable ((reader d).ready t),
        reads.values d.ghost_framed h⟩)

end CertiLean.EmitC.OwnedNumber
