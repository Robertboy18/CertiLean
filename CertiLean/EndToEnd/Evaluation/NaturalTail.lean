/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.NumberOperation

/-!
# Natural operations on two prepared caller locals

These rules require the two reads and the arithmetic guard, independently
of how the actual caller obtained the operands. Comparison wrappers can
also use the stronger statement that preserves all earlier blocks.
-/

@[expose] public section

namespace CertiLean.EmitC.NumberOperation

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open Contract (NatComparison)

local notation "byte" => ScalarClight.uint8Type

variable {i : Closing.Input} {op : Test} {lhs rhs : Clight.Ident}
  {k : NatArithClight.Kind} {a b : Nat} {B : Type}

/-- Finish the arithmetic call in its current frame. The caller releases
only its locals, preserving the returned number in the final heap. -/
theorem naturalArithmetic (slice : NatArithRun.Slice i.program k)
    (member : (op.dec, .function (.internal (NatArithRun.lp64Function k))) ∈
      i.program.input.definitions)
    (absent : op.dec ∉ (i.function.parameters ++ i.function.variables).map Prod.fst)
    (dst : (op.dst, object) ∈ i.function.parameters ++ i.function.variables)
    (ret : i.function.returnType = object)
    (safe : (NatArithRun.kindOp k).Guard a b)
    (view : B → Nat) (inj : Function.Injective view) (result : B)
    (eqn : view result = (NatArithRun.kindOp k).apply a b) :
    Finishes i op lhs rhs object .natural a b
      (DirectCall.projected (Numbers.output Numbers.nat MpzGhost.ofExtent) view inj) result := by
  have abi : fundefType (.internal (NatArithRun.lp64Function k)) =
      .function [object, object] object Clight.defaultCallingConvention := by
    cases k <;> rfl
  intro xs m locals temps initial current u v entry frame first second x y latest
  refine NumberOperation.arithmetic (kind := .natural)
    (t := op) (left := lhs) (right := rhs)
    slice.namesNodup member absent dst ret abi a b view inj result ?_
    entry frame first second x y latest
  intro vs base now inputs kept
  rw [eqn]
  exact Arithmetic.naturalOutcome slice safe inputs kept

/-- Both prepared operands remain readable through all comparison helpers. -/
private theorem stable {c : NatComparison} {m : Memory.State} {u : Value}
    (domain : c.domain = .nat) (h : Numbers.Reads Numbers.nat MpzGhost.ofExtent m u a) :
    BinaryTest.Stable c m u a := by
  intro t kept
  rw [domain]
  change (MpzGhost.ofExtent.natOf t u).map Int.ofNat = some _
  rw [show MpzGhost.ofExtent.natOf t u = some a from (h.preserved Numbers.extent.framed kept).value]
  rfl

/-- A comparison returns its byte and preserves the heap, including
any enclosing wrapper that will consume this byte. -/
theorem returnComparison {c : NatComparison} {ids : NatCompareClight.Identifiers}
    (domain : c.domain = .nat)
    (test : CompareBranch.Valid i.program i.function op c ids)
    (ret : i.function.returnType = byte) (result : Bool)
    (eqn : NatCompare.natTest c a b = result) :
    let p := i.program
    let rt := chosenBase p MpzGhost.ofExtent
    ∀ {xs m locals temps initial current u v},
      Laws.Clight1FunctionEntry p rt i.function xs m locals temps initial →
      Memory.ActiveLocals p rt locals m current →
      Reads p rt locals current lhs u → Reads p rt locals current rhs v →
      Numbers.Reads Numbers.nat MpzGhost.ofExtent m u a →
      Numbers.Reads Numbers.nat MpzGhost.ofExtent m v b →
      ∀ latest, Returns p rt i.function locals m (tail op lhs rhs byte) latest current
        result.toUInt8 := by
  let rt := chosenBase i.program MpzGhost.ofExtent
  have scalar : IsScalarRuntimeLayer.Includes rt :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  intro _ _ xs m locals temps initial current u v entry frame left right x y latest
  have done := Test.finish test scalar (Code.registry _ _) (stable domain x)
    (stable domain y) entry frame ret left right latest
  rw [NatCompare.natTest_eq_test] at eqn
  rw [eqn] at done
  exact done

/-- Finish a caller with a checked comparison of its last two operands. -/
theorem naturalComparison {c : NatComparison} {ids : NatCompareClight.Identifiers}
    (domain : c.domain = .nat)
    (test : CompareBranch.Valid i.program i.function op c ids)
    (ret : i.function.returnType = byte) (result : Bool)
    (eqn : NatCompare.natTest c a b = result) :
    Finishes i op lhs rhs byte .natural a b BinaryTest.answer result := by
  intro xs m locals temps initial current u v entry frame left right x y latest
  obtain ⟨final, _, tr, steps⟩ := returnComparison (lhs := lhs) (rhs := rhs) domain test ret
    result eqn entry frame left right x y latest
  exact ⟨_, final, rfl, tr, steps⟩

end CertiLean.EmitC.NumberOperation
