/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.NaturalCaller
public import CertiLean.EndToEnd.Evaluation.NaturalTail

/-!
# Arithmetic and predicates on prepared operands

Link the final call to the selected MPZ contracts in this program. The
proof accounts for effects such as retaining a numerator on remainder
by zero. Right shifts are accepted with a checked literal exponent.
-/

@[expose] public section

namespace CertiLean.EmitC.NaturalOperands

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open Contract (NatComparison)

local notation "byte" => ScalarClight.uint8Type

/-- The exponent is bounded only when a literal is the second operand. -/
def Setup.literal : Setup → Bool
  | .direct _ | .projected _ _ => true
  | .pair _ _ _ => false

/-- The header slice and actual caller agree on the arithmetic symbol,
its two object arguments and its result. -/
structure Operation (i : Closing.Input) (l : Layout) (k : NatArithClight.Kind)
    (fs : List Clight.Ident) : Prop where
  checked : Checked i l object fs
  slice : NatArithRun.Slice i.program k
  member : (l.callee, .function (.internal (NatArithRun.lp64Function k))) ∈
    i.program.input.definitions
  absent : l.callee ∉ (i.function.parameters ++ i.function.variables).map Prod.fst
  dst : (l.dst, object) ∈ i.function.parameters ++ i.function.variables
  allowed : NatArith.unrestricted k = true ∨ l.reverse = false ∧ l.setup.literal = true

variable {i : Closing.Input} {l : Layout} {fs : List Clight.Ident}
  {k : NatArithClight.Kind} {a b : Nat} {B : Type}

/-- The ordinary arithmetic operations support all inputs. For a right
shift the exponent is the actual 32-bit literal checked in the caller. -/
theorem Operation.guard (ok : Operation i l k fs) (value : l.setup.value b = b) :
    (NatArithRun.kindOp k).Guard (l.pick a b) (l.pick b a) := by
  rcases ok.allowed with free | ⟨order, lit⟩
  · exact Arithmetic.guard_of_unrestricted free _ _
  have small : l.pick b a < 2 ^ 32 := by
    simp only [Layout.pick, order, Bool.false_eq_true, ite_false]
    rw [← value]
    cases hs : l.setup with
    | direct c | projected _ c => exact c.value.toNat_lt
    | pair _ _ _ => rw [hs] at lit; contradiction
  cases k <;> first | exact True.intro | exact .inl small

/-- Finish the arithmetic call in its current frame. The caller releases
only its locals, preserving the returned number in the final heap. -/
theorem finishArithmetic (slice : NatArithRun.Slice i.program k)
    (member : (l.callee, .function (.internal (NatArithRun.lp64Function k))) ∈
      i.program.input.definitions)
    (absent : l.callee ∉ (i.function.parameters ++ i.function.variables).map Prod.fst)
    (dst : (l.dst, object) ∈ i.function.parameters ++ i.function.variables)
    (ret : i.function.returnType = object)
    (safe : (NatArithRun.kindOp k).Guard a b)
    (view : B → Nat) (inj : Function.Injective view) (result : B)
    (eqn : view result = (NatArithRun.kindOp k).apply a b) :
    Finishes i l object a b
      (DirectCall.projected (Numbers.output Numbers.nat MpzGhost.ofExtent) view inj) result := by
  intro xs m locals temps initial current u v entry frame first second x y latest
  exact NumberOperation.naturalArithmetic (op := ⟨l.callee, l.tmp, l.dst⟩)
    (lhs := l.first) (rhs := l.second) slice member absent dst ret safe view inj result eqn
    entry frame first second x y latest

/-- Interpret the arithmetic result through a checked injective source view. -/
theorem arithmetic (ok : Operation i l k fs) (a b : Nat) (value : l.setup.value b = b)
    (view : B → Nat) (inj : Function.Injective view) (result : B)
    (eqn : view result = (NatArithRun.kindOp k).apply (l.pick a b) (l.pick b a)) :
    Computes i l a b
      (DirectCall.projected (Numbers.output Numbers.nat MpzGhost.ofExtent) view inj) result :=
  total ok.checked a b value _ result
    (finishArithmetic ok.slice ok.member ok.absent ok.dst (by rw [ok.checked.shape]; rfl)
      (ok.guard value) view inj result eqn)

/-- The declaration returns the byte from a comparison of natural numbers. -/
structure Comparison (i : Closing.Input) (l : Layout) (c : NatComparison)
    (ids : NatCompareClight.Identifiers) : Prop where
  checked : Checked i l byte [l.callee, ids.compare]
  domain : c.domain = .nat
  test : CompareBranch.Valid i.program i.function ⟨l.callee, l.tmp, l.dst⟩ c ids

/-- A comparison returns its byte and preserves the heap, including
any enclosing wrapper that will consume this byte. -/
theorem returnComparison {c : NatComparison} {ids : NatCompareClight.Identifiers}
    (domain : c.domain = .nat)
    (test : CompareBranch.Valid i.program i.function ⟨l.callee, l.tmp, l.dst⟩ c ids)
    (ret : i.function.returnType = byte) (result : Bool)
    (eqn : NatCompare.natTest c a b = result) :
    let p := i.program
    let rt := chosenBase p MpzGhost.ofExtent
    ∀ {xs m locals temps initial current u v},
      Laws.Clight1FunctionEntry p rt i.function xs m locals temps initial →
      Memory.ActiveLocals p rt locals m current →
      Reads p rt locals current l.first u → Reads p rt locals current l.second v →
      Numbers.Reads Numbers.nat MpzGhost.ofExtent m u a →
      Numbers.Reads Numbers.nat MpzGhost.ofExtent m v b →
      ∀ latest, Returns p rt i.function locals m (l.tail byte) latest current result.toUInt8 := by
  intro _ _ xs m locals temps initial current u v entry frame first second x y latest
  exact NumberOperation.returnComparison (lhs := l.first) (rhs := l.second) domain test ret result eqn
    entry frame first second x y latest

/-- Finish a caller with a checked comparison of its last two operands. -/
theorem finishComparison {c : NatComparison} {ids : NatCompareClight.Identifiers}
    (domain : c.domain = .nat)
    (test : CompareBranch.Valid i.program i.function ⟨l.callee, l.tmp, l.dst⟩ c ids)
    (ret : i.function.returnType = byte) (result : Bool)
    (eqn : NatCompare.natTest c a b = result) :
    Finishes i l byte a b BinaryTest.answer result := by
  intro xs m locals temps initial current u v entry frame first second x y latest
  exact NumberOperation.naturalComparison (lhs := l.first) (rhs := l.second) domain test ret
    result eqn entry frame first second x y latest

/-- Run the actual comparison and return its byte as the source Boolean. -/
theorem comparison {c : NatComparison} {ids : NatCompareClight.Identifiers}
    (ok : Comparison i l c ids) (a b : Nat) (value : l.setup.value b = b) (result : Bool)
    (eqn : NatCompare.natTest c (l.pick a b) (l.pick b a) = result) :
    Computes i l a b BinaryTest.answer result := by
  exact total ok.checked a b value _ result
    (finishComparison ok.domain ok.test (by rw [ok.checked.shape]; rfl) result eqn)

end CertiLean.EmitC.NaturalOperands
