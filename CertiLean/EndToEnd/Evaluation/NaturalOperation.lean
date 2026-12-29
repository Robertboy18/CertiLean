/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.NaturalCaller
public import CertiLean.EndToEnd.Evaluation.Arithmetic
public import CertiLean.EndToEnd.Evaluation.CompareResult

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
  · cases k <;> first | exact True.intro | contradiction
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
  let p := i.program
  let rt := chosenBase p MpzGhost.ofExtent
  intro xs m locals temps initial current u v entry frame left right x y latest
  obtain ⟨_, lx, rx⟩ := left
  obtain ⟨_, ly, ry⟩ := right
  have passed : EvalExprList (clightModel p rt) locals latest current
      [.variable l.first object, .variable l.second object] [object, object] [u, v] :=
    .cons (.lvalue (.local lx) rx) ((NumericField.canonical (k := .natural) x).cast_eq _)
      (.cons (.lvalue (.local ly) ry) ((NumericField.canonical (k := .natural) y).cast_eq _) .nil)
  have abi : fundefType (.internal (NatArithRun.lp64Function k)) =
      .function [object, object] object Clight.defaultCallingConvention := by
    cases k <;> rfl
  have args : Numbers.Args Numbers.nat MpzGhost.ofExtent m [u, v] [a, b] :=
    .cons x (.cons y .nil)
  have run := Arithmetic.naturalOutcome slice safe args frame.preserved
  rw [← eqn] at run
  obtain ⟨final, w, _, output, _, steps⟩ := DirectCall.finish (l := l.call)
    (owned := m.validBlock) (out := fun t w =>
      (Numbers.output Numbers.nat MpzGhost.ofExtent).holds t (view result) w)
    entry (.pointer _ _) ret.symm slice.namesNodup member absent
    abi dst passed (fun _ h => h) frame.allocated (frame.preserved.outside _) run
  exact ⟨w, final, output, _, .cons .sequence <| .cons .sequence <| .cons .sequence <|
    .cons .skipSequence steps⟩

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

/-- Both prepared operands remain readable through all comparison helpers. -/
private theorem stable {c : NatComparison} {m : Memory.State} {u : Value}
    (domain : c.domain = .nat) (h : Numbers.Reads Numbers.nat MpzGhost.ofExtent m u a) :
    BinaryTest.Stable c m u a := by
  intro t kept
  rw [domain]
  change (MpzGhost.ofExtent.natOf t u).map Int.ofNat = some _
  rw [show MpzGhost.ofExtent.natOf t u = some a from (h.preserved Numbers.extent.framed kept).value]
  rfl

/-- Finish a caller with a checked comparison of its last two operands. -/
theorem finishComparison {c : NatComparison} {ids : NatCompareClight.Identifiers}
    (domain : c.domain = .nat)
    (test : CompareBranch.Valid i.program i.function ⟨l.callee, l.tmp, l.dst⟩ c ids)
    (ret : i.function.returnType = byte) (result : Bool)
    (eqn : NatCompare.natTest c a b = result) :
    Finishes i l byte a b BinaryTest.answer result := by
  let rt := chosenBase i.program MpzGhost.ofExtent
  have scalar : IsScalarRuntimeLayer.Includes rt :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  intro xs m locals temps initial current u v entry frame left right x y latest
  obtain ⟨final, _, tr, steps⟩ := Test.finish test scalar (Code.registry _ _)
    (stable domain x) (stable domain y) entry frame
    ret left right latest
  rw [NatCompare.natTest_eq_test] at eqn
  rw [eqn] at steps
  exact ⟨_, final, rfl, tr, steps⟩

/-- Run the actual comparison and return its byte as the source Boolean. -/
theorem comparison {c : NatComparison} {ids : NatCompareClight.Identifiers}
    (ok : Comparison i l c ids) (a b : Nat) (value : l.setup.value b = b) (result : Bool)
    (eqn : NatCompare.natTest c (l.pick a b) (l.pick b a) = result) :
    Computes i l a b BinaryTest.answer result := by
  exact total ok.checked a b value _ result
    (finishComparison ok.domain ok.test (by rw [ok.checked.shape]; rfl) result eqn)

end CertiLean.EmitC.NaturalOperands
