/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.FieldArithmetic

/-!
# Releasing the result of arithmetic on constructor fields

The selected values determine a source equation in the order of the
actual calls. Only a remainder requires evidence of a nonzero denominator.
The represented naturals are unrestricted in size.
-/

@[expose] public section

namespace CertiLean.EmitC.ArithmeticChain.Fields

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open DirectCall (Slots)
open Contract (NatComparison)

local notation "byte" => ScalarClight.uint8Type

/-- Totality for every table of digits and every joint representation
of this constructor and any additional numerical input. -/
def Computes {B : Type} (i : Closing.Input) (q : Caller) (s : Slots (count q.param))
    (v : Values) (distinct : (v.reads.map (·.slot.field)).Nodup)
    (out : DigitTable → MemRep B) (result : B) : Prop :=
  ∀ d : DigitTable,
    let rt := chosenBase i.program d.ghost
    TotalCorrect (clightMemorySystem i.program rt i.function)
      ((inputs i.program d q.param s v distinct).atCalls (fun _ _ h => h))
      ((out d).outputs i.program rt) (fun _ => result)

variable {i : Closing.Input} {q : Caller} {v : Values} {s : Slots (count q.param)}
  {k h : NatArithClight.Kind} {fs : List Clight.Ident} {a b c : Nat}
  {test : NatComparison} {ids : NatCompareClight.Identifiers} {B : Type}

private theorem builds (one : NatArithRun.Slice i.program k)
    (u : NatArith.unrestricted k = true) (fresh : BuildsFresh k b) :
    OwnedNumber.Binary i.program Numbers.nat (NatArithRun.lp64Function k) a b
      ((NatArithRun.kindOp k).apply a b) :=
  OwnedNumber.natural one (Arithmetic.guard_of_unrestricted u a b)
    (by rintro rfl; exact fresh)

/-- A second arithmetic helper, followed by a decrement and object return. -/
theorem arithmetic (ok : Checked i q s object q.layout.tail k fs)
    (one : NatArithRun.Slice i.program k) (two : NatArithRun.Slice i.program h)
    (u : NatArith.unrestricted k = true) (w : NatArith.unrestricted h = true)
    (suffix : Suffix i.program i.function q.layout (NatArithRun.lp64Function h))
    (assigned : Assignment q v a b c)
    (view : B → Nat) (inj : Function.Injective view) (result : B)
    (first : BuildsFresh k b)
    (second : BuildsFresh h (q.layout.pick c ((NatArithRun.kindOp k).apply a b)))
    (eqn : view result =
      let mid := (NatArithRun.kindOp k).apply a b
      (NatArithRun.kindOp h).apply (q.layout.pick mid c) (q.layout.pick c mid)) :
    Computes i q s v assigned.distinct
      (fun d => DirectCall.projected (Numbers.output Numbers.nat d.ghost) view inj) result := by
  intro d
  refine DirectCall.totalWith ok.member ok.closed
    ((oneResult_chosenBase i.program d.ghost).externalsFunctional _ _)
    (inputs i.program d q.param s v assigned.distinct) (fun _ _ h => h)
    (DirectCall.projected (Numbers.output Numbers.nat d.ghost) view inj) result ?_
  rintro ⟨xs, m, _⟩ ⟨vs, selected, data⟩
  obtain ⟨_, _, _, _, _, _, _, latest, entry, stored, earlier, keep, other, _, run⟩ :=
    prepare ok assigned (builds (i := i) one u first) selected data
  have last := builds (i := i) (a := q.layout.pick ((NatArithRun.kindOp k).apply a b) c)
    two w second
  obtain ⟨out, final, _, value, steps⟩ := suffix.runSaved last entry stored earlier keep other latest
  exact ⟨out, final, _, value.trans (congrArg some eqn.symm), run.trans steps⟩

/-- A final comparison, followed by the same decrement and a byte return. -/
theorem comparison (ok : Checked i q s byte q.layout.test k fs)
    (one : NatArithRun.Slice i.program k) (u : NatArith.unrestricted k = true)
    (check : CheckTest i.program i.function q.layout test ids)
    (assigned : Assignment q v a b c)
    (result : Bool) (fresh : BuildsFresh k b)
    (eqn : NatCompare.natTest test (q.layout.pick ((NatArithRun.kindOp k).apply a b) c)
      (q.layout.pick c ((NatArithRun.kindOp k).apply a b)) = result) :
    Computes i q s v assigned.distinct (fun _ => BinaryTest.answer) result := by
  intro d
  refine DirectCall.totalWith ok.member ok.closed
    ((oneResult_chosenBase i.program d.ghost).externalsFunctional _ _)
    (inputs i.program d q.param s v assigned.distinct) (fun _ _ h => h) BinaryTest.answer result ?_
  rintro ⟨xs, m, _⟩ ⟨vs, selected, data⟩
  obtain ⟨_, _, _, _, _, _, _, latest, entry, stored, earlier, keep, other, _, run⟩ :=
    prepare ok assigned (builds (i := i) one u fresh) selected data
  have returned := check.runSaved entry stored earlier keep other latest
  rw [eqn] at returned
  obtain ⟨final, _, _, done⟩ := returned
  exact ⟨_, final, _, rfl, run.trans done⟩

/-- Lawful Boolean equality on an injective payload has exactly the result
of the natural comparison helper. -/
theorem booleanEqual {A : Type} [BEq A] [LawfulBEq A] {view : A → Nat}
    (inj : Function.Injective view) (x y : A) :
    NatCompare.natTest .eq (view x) (view y) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  change decide (view x = view y) = true ↔ _
  rw [decide_eq_true_eq, beq_iff_eq, inj.eq_iff]

end CertiLean.EmitC.ArithmeticChain.Fields
