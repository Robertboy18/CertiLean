/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.LiteralOperands
public import CertiLean.EndToEnd.Evaluation.ForwardingTest

/-!
# Arithmetic and predicates on a literal and a parameter

The first operation always builds a natural. A second operation can
return another natural or a comparison byte. A comparison can itself be
called by an outer wrapper with unused parameters.
-/

@[expose] public section

namespace CertiLean.EmitC.ArithmeticChain.LiteralOperands

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open CertiLean.Runtime.Header.Inline
open Tactic.Header Tactic.Header.Inline
open Tactic.Header.Inline.ObjectBody (object)
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement CompareBranch
open Contract (NatComparison)
open DirectCall (Slots)

local notation "byte" => ScalarClight.uint8Type

variable {i j : Closing.Input} {q : Caller} {single : Bool}
  {k h : NatArithClight.Kind} {fs : List Clight.Ident} {B : Type}
  {c : NatComparison} {ids : NatCompareClight.Identifiers}

/-- The value given to the final operation by the first call. -/
def Caller.value (q : Caller) (k : NatArithClight.Kind) (a : Nat) : Nat :=
  (NatArithRun.kindOp k).apply (q.pick a q.lit.value.toNat) (q.pick q.lit.value.toNat a)

/-- A first call satisfying the required guard and freshness condition. -/
private theorem initial (slice : NatArithRun.Slice i.program k)
    (unrestricted : NatArith.unrestricted k = true) (a : Nat)
    (fresh : BuildsFresh k (q.pick q.lit.value.toNat a)) :
    OwnedNumber.Binary i.program Numbers.nat (NatArithRun.lp64Function k)
      (q.pick a q.lit.value.toNat) (q.pick q.lit.value.toNat a) (q.value k a) :=
  OwnedNumber.natural slice (Arithmetic.guard_of_unrestricted unrestricted _ _)
    (by rintro rfl; exact fresh)

/-- A call for every table of digits with all selected input naturals
represented simultaneously in the starting heap. -/
def Computes (i : Closing.Input) (s : Slots (count single)) (a b : Nat)
    (out : DigitTable → MemRep B) (result : B) : Prop :=
  ∀ d : DigitTable,
    let rt := chosenBase i.program d.ghost
    TotalCorrect (clightMemorySystem i.program rt i.function)
      ((inputs i.program d s a b).atCalls (fun _ _ h => h))
      ((out d).outputs i.program rt) (fun _ => result)

variable {s : Slots (count single)}

/-- A second arithmetic helper, the checked decrement and an object return. -/
theorem arithmetic (ok : Checked i q single s object q.layout.tail k fs)
    (one : NatArithRun.Slice i.program k) (two : NatArithRun.Slice i.program h)
    (u : NatArith.unrestricted k = true) (v : NatArith.unrestricted h = true)
    (suffix : Suffix i.program i.function q.layout (NatArithRun.lp64Function h))
    (a b : Nat) (view : B → Nat) (inj : Function.Injective view) (result : B)
    (first : BuildsFresh k (q.pick q.lit.value.toNat a))
    (second : BuildsFresh h (q.layout.pick (q.other single b) (q.value k a)))
    (eqn : view result =
      let mid := q.value k a
      let other := q.other single b
      (NatArithRun.kindOp h).apply (q.layout.pick mid other) (q.layout.pick other mid)) :
    Computes i s a b
      (fun d => DirectCall.projected (Numbers.output Numbers.nat d.ghost) view inj) result := by
  intro d
  refine DirectCall.totalWith ok.member ok.closed
    ((oneResult_chosenBase i.program d.ghost).externalsFunctional _ _)
    (inputs i.program d s a b) (fun _ _ h => h)
    (DirectCall.projected (Numbers.output Numbers.nat d.ghost) view inj) result ?_
  rintro ⟨xs, m, _⟩ ⟨vs, selected, args⟩
  obtain ⟨_, _, _, _, _, _, _, latest, entry, stored, earlier, keep, other, _, run⟩ :=
    prepare ok (initial (i := i) one u a first) selected args
  have last := OwnedNumber.natural two
    (a := q.layout.pick (q.value k a) (q.other single b))
    (b := q.layout.pick (q.other single b) (q.value k a))
    (Arithmetic.guard_of_unrestricted v _ _) (by rintro rfl; exact second)
  obtain ⟨w, final, _, value, steps⟩ := suffix.run last entry stored earlier keep other latest
  exact ⟨w, final, _, value.trans (congrArg some eqn.symm), run.trans steps⟩

/-- The comparison executed in the worker keeps every block present
at entry, including the locals of any enclosing call. -/
theorem run {m : Memory.State} {xs vs : List Value} {d : DigitTable}
    (ok : Checked i q single s byte q.layout.test k fs)
    (one : NatArithRun.Slice i.program k) (u : NatArith.unrestricted k = true)
    (test : CheckTest i.program i.function q.layout c ids)
    (a b : Nat) (result : Bool) (fresh : BuildsFresh k (q.pick q.lit.value.toNat a))
    (eqn : NatCompare.natTest c (q.layout.pick (q.value k a) (q.other single b))
      (q.layout.pick (q.other single b) (q.value k a)) = result)
    (select : s.Selects xs vs)
    (args : Numbers.Args Numbers.nat d.ghost m vs (Pair.operands single a b)) :
    ForwardingTest.RunWith d.ghost i xs m result := by
  obtain ⟨_, _, _, _, _, _, _, latest, entry, stored, earlier, keep, other, _, steps⟩ :=
    prepare ok (initial (i := i) one u a fresh) select args
  have tail := test.run entry stored earlier keep other latest
  rw [eqn] at tail
  obtain ⟨final, kept, _, done⟩ := tail
  exact ⟨final, kept, _, steps.trans done⟩

/-- A comparison ending the source function itself. -/
theorem comparison (ok : Checked i q single s byte q.layout.test k fs)
    (one : NatArithRun.Slice i.program k) (u : NatArith.unrestricted k = true)
    (test : CheckTest i.program i.function q.layout c ids)
    (a b : Nat) (result : Bool) (fresh : BuildsFresh k (q.pick q.lit.value.toNat a))
    (eqn : NatCompare.natTest c (q.layout.pick (q.value k a) (q.other single b))
      (q.layout.pick (q.other single b) (q.value k a)) = result) :
    Computes i s a b (fun _ => BinaryTest.answer) result := by
  intro d
  refine DirectCall.totalWith ok.member ok.closed
    ((oneResult_chosenBase i.program d.ghost).externalsFunctional _ _)
    (inputs i.program d s a b) (fun _ _ h => h) BinaryTest.answer result ?_
  rintro ⟨xs, m, _⟩ ⟨vs, selected, args⟩
  obtain ⟨final, _, _, done⟩ := run ok one u test a b result fresh eqn selected args
  exact ⟨_, final, _, rfl, done⟩

/-- Both worker operands, in the worker's original parameter order. -/
def both : Slots 2 := ⟨2, [0, 1], rfl, by decide, by decide⟩

/-- An outer wrapper can omit unused arguments when calling a binary
comparison worker. The full original telescope is retained. -/
theorem forward {outer : DirectCall.Layout} {slots : Slots 2}
    (ok : Checked j q false both byte q.layout.test k fs)
    (one : NatArithRun.Slice j.program k) (u : NatArith.unrestricted k = true)
    (test : CheckTest j.program j.function q.layout c ids)
    (wrapper : ForwardingTest.Checked i j outer slots fs)
    (a b : Nat) (result : Bool) (fresh : BuildsFresh k (q.pick q.lit.value.toNat a))
    (eqn : NatCompare.natTest c (q.layout.pick (q.value k a) b)
      (q.layout.pick b (q.value k a)) = result) :
    Computes (single := false) i slots a b (fun _ => BinaryTest.answer) result := by
  intro d
  refine DirectCall.totalWith wrapper.member wrapper.closed
    ((oneResult_chosenBase i.program d.ghost).externalsFunctional _ _)
    (inputs (single := false) i.program d slots a b) (fun _ _ h => h)
    BinaryTest.answer result ?_
  rintro ⟨xs, m, _⟩ ⟨vs, selected, args⟩
  obtain ⟨x, y, rfl, first, second⟩ := Numbers.Args.pair args
  have op := initial (i := j) one u a fresh
  refine ForwardingTest.returnsWith wrapper selected ?_ ?_
  · intro v member
    rcases List.mem_cons.mp member with rfl | ys
    · exact op.cast first
    obtain rfl := List.mem_singleton.mp ys
    exact op.cast second
  intro body kept
  exact run (d := d) ok one u test a b result fresh eqn
    (vs := [x, y]) ⟨rfl, rfl⟩
    (.cons (first.preserved d.ghost_framed kept) (.cons (second.preserved d.ghost_framed kept) .nil))

end CertiLean.EmitC.ArithmeticChain.LiteralOperands
