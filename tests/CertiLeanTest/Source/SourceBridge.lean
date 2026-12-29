/- Released under Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Source.Claim
import CertiLean.Tactic.Axioms
import CertiLeanTest.Source.ReturnOrLoop

/-!
# A proposed bridge from a contract to a Lean definition

Keep the same compiled system and decoding relation. On a specified domain,
a single-valued contract can identify the source result. Progress remains a
separate proof. Nothing here inspects or unfolds a partial or opaque body.
-/

namespace CertiLeanTest.Source.SourceBridge

open CertiLean.Source.Claim

variable {A B X Q Y : Type} {S : StepSystem X Q Y} {I : Inputs A X} {O : Outputs X B Y}
  {D : A → Prop} {R : A → B → Prop} {f : A → B}

/-- Retain every representation of every input satisfying the precondition. -/
def onDomain (I : Inputs A X) (D : A → Prop) : Inputs {a // D a} X where
  Rep a x := I.Rep a.val x
  covers a := I.covers a.val

/-- What the implementation must establish about every completed run.
This leaves open whether a run can get stuck or diverge. -/
def Respects (S : StepSystem X Q Y) (I : Inputs A X) (O : Outputs X B Y)
    (D : A → Prop) (R : A → B → Prop) : Prop :=
  ∀ a, D a → ∀ x, I.Rep a x → ∀ y, S.Run x y → ∃ b, O.Rep x b y ∧ R a b

/-- A checked source law and a unique result suffice for partial correctness. -/
theorem partialOn (runs : Respects S I O D R)
    (unique : ∀ a, D a → ∀ b c, R a b → R a c → b = c)
    (law : ∀ a, D a → R a (f a)) :
    PartialCorrect S.Run (onDomain I D) O (fun a => f a.val) := by
  intro a x hx y run
  obtain ⟨b, output, fact⟩ := runs a.val a.property x hx y run
  rw [unique a.val a.property b _ fact (law a.val a.property)] at output
  exact output

/-- The converse uses input coverage and a terminating run. A vacuous
finite-run contract cannot give us a source equation. -/
theorem totalOn_iff (runs : Respects S I O D R)
    (unique : ∀ a, D a → ∀ b c, R a b → R a c → b = c) :
    TotalCorrect S (onDomain I D) O (fun a => f a.val) ↔
      Terminates S (onDomain I D) ∧ ∀ a, D a → R a (f a) := by
  constructor
  · intro total
    refine ⟨total.terminates, ?_⟩
    intro a ha
    obtain ⟨x, input⟩ := I.covers a
    obtain ⟨y, run, value⟩ := total.returnsCorrectly ⟨a, ha⟩ x input
    obtain ⟨b, output, fact⟩ := runs a ha x input y run
    exact (O.distinguishes x b (f a) y output value) ▸ fact
  · rintro ⟨halts, law⟩
    exact (partialOn runs unique law).totalCorrect halts

/-- A local way to discharge termination. A nonfinal state must have a
successor, and *every* successor must preserve the invariant and decrease.
The well-founded relation may depend on the input and its representation. -/
theorem terminatesOfDecrease (inv : A → X → Q → Prop) (before : A → X → Q → Q → Prop)
    (wf : ∀ a x, I.Rep a x → WellFounded (before a x))
    (init : ∀ a x, I.Rep a x → inv a x (S.start x))
    (progress : ∀ a x, I.Rep a x → ∀ q, inv a x q →
      (∃ y, S.Final x q y) ∨ ((∃ t, S.Step q t) ∧
        ∀ t, S.Step q t → inv a x t ∧ before a x t q)) :
    Terminates S I := by
  intro a x hx
  suffices ∀ q, inv a x q → S.Halts x q from this _ (init a x hx)
  intro q
  induction q using (wf a x hx).induction with
  | h q ih =>
    intro hq
    rcases progress a x hx q hq with ⟨y, final⟩ | ⟨possible, next⟩
    · exact .final final
    · exact .step possible fun t step => ih t (next t step).2 (next t step).1

/-- Special case for a replacement body already certified on the same domain.
The equality must refer to the public definition and that implementation. -/
theorem replacement_iff {impl : A → B}
    (checked : TotalCorrect S (onDomain I D) O (fun a => impl a.val)) :
    TotalCorrect S (onDomain I D) O (fun a => f a.val) ↔
      ∀ a, D a → f a = impl a := by
  constructor
  · exact fun h a ha => congrFun (h.unique checked) ⟨a, ha⟩
  · intro agrees
    have eq : (fun a : {a // D a} => f a.val) = (fun a => impl a.val) :=
      funext fun a => agrees a.val a.property
    rw [eq]
    exact checked

/-! ## Regression checks -/

open CertiLeanTest.Source.ReturnOrLoop

/-- The interface exposes a law, even though the body is opaque. -/
opaque answer : {n : Nat // n = 0} := ⟨0, rfl⟩

private theorem runsZero : Respects returnOrLoop inputs outputs (fun _ => True)
    (fun _ n => n = 0) := by
  intro a _ x hx y run
  exact ⟨0, returnOrLoop_partialCorrect a x hx y run, rfl⟩

/-- The source law gives a result on every terminating path. -/
theorem partialExample :
    PartialCorrect returnOrLoop.Run (onDomain inputs (fun _ => True)) outputs
      (fun _ => answer.val) :=
  partialOn (f := fun _ => answer.val) runsZero
    (fun _ _ _ _ hb hc => hb.trans hc.symm) (fun _ _ => answer.property)

/-- The same result on the same runs cannot rule out the loop. -/
theorem loopRejected :
    ¬ TotalCorrect returnOrLoop (onDomain inputs (fun _ => True)) outputs
      (fun _ => answer.val) := by
  intro total
  have needed := (totalOn_iff (f := fun _ => answer.val) runsZero
    (fun _ _ _ _ hb hc => hb.trans hc.symm)).mp total
  exact returnOrLoop_not_halts (needed.1 ⟨(), trivial⟩ () trivial)

/-- With the loop edge removed, a one-step rank suffices for totality. -/
theorem opaqueTotal :
    TotalCorrect returnOnly (onDomain inputs (fun _ => True)) outputs
      (fun _ => answer.val) := by
  have runs : Respects returnOnly inputs outputs (fun _ => True) (fun _ n => n = 0) :=
    fun a _ x hx y run => ⟨0, returnOnly_totalCorrect.1 a x hx y run, rfl⟩
  refine (totalOn_iff (f := fun _ => answer.val) runs
    (fun _ _ _ _ hb hc => hb.trans hc.symm)).mpr ⟨?_, fun _ _ => answer.property⟩
  let rank : State → Nat
    | .start => 1
    | .done => 0
  refine terminatesOfDecrease (fun _ _ _ => True) (fun _ _ t q => rank t < rank q)
    (fun _ _ _ => (measure rank).wf) (fun _ _ _ => trivial) ?_
  intro a x _ q _
  cases q with
  | done => exact .inl ⟨0, rfl, rfl⟩
  | start =>
    refine .inr ⟨⟨.done, rfl, rfl⟩, ?_⟩
    intro t step
    have eq : t = .done := step.2
    subst t
    exact ⟨trivial, Nat.zero_lt_one⟩

/-- Reuse a checked implementation on just the zero input. -/
private def naturals : Inputs Nat Unit where
  Rep _ _ := True
  covers _ := ⟨(), trivial⟩

private theorem zeroOnly :
    TotalCorrect returnOnly (onDomain naturals (fun n => n = 0)) outputs (fun _ => 0) :=
  ⟨fun _ => returnOnly_totalCorrect.1 (), fun _ => returnOnly_totalCorrect.2 ()⟩

theorem restricted :
    TotalCorrect returnOnly (onDomain naturals (fun n => n = 0)) outputs
      (fun n => n.val) :=
  (replacement_iff (f := id) (impl := fun _ => 0) zeroOnly).mpr (fun _ h => h)

/-- A proof for a different public result cannot pass the equality check. -/
theorem wrongResultRejected :
    ¬ TotalCorrect returnOnly (onDomain naturals (fun n => n = 0)) outputs
      (fun _ => 1) := by
  intro h
  have eq := (replacement_iff (f := fun _ => 1) (impl := fun _ => 0) zeroOnly).mp h
  exact Nat.one_ne_zero (eq 0 rfl)

/-- Extending the same identity claim to all naturals fails at one. -/
theorem wideningRejected :
    ¬ TotalCorrect returnOnly naturals outputs id := by
  intro h
  obtain ⟨y, run, value⟩ := h.returnsCorrectly 1 () trivial
  exact Nat.one_ne_zero
    (outputs.distinguishes () _ _ y value (returnOnly_totalCorrect.1 () () trivial y run))

#assert_axioms partialOn totalOn_iff replacement_iff terminatesOfDecrease
#assert_axioms partialExample opaqueTotal loopRejected restricted wrongResultRejected wideningRejected

end CertiLeanTest.Source.SourceBridge
