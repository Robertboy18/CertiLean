/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Source.Claim

/-!
# From a contract to a Lean definition

A single-valued contract and a source law identify the result on each
completed run. The same representation covers every input in the chosen
domain. Total correctness additionally requires termination on every path.
These rules let a caller reason from a public law about an opaque function
or justify a replacement by proving equality on its domain.
-/

@[expose] public section

namespace CertiLean.Source.Claim.Contract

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

end CertiLean.Source.Claim.Contract
