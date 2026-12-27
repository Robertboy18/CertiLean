/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Refinement
public import CertiLean.Simulation.Concrete.Deterministic
public import CertiLean.Source.Readback

/-!
# Proof scopes and correctness properties

Compiler IR → C refinement and Lean source → C total correctness compare different programs. Partial correctness is a property of a run relation.

1. **Operational refinement** (`EndToEnd.Refines`, and `Closing.ObjectRefines` for object
   arguments). Every source execution of the recorded impure body is matched by Clight steps of
   the emitted function to a related state. It does not mention the Lean definition `f`, and it is
   vacuous on inputs where the body has no source execution. It is not restated here.
2. **Partial correctness against a specification** (`PartialCorrect`). Every run of a run relation
   that ends from a represented input ends in an outcome representing the specification's value.
   It says nothing about inputs from which no run ends.
3. **Total correctness against the Lean definition** (`TotalCorrect`).
   It is stated over a transition system (`StepSystem`: a step relation, the start state of each
   input and the final states with their outcomes), not over a run relation. It is partial correctness for the
   run relation of the system (`StepSystem.Run`: the outcome at the first final state that an
   execution reaches) and must-termination (`Terminates`, by `StepSystem.Halts`): every execution
   from a represented input is finite and ends at a final state (`StepSystem.Halts.not_diverges`,
   `StepSystem.Halts.reaches`, `StepSystem.Halts.final_of_stuck`). Coverage (`Inputs.covers`)
   provides a represented start for each input. Distinguishability (`Outputs.distinguishes`)
   prevents one start/outcome pair from representing unequal results. Together with termination and
   partial correctness, these conditions prevent vacuous total correctness on inhabited input types.

Total correctness implies partial correctness with no side condition (`TotalCorrect.partialCorrect`), and total correctness pins
the function: two functions totally correct for the same system and representations are equal
(`TotalCorrect.unique`).

`ReturnsCorrectly` is the existential form: from every represented input `a` some run ends in an
outcome representing `f a`. It is neither partial correctness nor total correctness. For a run relation with at most one
outcome per start (`OutcomeUnique`) it gives partial correctness (`ReturnsCorrectly.partialCorrect`), but not
termination: a system that from its start either returns `0` or loops forever has the run relation
`y = 0`, which has unique outcomes (`tests/CertiLeanTest/Source/ReturnOrLoop.lean`). The bridge to
total correctness is determinism of the executions (`StepSystem.Deterministic`: every state that an execution
reaches before its end has at most one successor, and every final state one outcome); with it the
existential form over the run relation of the system is total correctness (`ReturnsCorrectly.totalCorrect`).

Instances:

* Source (`sourceRun`): the closed relation of a recorded program on the concrete model
  `Source.Model`, with one outcome per call for every program accepted by the guard
  (`sourceRun_outcomeUnique`). `returnsCorrectly_of_adequacy` turns `Source.adequacy` into
  `ReturnsCorrectly`, and `partialCorrect_of_adequacy` (with the guard) into partial correctness;
  `Model.Certificate.returnsCorrectly` and `Model.Certificate.partialCorrect` are these for a
  certified root. They are not total correctness: `sourceRun` is a big-step relation, and the repository has
  no small-step source semantics whose executions it collects.
* Clight (`clightRun`): a call of a Clight function of `clightModel program runtime`, which
  returns a value to the caller's continuation. `returnsCorrectly_of_clight` turns the form of the
  `Source.X.x_clight` corollaries into `ReturnsCorrectly` (`returnsCorrectly_of_clight_setup` when
  the inputs are placed in memory), `returnsCorrectly_of_returns` does the same for
  `EndToEnd.Returns`, and `returnsCorrectly_of_refines` derives it from compiler IR → C refinement and one source
  execution per input; `returnsCorrectly_of_refines_denote` derives it from compiler IR → C refinement and a readback
  equation (the denotation of the body with `literalSummaries`, literals and no calls, returns the
  scalar of `f a`), with instances for every function `certilean` certifies in
  `EndToEnd.Examples` and `CertiLeanExamples.Examples.Cases`. Their final memory and trace are not
  constrained.
* Clight, total correctness (`clightSystem`: the Clight steps of a call of `function`, ending at the first
  state that returns to the call continuation of the call). For a function whose body has no call
  and no builtin (`Clight.Statement.callFree`), `totalCorrect_of_callFree_values` turns the
  existential form over `clightRun` into total correctness over `clightSystem` for the calls whose
  continuation is a call continuation (`Inputs.atCalls`), for inputs and results that relations
  represent by Clight values (`clightValueInputs`, `clightValueOutputs`), `totalCorrect_of_callFree`
  for one value per result (`clightOutputs`), and `totalCorrect_of_returns` from `EndToEnd.Returns`
  (the form of `f.certified.returns`). The steps of such a call are deterministic
  (`clightSystem_deterministic`, from `ClightSemantics.CallFreeState.step_unique` and
  `Concrete.Laws.stepFunctional`). A body with a call is not covered: the external calls of
  `clightModel program runtime` are the arbitrary relation `runtime.externalCall`.

Scope: `sourceRun` runs on `Source.Model`, where `inc`, `dec` and `del` have no step, so it is
about programs recorded without reference counting (`certiLean.source.dropRC`, `CertiLeanExamples.Source.DropRC`)
or about the erasure of a default-pipeline recording; `Source.EraseRC` moves partial correctness and the
existential form from the erasure to the recording run with reference counting treated as ghost
(`sourceRunRC`).
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace CertiLean.Source.Claim

/-! ## Correctness properties -/

/-- How an input `a : A` of a Lean function is represented by a start `x : X` of a run. Every input
has a representation (`covers`), so an unsatisfiable entry condition cannot pass. -/
structure Inputs (A X : Type) where
  Rep : A → X → Prop
  covers : ∀ a, ∃ x, Rep a x

/-- How a result `b : B` is represented by an outcome `y : Y` of the run started at `x`; `Rep`
includes the allowed effects of the run. An outcome represents at most one result (`distinguishes`);
a result need not be representable, and `Rep` can be constantly true when `B` is a subsingleton. -/
structure Outputs (X B Y : Type) where
  Rep : X → B → Y → Prop
  distinguishes : ∀ x b b' y, Rep x b y → Rep x b' y → b = b'

variable {A B X Y : Type}

/-- **Partial correctness.** Every run of `Run` from a represented input ends in an outcome that represents
the value of `spec`. Runs that do not terminate are not constrained. -/
def PartialCorrect (Run : X → Y → Prop) (I : Inputs A X) (O : Outputs X B Y) (spec : A → B) :
    Prop :=
  ∀ a x, I.Rep a x → ∀ y, Run x y → O.Rep x (spec a) y

/-- From every represented input `a`, `Run` has an outcome that represents `f a`. Other outcomes
of `Run`, and executions that do not end, are not constrained, so this is neither partial correctness nor
total correctness. -/
def ReturnsCorrectly (Run : X → Y → Prop) (I : Inputs A X) (O : Outputs X B Y) (f : A → B) :
    Prop :=
  ∀ a x, I.Rep a x → ∃ y, Run x y ∧ O.Rep x (f a) y

/-- A run relation with at most one outcome per start. This is not determinism of an execution:
a relation that collects the outcomes of the finite runs of a transition system is
`OutcomeUnique` also when other executions of the system diverge (`StepSystem`). -/
def OutcomeUnique (Run : X → Y → Prop) : Prop :=
  ∀ x y₁ y₂, Run x y₁ → Run x y₂ → y₁ = y₂

variable {I : Inputs A X} {O : Outputs X B Y}

section

variable {Run : X → Y → Prop}

/-- The existential form implies partial correctness for a run relation with unique outcomes. -/
theorem ReturnsCorrectly.partialCorrect {f : A → B} (hdet : OutcomeUnique Run)
    (h : ReturnsCorrectly Run I O f) : PartialCorrect Run I O f := by
  intro a x hx y hrun
  obtain ⟨y', hrun', hrep⟩ := h a x hx
  rw [hdet x y y' hrun hrun']
  exact hrep

/-- The existential form pins the function for a run relation with unique outcomes. -/
theorem ReturnsCorrectly.unique {f g : A → B} (hdet : OutcomeUnique Run)
    (hf : ReturnsCorrectly Run I O f) (hg : ReturnsCorrectly Run I O g) : f = g := by
  funext a
  obtain ⟨x, hx⟩ := I.covers a
  obtain ⟨y, hrun, -⟩ := hf a x hx
  exact O.distinguishes x _ _ y (hf.partialCorrect hdet a x hx y hrun)
    (hg.partialCorrect hdet a x hx y hrun)

end

/-! ## Total correctness over a transition system -/

/-- A transition system whose executions start from the inputs `x : X` and end in the outcomes
`y : Y`: the states `Q`, one step `Step`, the start state `start x` of the input `x`, and the final
states `Final x q y` at which the execution from `x` ends with the outcome `y`. -/
structure StepSystem (X Q Y : Type) where
  /-- One step from a state to a state. -/
  Step : Q → Q → Prop
  /-- The start state of the input. -/
  start : X → Q
  /-- `Final x q y`: the execution from the input `x` ends at the state `q` with the outcome `y`. -/
  Final : X → Q → Y → Prop

namespace StepSystem

variable {Q : Type} (S : StepSystem X Q Y)

/-- `S.Ends x q y`: an execution from `q` reaches a final state of `x` with the outcome `y`
through states that are not final for `x`. -/
inductive Ends (x : X) : Q → Y → Prop where
  | final {q : Q} {y : Y} : S.Final x q y → Ends x q y
  | step {q q' : Q} {y : Y} : (∀ y', ¬ S.Final x q y') → S.Step q q' → Ends x q' y → Ends x q y

/-- The run relation of `S`: the execution from the start state of `x` ends with the outcome `y`. -/
def Run (x : X) (y : Y) : Prop :=
  S.Ends x (S.start x) y

/-- `S.Halts x q`: every execution from `q` ends, in finitely many steps, at a final state of `x`:
`q` is final, or `q` has a step and every step from `q` leads to a state that halts. -/
inductive Halts (x : X) : Q → Prop where
  | final {q : Q} {y : Y} : S.Final x q y → Halts x q
  | step {q : Q} : (∃ q', S.Step q q') → (∀ q', S.Step q q' → Halts x q') → Halts x q

/-- `S.Reaches x q q'`: an execution from `q` reaches `q'` through states that are not final for
`x`. -/
inductive Reaches (x : X) : Q → Q → Prop where
  | refl (q : Q) : Reaches x q q
  | step {q q' q'' : Q} : (∀ y, ¬ S.Final x q y) → S.Step q q' → Reaches x q' q'' →
      Reaches x q q''

/-- The executions from the start state of `x` are deterministic up to their end: every state they
reach that is not final for `x` has at most one successor, and every final state they reach has at
most one outcome. -/
def Deterministic (x : X) : Prop :=
  ∀ q, S.Reaches x (S.start x) q →
    ((∀ y, ¬ S.Final x q y) → ∀ q' q'', S.Step q q' → S.Step q q'' → q' = q'') ∧
      ∀ y y', S.Final x q y → S.Final x q y' → y = y'

variable {S}

/-- A state that halts has no execution through non-final states that never ends. -/
theorem Halts.not_diverges {x : X} {q : Q} (h : S.Halts x q) (e : Nat → Q) (he : e 0 = q)
    (hstep : ∀ n, S.Step (e n) (e (n + 1))) (hnf : ∀ n y, ¬ S.Final x (e n) y) : False := by
  induction h generalizing e with
  | final hf => exact hnf 0 _ (he ▸ hf)
  | step _ _ ih =>
    exact ih (e 1) (he ▸ hstep 0) (fun n => e (n + 1)) rfl (fun n => hstep (n + 1))
      (fun n => hnf (n + 1))

/-- Every state that a halting state reaches through non-final states halts. -/
theorem Halts.reaches {x : X} {q q' : Q} (h : S.Halts x q) (hr : S.Reaches x q q') :
    S.Halts x q' := by
  induction hr with
  | refl => exact h
  | step hnf hstep _ ih =>
    cases h with
    | final hf => exact absurd hf (hnf _)
    | step _ hall => exact ih (hall _ hstep)

/-- A halting state without a step is final. With `Halts.reaches` and `Halts.not_diverges`: every
maximal execution from a halting state is finite and ends at a final state. -/
theorem Halts.final_of_stuck {x : X} {q : Q} (h : S.Halts x q) (hstuck : ∀ q', ¬ S.Step q q') :
    ∃ y, S.Final x q y := by
  cases h with
  | final hf => exact ⟨_, hf⟩
  | step hex _ =>
    obtain ⟨q', hq'⟩ := hex
    exact absurd hq' (hstuck q')

/-- A halting state has an execution that ends. -/
theorem Halts.ends {x : X} {q : Q} (h : S.Halts x q) : ∃ y, S.Ends x q y := by
  induction h with
  | final hf => exact ⟨_, .final hf⟩
  | @step q hex _ ih =>
    by_cases hfinal : ∃ y, S.Final x q y
    · obtain ⟨y, hf⟩ := hfinal
      exact ⟨y, .final hf⟩
    · obtain ⟨q', hq'⟩ := hex
      obtain ⟨y, hends⟩ := ih q' hq'
      exact ⟨y, .step (fun y hf => hfinal ⟨y, hf⟩) hq' hends⟩

/-- An execution that ends, through states each with at most one successor, halts. -/
theorem Ends.halts {x : X} {q : Q} {y : Y} (h : S.Ends x q y)
    (det : ∀ q', S.Reaches x q q' → (∀ y, ¬ S.Final x q' y) →
      ∀ a b, S.Step q' a → S.Step q' b → a = b) : S.Halts x q := by
  induction h with
  | final hf => exact .final hf
  | step hnf hstep _ ih =>
    refine .step ⟨_, hstep⟩ fun q'' hq'' => ?_
    rw [det _ (.refl _) hnf _ _ hq'' hstep]
    exact ih fun r hr => det r (.step hnf hstep hr)

/-- Two executions that end, from a state whose executions are deterministic up to their end,
end with the same outcome. -/
theorem Ends.unique {x : X} {q : Q} {y y' : Y} (h : S.Ends x q y) (h' : S.Ends x q y')
    (det : ∀ q', S.Reaches x q q' →
      ((∀ y, ¬ S.Final x q' y) → ∀ a b, S.Step q' a → S.Step q' b → a = b) ∧
        ∀ y y', S.Final x q' y → S.Final x q' y' → y = y') : y = y' := by
  induction h generalizing y' with
  | final hf =>
    cases h' with
    | final hf' => exact (det _ (.refl _)).2 _ _ hf hf'
    | step hnf' _ _ => exact absurd hf (hnf' _)
  | step hnf hstep _ ih =>
    cases h' with
    | final hf' => exact absurd hf' (hnf _)
    | step _ hstep' hends' =>
      have e := (det _ (.refl _)).1 hnf _ _ hstep hstep'
      subst e
      exact ih hends' fun r hr => det r (.step hnf hstep hr)

/-- The run relation of a system whose executions are deterministic up to their end has unique
outcomes. -/
theorem Run.unique {x : X} (det : S.Deterministic x) {y y' : Y} (h : S.Run x y)
    (h' : S.Run x y') : y = y' :=
  Ends.unique h h' det

end StepSystem

/-- From every represented input `x`, every execution of `S` ends: it is finite and ends at a
final state of `x` (`StepSystem.Halts`; `StepSystem.Halts.not_diverges` and
`StepSystem.Halts.final_of_stuck`). -/
def Terminates {Q : Type} (S : StepSystem X Q Y) (I : Inputs A X) : Prop :=
  ∀ a x, I.Rep a x → S.Halts x (S.start x)

/-- **Total correctness.** Partial correctness for `f` over the run relation of the transition system `S`, and
must-termination: every execution of `S` from a represented input `a` ends, and every outcome at
which it ends represents `f a`. -/
def TotalCorrect {Q : Type} (S : StepSystem X Q Y) (I : Inputs A X) (O : Outputs X B Y)
    (f : A → B) : Prop :=
  PartialCorrect S.Run I O f ∧ Terminates S I

section

variable {Q : Type} {S : StepSystem X Q Y}

/-- Total correctness implies partial correctness. -/
theorem TotalCorrect.partialCorrect {f : A → B} (h : TotalCorrect S I O f) :
    PartialCorrect S.Run I O f :=
  h.1

/-- Total correctness implies termination. -/
theorem TotalCorrect.terminates {f : A → B} (h : TotalCorrect S I O f) : Terminates S I :=
  h.2

/-- Partial correctness and termination give total correctness. -/
theorem PartialCorrect.totalCorrect {f : A → B} (h : PartialCorrect S.Run I O f)
    (hterm : Terminates S I) : TotalCorrect S I O f :=
  ⟨h, hterm⟩

/-- Total correctness implies the existential form. -/
theorem TotalCorrect.returnsCorrectly {f : A → B} (h : TotalCorrect S I O f) :
    ReturnsCorrectly S.Run I O f := by
  intro a x hx
  obtain ⟨y, hrun⟩ := (h.2 a x hx).ends
  exact ⟨y, hrun, h.1 a x hx y hrun⟩

/-- **The bridge to total correctness.** When the executions of `S` from every represented input are
deterministic up to their end (`StepSystem.Deterministic`), the existential form is total correctness:
the one execution that ends is the only execution, so it halts, and its outcome is the only
outcome. -/
theorem ReturnsCorrectly.totalCorrect {f : A → B}
    (det : ∀ a x, I.Rep a x → S.Deterministic x) (h : ReturnsCorrectly S.Run I O f) :
    TotalCorrect S I O f := by
  refine ⟨fun a x hx y hrun => ?_, fun a x hx => ?_⟩
  · obtain ⟨y', hrun', hrep⟩ := h a x hx
    rw [StepSystem.Run.unique (det a x hx) hrun hrun']
    exact hrep
  · obtain ⟨y, hrun, -⟩ := h a x hx
    exact StepSystem.Ends.halts hrun fun q hq => (det a x hx q hq).1

/-- Total correctness pins the function: two functions totally correct for one transition system with the
same representations are equal. -/
theorem TotalCorrect.unique {f g : A → B} (hf : TotalCorrect S I O f)
    (hg : TotalCorrect S I O g) : f = g := by
  funext a
  obtain ⟨x, hx⟩ := I.covers a
  obtain ⟨y, hrun⟩ := (hf.2 a x hx).ends
  exact O.distinguishes x _ _ y (hf.1 a x hx y hrun) (hg.1 a x hx y hrun)

end

/-! ## The source instance -/

open CertiLean.Runtime

/-- A call in the source model: the argument values and the caller's state. -/
structure SourceCall where
  args : List Value
  state : State

/-- The closed run of the declaration named `f` of `P` on the concrete model: from the call `x`
it ends in the state `y.1` with the result `y.2`. -/
def sourceRun (P : Program) (f : Name) (x : SourceCall) (y : State × Value) : Prop :=
  closedCall P.decls Model.prim Model.enter Model.leave f x.args x.state y.1 y.2

/-- The closed run of every program accepted by the guard has at most one outcome per call. -/
theorem sourceRun_outcomeUnique {P : Program} (hP : Guard.check P = true) (f : Name) :
    OutcomeUnique (sourceRun P f) := fun _ _ _ h₁ h₂ =>
  let ⟨hs, hr⟩ := Program.det hP h₁ h₂
  Prod.ext hs hr

/-- The inputs of a specification: `a` is represented by arguments satisfying `σ.args` at a state
satisfying `Model.Inv`. `covers` gives each `a` such a state and arguments. -/
def specInputs (σ : Spec Model.rt) (covers : ∀ a, ∃ s vs, σ.args s a vs ∧ Model.Inv s) :
    Inputs σ.A SourceCall where
  Rep a x := σ.args x.state a x.args ∧ Model.Inv x.state
  covers a :=
    let ⟨s, vs, h, hs⟩ := covers a
    ⟨⟨vs, s⟩, h, hs⟩

/-- The outputs of a specification: the result satisfies `σ.res` at the final state, which extends
the caller's heap (`Model.Grow`), satisfies `Model.Inv` and has the caller's locals. These are the
allowed effects: fresh allocation only. -/
def specOutputs (σ : Spec Model.rt)
    (distinguishes : ∀ s b b' r, σ.res s b r → σ.res s b' r → b = b') :
    Outputs SourceCall σ.B (State × Value) where
  Rep x b y := σ.res y.1 b y.2 ∧ Model.Grow x.state y.1 ∧ Model.Inv y.1 ∧
    ∀ v, Model.rt.read y.1 v = Model.rt.read x.state v
  distinguishes _ _ _ y h h' := distinguishes y.1 _ _ y.2 h.1 h'.1

/-- **The existential form at the source, from adequacy.** If every declaration of `P` meets its
specification of `S` under a well-founded rank, then from every represented input `a` the
declaration `d` with specification `σ` has a closed run whose outcome represents `σ.meaning a`. -/
theorem returnsCorrectly_of_adequacy (S : Specs Model.frame) (P : Program)
    (rank : Key S → Key S → Prop) (hwf : WellFounded rank)
    (hcode : ∀ d ∈ P.decls, ∃ body, d.value = .code body)
    (hstep : ∀ d ∈ P.decls, Step S P.decls Model.prim rank d)
    {d : Decl .impure} (hd : d ∈ P.decls) {σ : Spec Model.rt} (hσ : S.spec d.name = σ)
    (covers : ∀ a, ∃ s vs, σ.args s a vs ∧ Model.Inv s)
    (distinguishes : ∀ s b b' r, σ.res s b r → σ.res s b' r → b = b') :
    ReturnsCorrectly (sourceRun P d.name) (specInputs σ covers) (specOutputs σ distinguishes)
      σ.meaning := by
  intro a x ⟨hargs, hinv⟩
  obtain ⟨r, s', hcall, hres, hgrow, hinv', hread⟩ :=
    adequacy_at S P.decls Model.prim rank hwf hcode hstep d hd σ hσ a x.args x.state hargs hinv
  exact ⟨(s', r), hcall, hres, hgrow, hinv', hread⟩

/-- **Partial correctness at the source, from adequacy.** If the guard accepts `P` and every declaration of
`P` meets its specification of `S` under a well-founded rank, every closed run of the declaration
`d` with specification `σ` from a represented input `a` ends in an outcome representing
`σ.meaning a`. With `returnsCorrectly_of_adequacy` some closed run ends; this is not total correctness, which
is about the executions of a transition system, and `sourceRun` is a big-step relation. -/
theorem partialCorrect_of_adequacy (S : Specs Model.frame) (P : Program)
    (hP : Guard.check P = true) (rank : Key S → Key S → Prop) (hwf : WellFounded rank)
    (hstep : ∀ d ∈ P.decls, Step S P.decls Model.prim rank d)
    {d : Decl .impure} (hd : d ∈ P.decls) {σ : Spec Model.rt} (hσ : S.spec d.name = σ)
    (covers : ∀ a, ∃ s vs, σ.args s a vs ∧ Model.Inv s)
    (distinguishes : ∀ s b b' r, σ.res s b r → σ.res s b' r → b = b') :
    PartialCorrect (sourceRun P d.name) (specInputs σ covers) (specOutputs σ distinguishes)
      σ.meaning :=
  (returnsCorrectly_of_adequacy S P rank hwf (Guard.check_sound hP).1.code hstep hd hσ covers
    distinguishes).partialCorrect (sourceRun_outcomeUnique hP d.name)

/-! ### Coverage and distinction of the concrete specifications -/

/-- `Model.uint32Spec enc f` (every state holds every argument) covers every input. -/
theorem uint32Spec_covers {A : Type} (enc : A → List Value) (f : A → UInt32) :
    ∀ a, ∃ s vs, (Model.uint32Spec enc f).args s a vs ∧ Model.Inv s :=
  fun a => ⟨State.empty, enc a, ⟨rfl, trivial⟩, Model.inv_empty⟩

/-- `Model.uint32Spec` results distinguish words. -/
theorem uint32Spec_distinguishes {A : Type} (enc : A → List Value) (f : A → UInt32)
    (holds : State → A → Prop) :
    ∀ s b b' r, (Model.uint32Spec enc f holds).res s b r →
      (Model.uint32Spec enc f holds).res s b' r → b = b' := by
  intro _ b b' r h h'
  simp only [Model.uint32Spec] at h h'
  subst h
  cases h'
  rfl

/-- `Model.natSpec f` covers every `Nat`: a tagged value, or one MPZ object of a valid state. -/
theorem natSpec_covers (f : Nat → Nat) :
    ∀ n, ∃ s vs, (Model.natSpec f).args s n vs ∧ Model.Inv s := by
  intro n
  obtain ⟨s', v, h⟩ := Model.natLiteral_exists State.empty n
  obtain ⟨hrep, -, hinv, -⟩ := Model.natLiteral_frame Model.inv_empty h
  exact ⟨s', [v], ⟨v, rfl, hrep⟩, hinv⟩

/-- `Model.natSpec` results distinguish `Nat`s (`Model.NatRep.unique`). -/
theorem natSpec_distinguishes (f : Nat → Nat) :
    ∀ s b b' r, (Model.natSpec f).res s b r → (Model.natSpec f).res s b' r → b = b' :=
  fun _ _ _ _ h h' => Model.NatRep.unique h h'

/-- `Model.natBoolSpec f` covers every `Nat`. -/
theorem natBoolSpec_covers (f : Nat → Bool) :
    ∀ n, ∃ s vs, (Model.natBoolSpec f).args s n vs ∧ Model.Inv s := by
  intro n
  obtain ⟨s', v, h⟩ := Model.natLiteral_exists State.empty n
  obtain ⟨hrep, -, hinv, -⟩ := Model.natLiteral_frame Model.inv_empty h
  exact ⟨s', [v], ⟨v, rfl, hrep⟩, hinv⟩

/-- `Model.natBoolSpec` results distinguish Booleans (`Model.boolVal_inj`). -/
theorem natBoolSpec_distinguishes (f : Nat → Bool) :
    ∀ s b b' r, (Model.natBoolSpec f).res s b r → (Model.natBoolSpec f).res s b' r → b = b' := by
  intro _ _ _ _ h h'
  exact Model.boolVal_inj (h.symm.trans h')

/-- The root specification covers its one input `()` at the empty state. -/
theorem rootSpec_covers (abi : RootABI Model.rt) (p : Prop) [Decidable p] :
    ∀ a, ∃ s vs, (rootSpec abi p).args s a vs ∧ Model.Inv s :=
  fun _ => ⟨State.empty, [abi.unit], rfl, Model.inv_empty⟩

/-- Root results distinguish Booleans (`RootABI.bool_inj`). -/
theorem rootSpec_distinguishes (abi : RootABI Model.rt) (p : Prop) [Decidable p] :
    ∀ s b b' r, (rootSpec abi p).res s b r → (rootSpec abi p).res s b' r → b = b' :=
  fun _ _ _ _ h h' => abi.bool_inj _ _ (h.symm.trans h')

/-- The specification of a function `g : A → B` whose argument `a` is passed as the values `enc a`
from a state `s` with `holds s a` (by default every state), with the result `out b`. -/
def valueSpec {A B : Type} (enc : A → List Value) (out : B → Value) (g : A → B)
    (holds : State → A → Prop := fun _ _ => True) : Spec Model.rt where
  A := A
  B := B
  meaning := g
  args s a vs := vs = enc a ∧ holds s a
  res _ b r := r = out b

/-- `valueSpec enc out g` (every state holds every argument) covers every input. -/
theorem valueSpec_covers {A B : Type} (enc : A → List Value) (out : B → Value) (g : A → B) :
    ∀ a, ∃ s vs, (valueSpec enc out g).args s a vs ∧ Model.Inv s :=
  fun a => ⟨State.empty, enc a, ⟨rfl, trivial⟩, Model.inv_empty⟩

/-- `valueSpec` results distinguish results when the result encoding `out` is injective. -/
theorem valueSpec_distinguishes {A B : Type} (enc : A → List Value) {out : B → Value}
    (inj : ∀ b b', out b = out b' → b = b') (g : A → B) (holds : State → A → Prop) :
    ∀ s b b' r, (valueSpec enc out g holds).res s b r → (valueSpec enc out g holds).res s b' r →
      b = b' :=
  fun _ b b' _ h h' => inj b b' (h.symm.trans h')

/-- **Partial correctness at the source for a certified root.** Every closed run of the root of a certificate
for `p`, called with `lean_box(0)` from a valid state, returns `boolVal (decide p)`, extending the
heap and keeping the caller's locals. -/
theorem _root_.CertiLean.Source.Model.Certificate.partialCorrect {P : Program}
    {root : Decl .impure} {p : Prop} [Decidable p] (C : Model.Certificate P root p) :
    PartialCorrect (sourceRun P root.name)
      (specInputs (rootSpec Model.abi p) (rootSpec_covers Model.abi p))
      (specOutputs (rootSpec Model.abi p) (rootSpec_distinguishes Model.abi p))
      (fun _ => decide p) :=
  partialCorrect_of_adequacy C.check.S P C.check.guard C.check.rank C.check.rank_wf C.check.steps
    C.check.root_mem C.check.root_spec _ _

/-- **The existential form at the source for a certified root.** From every call of the root of a
certificate for `p` with `lean_box(0)` from a valid state, some closed run returns
`boolVal (decide p)`, extending the heap and keeping the caller's locals. -/
theorem _root_.CertiLean.Source.Model.Certificate.returnsCorrectly {P : Program}
    {root : Decl .impure} {p : Prop} [Decidable p] (C : Model.Certificate P root p) :
    ReturnsCorrectly (sourceRun P root.name)
      (specInputs (rootSpec Model.abi p) (rootSpec_covers Model.abi p))
      (specOutputs (rootSpec Model.abi p) (rootSpec_distinguishes Model.abi p))
      (fun _ => decide p) :=
  returnsCorrectly_of_adequacy C.check.S P C.check.rank C.check.rank_wf
    (Guard.check_sound C.check.guard).1.code C.check.steps C.check.root_mem C.check.root_spec _ _

/-! ## The Clight instance -/

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EndToEnd

/-- A call of a Clight function of `clightModel program runtime`: the argument values, the
caller's memory and continuation. -/
structure ClightCall (program : CheckedProgram) (runtime : Concrete.Runtime.Interface) where
  arguments : List Concrete.Value
  memory : Memory.State
  continuation : ClightSemantics.Continuation (clightModel program runtime)

/-- The call `x` of `function` returns `v`: Clight steps of `clightModel program runtime` from the
call state to a returning state with value `v` and continuation `x.continuation.callContinuation`
(the caller's continuation without its sequence, loop and switch frames), for some trace and final
memory. -/
def clightRun (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (function : Clight.Function) (x : ClightCall program runtime) (v : Concrete.Value) : Prop :=
  ∃ traces finalMemory,
    ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
      (.calling (.internal function) x.arguments x.continuation x.memory)
      traces (.returning v x.continuation.callContinuation finalMemory)

/-- Inputs passed as the Clight values `args a`, from every memory and continuation. -/
def clightInputs {A : Type} (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (args : A → List Concrete.Value) : Inputs A (ClightCall program runtime) where
  Rep a x := x.arguments = args a
  covers a := ⟨⟨args a, Memory.empty, .stop⟩, rfl⟩

/-- Inputs that `setup a m` places in the caller's memory `m`: the call's memory and arguments are
`(setup a m).1` and `(setup a m).2` for some memory `m` (for example an object that the argument
points to), from every continuation. -/
def clightSetupInputs {A : Type} (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (setup : A → Memory.State → Memory.State × List Concrete.Value) :
    Inputs A (ClightCall program runtime) where
  Rep a x := ∃ m, (setup a m).1 = x.memory ∧ (setup a m).2 = x.arguments
  covers a := ⟨⟨(setup a Memory.empty).2, (setup a Memory.empty).1, .stop⟩, Memory.empty, rfl, rfl⟩

/-- Results returned as the Clight value `out b`, for an injective `out`. The final memory and
trace are not constrained. -/
def clightOutputs {B : Type} (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (out : B → Concrete.Value) (inj : ∀ b b', out b = out b' → b = b') :
    Outputs (ClightCall program runtime) B Concrete.Value where
  Rep _ b v := v = out b
  distinguishes _ b b' _ h h' := inj b b' (h.symm.trans h')

/-- Inputs passed as the Clight argument lists that `Rep` relates to them, from every memory and
continuation; every input has such a list (`covers`). `clightInputs` is the case of one list per
input. -/
def clightValueInputs {A : Type} (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (Rep : A → List Concrete.Value → Prop) (covers : ∀ a, ∃ vs, Rep a vs) :
    Inputs A (ClightCall program runtime) where
  Rep a x := Rep a x.arguments
  covers a :=
    let ⟨vs, h⟩ := covers a
    ⟨⟨vs, Memory.empty, .stop⟩, h⟩

/-- Results returned as the Clight values that `Rep` relates to them, where a value represents at
most one result (`distinguishes`). Several values may represent one result: a `double` represents
the `Float` that `Float.ofBits` reads from its bits, and every NaN bit pattern represents the one
NaN of `Float`. `clightOutputs` is the case of one value per result. The final memory and trace
are not constrained. -/
def clightValueOutputs {B : Type} (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (Rep : B → Concrete.Value → Prop) (distinguishes : ∀ b b' v, Rep b v → Rep b' v → b = b') :
    Outputs (ClightCall program runtime) B Concrete.Value where
  Rep _ b v := Rep b v
  distinguishes _ b b' v := distinguishes b b' v

/-- `UInt32` results as Clight `int` values. -/
theorem uint32Value_injective : ∀ b b' : UInt32, Concrete.Value.int b = .int b' → b = b' :=
  fun _ _ h => by injection h

/-- `Bool` results as the zero-extended byte `b.toUInt8`. -/
theorem boolValue_injective :
    ∀ b b' : Bool, Concrete.Value.int b.toUInt8.toUInt32 = .int b'.toUInt8.toUInt32 → b = b' := by
  intro b b' h
  cases b <;> cases b' <;> first | rfl | (injection h with h; cases h)

/-- **The existential form at Clight, from the `x_clight` form.** If the call of `function` on
`args a` returns `out (f a)` from every memory and continuation, then every represented call of
`function` has a run that returns `out (f a)`. -/
theorem returnsCorrectly_of_clight {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {args : A → List Concrete.Value} {out : B → Concrete.Value}
    (inj : ∀ b b', out b = out b' → b = b') {f : A → B}
    (h : ∀ a (initialMemory : Memory.State)
      (continuation : ClightSemantics.Continuation (clightModel program runtime)),
      ∃ traces finalMemory,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal function) (args a) continuation initialMemory)
          traces (.returning (out (f a)) continuation.callContinuation finalMemory)) :
    ReturnsCorrectly (clightRun program runtime function) (clightInputs program runtime args)
      (clightOutputs program runtime out inj) f := by
  intro a x hx
  obtain ⟨arguments, memory, continuation⟩ := x
  simp only [clightInputs] at hx
  subst hx
  exact ⟨out (f a), h a memory continuation, rfl⟩

/-- **The existential form at Clight, with inputs in memory.** If the call of `function` on the
arguments `(setup a m).2` in the memory `(setup a m).1` returns `out (f a)` for every memory `m`
and continuation, then every represented call of `function` has a run that returns `out (f a)`. -/
theorem returnsCorrectly_of_clight_setup {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {setup : A → Memory.State → Memory.State × List Concrete.Value} {out : B → Concrete.Value}
    (inj : ∀ b b', out b = out b' → b = b') {f : A → B}
    (h : ∀ a (initialMemory : Memory.State)
      (continuation : ClightSemantics.Continuation (clightModel program runtime)),
      ∃ traces finalMemory,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal function) (setup a initialMemory).2 continuation
            (setup a initialMemory).1)
          traces (.returning (out (f a)) continuation.callContinuation finalMemory)) :
    ReturnsCorrectly (clightRun program runtime function) (clightSetupInputs program runtime setup)
      (clightOutputs program runtime out inj) f := by
  intro a x hx
  obtain ⟨arguments, memory, continuation⟩ := x
  obtain ⟨m, hm, ha⟩ := hx
  simp only at hm ha
  subst hm ha
  exact ⟨out (f a), h a m continuation, rfl⟩

/-- **The existential form at Clight, from `EndToEnd.Returns`.** If the call on the scalars
`enc a` returns the scalar `res (f a)` for every `a`, and `scalarValue ∘ res` is injective, then in
every runtime interface every represented call of `function` has a run that returns
`scalarValue (res (f a))`. -/
theorem returnsCorrectly_of_returns {A B : Type} {program : CheckedProgram}
    {function : Clight.Function} {enc : A → List CertiLean.Runtime.Scalar}
    {res : B → CertiLean.Runtime.Scalar}
    (inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b') {f : A → B}
    (h : ∀ a, Returns program function (enc a) (res (f a)))
    (runtime : Concrete.Runtime.Interface) :
    ReturnsCorrectly (clightRun program runtime function)
      (clightInputs program runtime fun a => (enc a).map scalarValue)
      (clightOutputs program runtime (fun b => scalarValue (res b)) inj) f :=
  returnsCorrectly_of_clight inj fun a => h a runtime

/-- **The existential form at Clight, from compiler IR → C refinement.** A refinement whose contract holds for
`literalPrimitives`, and a source execution of the body under `literalPrimitives` from the entry
state of every input that returns the scalar `res (f a)`, give in every runtime interface a run of
every represented call of `function` that returns `scalarValue (res (f a))`. -/
theorem returnsCorrectly_of_refines {A B : Type} {program : CheckedProgram}
    {function : Clight.Function} {parameters : List (Param .impure)} {code : Code .impure}
    {contract : Primitives → Prop} (refines : Refines program function parameters code contract)
    (holds : contract literalPrimitives) {enc : A → List CertiLean.Runtime.Scalar}
    {res : B → CertiLean.Runtime.Scalar}
    (inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b') {f : A → B}
    (typed : ∀ a, (enc a).map Scalar.impureType = parameters.map (·.type))
    (execution : ∀ a, ∃ finalState,
      Exec (Runtime.model literalPrimitives) JoinEnv.empty (entryState parameters (enc a)) code
        (.returned (.scalar (res (f a))) finalState))
    (runtime : Concrete.Runtime.Interface) :
    ReturnsCorrectly (clightRun program runtime function)
      (clightInputs program runtime fun a => (enc a).map scalarValue)
      (clightOutputs program runtime (fun b => scalarValue (res b)) inj) f :=
  returnsCorrectly_of_returns inj (fun a =>
    let ⟨_, he⟩ := execution a
    refines.returns holds (typed a) he) runtime

/-! ### Lean source → C correctness -/

/-- The Clight transition system of a call of `function` in `clightModel program runtime` with
the Clight1 entry: a step is a `ClightSemantics.Step` with some trace, the execution from the call
`x` starts at the call state, and it ends at the first state that returns to
`x.continuation.callContinuation`, with the returned value as outcome. -/
def clightSystem (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (function : Clight.Function) :
    StepSystem (ClightCall program runtime) (ClightSemantics.State (clightModel program runtime))
      Concrete.Value where
  Step q q' := ∃ trace, ClightSemantics.Step (clightModel program runtime)
    (Clight1FunctionEntry program runtime) q trace q'
  start x := .calling (.internal function) x.arguments x.continuation x.memory
  Final x q v := ∃ memory, q = .returning v x.continuation.callContinuation memory

/-- The calls of `I` whose continuation is a call continuation (`stop` or a caller frame): the
continuations of the call states that Clight executions reach, since a call pushes a caller frame.
`stop` says that `I` represents an input with the continuation `stop` whenever it represents it,
so every input stays represented. -/
def Inputs.atCalls {A : Type} {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (I : Inputs A (ClightCall program runtime))
    (stop : ∀ a x, I.Rep a x → I.Rep a { x with continuation := .stop }) :
    Inputs A (ClightCall program runtime) where
  Rep a x := I.Rep a x ∧ x.continuation.IsCall
  covers a :=
    let ⟨x, hx⟩ := I.covers a
    ⟨{ x with continuation := .stop }, stop a x hx, trivial⟩

/-- Inputs passed as the Clight values `args a`, from every memory and call continuation. -/
def clightCallInputs {A : Type} (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (args : A → List Concrete.Value) : Inputs A (ClightCall program runtime) :=
  (clightInputs program runtime args).atCalls fun _ _ h => h

/-- An execution of a call of a function with a call-free body that returns `v` to `stop`, from a
state of `CallFreeState function .stop`, rebased onto the call continuation of the call `x`, is
an execution of `clightSystem` from `x` that ends with `v`. -/
theorem clightSystem_ends_of_steps {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {x : ClightCall program runtime} (hk : x.continuation.IsCall)
    (hbody : function.body.callFree = true)
    {q : ClightSemantics.State (clightModel program runtime)}
    (hq : ClightSemantics.CallFreeState function .stop q)
    {traces : List (clightModel program runtime).Trace} {v : Concrete.Value}
    {memory : Memory.State}
    (steps : ClightSemantics.Steps (clightModel program runtime)
      (Clight1FunctionEntry program runtime) q traces (.returning v .stop memory)) :
    (clightSystem program runtime function).Ends x (q.rebase x.continuation) v := by
  suffices ∀ q traces target, ClightSemantics.CallFreeState function .stop q →
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        q traces target → target = .returning v .stop memory →
      (clightSystem program runtime function).Ends x (q.rebase x.continuation) v from
    this q traces _ hq steps rfl
  intro q traces target hq steps
  induction steps with
  | refl =>
    intro htarget
    subst htarget
    exact absurd rfl (hq.ne_returning _ _ _)
  | @cons source _ _ _ _ hstep rest ih =>
    intro htarget
    have hnf : ∀ v', ¬ (clightSystem program runtime function).Final x
        (source.rebase x.continuation) v' := by
      rintro v' ⟨m', h⟩
      cases hq <;> simp [ClightSemantics.State.rebase] at h
    rcases hq.step hbody (by exact trivial) hstep with hq₁ | ⟨v₁, m₁, rfl⟩
    · exact .step hnf ⟨_, hstep.rebase hk⟩ (ih hq₁ htarget)
    · cases rest with
      | refl =>
        cases htarget
        refine .step hnf ⟨_, hstep.rebase hk⟩ (.final ⟨memory, ?_⟩)
        rw [ClightSemantics.Continuation.callContinuation_of_isCall hk]
        rfl
      | cons hstep' _ => exact absurd hstep' ClightSemantics.Step.not_returning_stop

/-- The executions of `clightSystem` from a call with a call continuation of a function with a
call-free body are deterministic up to their end: every state they reach is a state of
`CallFreeState` (one successor, `CallFreeState.step_unique` with `Concrete.Laws.stepFunctional`)
or returns to the call continuation (final, with one outcome). -/
theorem clightSystem_deterministic {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {x : ClightCall program runtime} (hk : x.continuation.IsCall)
    (hbody : function.body.callFree = true) :
    (clightSystem program runtime function).Deterministic x := by
  have hfinal : ∀ v m, (clightSystem program runtime function).Final x
      (.returning v x.continuation m) v := fun v m =>
    ⟨m, by rw [ClightSemantics.Continuation.callContinuation_of_isCall hk]⟩
  have inv : ∀ q q', (clightSystem program runtime function).Reaches x q q' →
      (ClightSemantics.CallFreeState function x.continuation q ∨
        ∃ v m, q = .returning v x.continuation m) →
      (ClightSemantics.CallFreeState function x.continuation q' ∨
        ∃ v m, q' = .returning v x.continuation m) := by
    intro q q' hr
    induction hr with
    | refl => exact id
    | step hnf hstep _ ih =>
      rintro (hq | ⟨v, m, rfl⟩)
      · obtain ⟨_, hstep⟩ := hstep
        exact ih (hq.step hbody hk hstep)
      · exact absurd (hfinal v m) (hnf v)
  intro q hr
  have hq := inv _ _ hr (.inl .calling)
  refine ⟨fun hnf a b ha hb => ?_, fun y y' hy hy' => ?_⟩
  · rcases hq with hq | ⟨v, m, rfl⟩
    · obtain ⟨_, ha⟩ := ha
      obtain ⟨_, hb⟩ := hb
      exact (hq.step_unique (stepFunctional program runtime) ha hb).2
    · exact absurd (hfinal v m) (hnf v)
  · obtain ⟨m, h⟩ := hy
    obtain ⟨m', h'⟩ := hy'
    exact (ClightSemantics.State.returning.inj (h.symm.trans h')).1

/-- **Lean source → C correctness for a call-free body.** When the body of `function` has no call and no
builtin (`Clight.Statement.callFree`) and every represented call of `function` has a run that
returns a value that `Rep` relates to `f a` (the existential form), every execution of
`clightSystem` from a represented call with a call continuation ends, and every outcome at which it
ends represents `f a`: the executions of such a call are deterministic
(`clightSystem_deterministic`), and the run of the call with the continuation `stop` is, rebased,
the execution of the call with every call continuation (`clightSystem_ends_of_steps`). `stop` says
that `I` does not depend on the continuation. -/
theorem totalCorrect_of_callFree_values {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {I : Inputs A (ClightCall program runtime)}
    (stop : ∀ a x, I.Rep a x → I.Rep a { x with continuation := .stop })
    {Rep : B → Concrete.Value → Prop} {distinguishes : ∀ b b' v, Rep b v → Rep b' v → b = b'}
    {f : A → B} (hbody : function.body.callFree = true)
    (h : ReturnsCorrectly (clightRun program runtime function) I
      (clightValueOutputs program runtime Rep distinguishes) f) :
    TotalCorrect (clightSystem program runtime function) (I.atCalls stop)
      (clightValueOutputs program runtime Rep distinguishes) f := by
  refine ReturnsCorrectly.totalCorrect (fun _ _ hx => clightSystem_deterministic hx.2 hbody) ?_
  rintro a x ⟨hx, hk⟩
  obtain ⟨v, ⟨_, _, steps⟩, hrep⟩ := h a { x with continuation := .stop } (stop a x hx)
  exact ⟨v, clightSystem_ends_of_steps hk hbody .calling steps, hrep⟩

/-- **Lean source → C correctness for a call-free body, one value per result.**
`totalCorrect_of_callFree_values` for the outputs `clightOutputs program runtime out inj`: every
execution of `clightSystem` from a represented call with a call continuation ends, and every
outcome at which it ends is `out (f a)`. -/
theorem totalCorrect_of_callFree {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {I : Inputs A (ClightCall program runtime)}
    (stop : ∀ a x, I.Rep a x → I.Rep a { x with continuation := .stop })
    {out : B → Concrete.Value} {inj : ∀ b b', out b = out b' → b = b'} {f : A → B}
    (hbody : function.body.callFree = true)
    (h : ReturnsCorrectly (clightRun program runtime function) I
      (clightOutputs program runtime out inj) f) :
    TotalCorrect (clightSystem program runtime function) (I.atCalls stop)
      (clightOutputs program runtime out inj) f :=
  totalCorrect_of_callFree_values (Rep := fun b v => v = out b)
    (distinguishes := fun b b' _ h h' => inj b b' (h.symm.trans h')) stop hbody h

/-- **Lean source → C correctness from `EndToEnd.Returns`, for a call-free body.** If the body of `function`
is call-free and the call on the scalars `enc a` returns the scalar `res (f a)` for every `a` (the
form of `f.certified.returns`), and `scalarValue ∘ res` is injective, then in every runtime
interface every execution of `clightSystem` from a call on `(enc a).map scalarValue` with a call
continuation ends, and it ends with `scalarValue (res (f a))`. -/
theorem totalCorrect_of_returns {A B : Type} {program : CheckedProgram}
    {function : Clight.Function} {enc : A → List CertiLean.Runtime.Scalar}
    {res : B → CertiLean.Runtime.Scalar}
    (inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b') {f : A → B}
    (hbody : function.body.callFree = true) (h : ∀ a, Returns program function (enc a) (res (f a)))
    (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem program runtime function)
      (clightCallInputs program runtime fun a => (enc a).map scalarValue)
      (clightOutputs program runtime (fun b => scalarValue (res b)) inj) f :=
  totalCorrect_of_callFree (fun _ _ h => h) hbody (returnsCorrectly_of_returns inj h runtime)

mutual
/-- Code whose join points `Guard.scopedOk` accepts has no `dec` and no `del`. -/
theorem releaseFree_of_scopedOk :
    ∀ (scope : List Name) (c : Code .impure), Guard.scopedOk scope c = true → releaseFree c = true
  | scope, .let _ k, h => releaseFree_of_scopedOk scope k h
  | scope, .cases ⟨_, _, _, alts⟩, h => releaseFreeAlts_of_altsScopedOk scope alts h
  | _, .return _, _ => rfl
  | scope, .jp (.mk x _ _ _ b) k, h => by
      simp only [Guard.scopedOk, Bool.and_eq_true] at h
      simp only [releaseFree, releaseFreeFunDecl, Bool.and_eq_true]
      exact ⟨releaseFree_of_scopedOk scope b h.1.2, releaseFree_of_scopedOk (x.name :: scope) k h.2⟩
  | _, .jmp _ _, _ => rfl
  | _, .fun .., h | _, .unreach .., h | _, .oset .., h | _, .uset .., h
  | _, .sset .., h | _, .setTag .., h | _, .inc .., h | _, .dec .., h | _, .del .., h => by
      simp [Guard.scopedOk] at h
  termination_by structural _ c _ => c

/-- The alternatives of an array that `Guard.altsScopedOk` accepts have no `dec` and no `del`. -/
theorem releaseFreeAlts_of_altsScopedOk :
    ∀ (scope : List Name) (alts : Array (Alt .impure)), Guard.altsScopedOk scope alts = true →
      releaseFreeAlts alts = true
  | scope, ⟨alts⟩, h => releaseFreeAltList_of_altListScopedOk scope alts h
  termination_by structural _ alts _ => alts

/-- The alternatives of a list that `Guard.altListScopedOk` accepts have no `dec` and no `del`. -/
theorem releaseFreeAltList_of_altListScopedOk :
    ∀ (scope : List Name) (alts : List (Alt .impure)), Guard.altListScopedOk scope alts = true →
      releaseFreeAltList alts = true
  | _, [], _ => rfl
  | scope, a :: alts, h => by
      simp only [Guard.altListScopedOk, Bool.and_eq_true] at h
      simp only [releaseFreeAltList, Bool.and_eq_true]
      exact ⟨releaseFreeAlt_of_altScopedOk scope a h.1,
        releaseFreeAltList_of_altListScopedOk scope alts h.2⟩
  termination_by structural _ alts _ => alts

/-- An alternative that `Guard.altScopedOk` accepts has no `dec` and no `del`. -/
theorem releaseFreeAlt_of_altScopedOk :
    ∀ (scope : List Name) (alt : Alt .impure), Guard.altScopedOk scope alt = true →
      releaseFreeAlt alt = true
  | _, .alt .., h => by simp [Guard.altScopedOk] at h
  | scope, .ctorAlt _ k _, h => releaseFree_of_scopedOk scope k h
  | scope, .default k, h => releaseFree_of_scopedOk scope k h
  termination_by structural _ alt _ => alt
end

/-- The summaries of call-free code: literals by `Model.literal?` (the literal relation of the
source model, `Model.literal?_iff`), and no call. -/
def literalSummaries : Readback.Summaries Model.rt :=
  { literal := Model.literal?, call := fun _ _ _ => none }

/-- **A readback of call-free code is a run at `literalPrimitives`.** If the denotation of a body
whose join points are lexically scoped (`Guard.scopedOk`) with `literalSummaries` returns `r` in
`s'`, the body has a run from `s` to `r` in `s'` in the model of `literalPrimitives`. The body has
no `dec` and no `del` (`releaseFree_of_scopedOk`), so the empty reference effects of
`literalPrimitives` do not matter (`Source.exec_withReferenceEffects`). -/
theorem exec_literalPrimitives_of_denote {code : Code .impure}
    (hscoped : Guard.scopedOk [] code = true) {s s' : Model.rt.State} {r : Model.rt.Value}
    (h : Readback.denote literalSummaries code Readback.JoinDen.empty s = some (r, s')) :
    Exec (CertiLean.Runtime.model literalPrimitives) JoinEnv.empty s code (.returned r s') :=
  exec_withReferenceEffects
    (rt := withCall Model.rt (CertiLean.Runtime.model literalPrimitives).call)
    (decrement := literalPrimitives.decrement) (delete := literalPrimitives.delete)
    (Readback.denote_sound (σ := literalSummaries)
      (c := (CertiLean.Runtime.model literalPrimitives).call)
      (fun _ _ _ _ h => Model.literal?_iff.1 h) (fun _ _ _ _ _ h => by cases h)
      (Guard.scopedOk_sound [] code hscoped) (Readback.JoinsRealize.nil _ _ JoinEnv.empty) h)
    (releaseFree_of_scopedOk [] code hscoped) joinsReleaseFree_empty

/-- **The existential form at Clight, from compiler IR → C refinement and a readback equation.** A refinement whose
contract holds for `literalPrimitives`, a body whose join points are lexically scoped
(`Guard.scopedOk`), and the equation that the denotation of the body with `literalSummaries` from
the entry state of every input returns the scalar `res (f a)`, give in every runtime interface a
run of every represented call of `function` that returns `scalarValue (res (f a))`. This is the
existential form; `totalCorrect_of_callFree` turns it into total correctness when the Clight body is
call-free. For a call-free body of scalar parameters the kernel checks the readback equation by
`rfl` on each constructor of the parameters its `cases` blocks examine
(`tests/CertiLeanTest/Readback/Claim.lean`). -/
theorem returnsCorrectly_of_refines_denote {A B : Type} {program : CheckedProgram}
    {function : Clight.Function} {parameters : List (Param .impure)} {code : Code .impure}
    {contract : Primitives → Prop} (refines : Refines program function parameters code contract)
    (holds : contract literalPrimitives) {enc : A → List CertiLean.Runtime.Scalar}
    {res : B → CertiLean.Runtime.Scalar}
    (inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b') {f : A → B}
    (typed : ∀ a, (enc a).map Scalar.impureType = parameters.map (·.type))
    (hscoped : Guard.scopedOk [] code = true)
    (readback : ∀ a, (Readback.denote literalSummaries code Readback.JoinDen.empty
      (entryState parameters (enc a))).map Prod.fst = some (.scalar (res (f a))))
    (runtime : Concrete.Runtime.Interface) :
    ReturnsCorrectly (clightRun program runtime function)
      (clightInputs program runtime fun a => (enc a).map scalarValue)
      (clightOutputs program runtime (fun b => scalarValue (res b)) inj) f :=
  returnsCorrectly_of_refines refines holds inj typed (fun a => by
    obtain ⟨⟨r, s'⟩, h, e⟩ := Option.map_eq_some_iff.1 (readback a)
    simp only at e
    subst e
    exact ⟨s', exec_literalPrimitives_of_denote hscoped h⟩)
    runtime

/-! ### The value that a call returns, from partial correctness -/

/-- An execution of a call to the continuation `stop` that returns `v`, from any state `q`, is an
execution of `clightSystem` from a call `x` with the continuation `stop` that ends with `v`: the
states before the last have a step, so they are not `returning _ .stop _`
(`Step.not_returning_stop`), the final states of `x`. No invariant of `q` is needed, since no
continuation is rebased. -/
theorem clightSystem_ends_of_returning_stop {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {x : ClightCall program runtime} (hx : x.continuation = .stop)
    {q : ClightSemantics.State (clightModel program runtime)}
    {traces : List (clightModel program runtime).Trace} {v : Concrete.Value}
    {memory : Memory.State}
    (steps : ClightSemantics.Steps (clightModel program runtime)
      (Clight1FunctionEntry program runtime) q traces (.returning v .stop memory)) :
    (clightSystem program runtime function).Ends x q v := by
  suffices ∀ q traces target, ClightSemantics.Steps (clightModel program runtime)
      (Clight1FunctionEntry program runtime) q traces target →
      target = .returning v .stop memory → (clightSystem program runtime function).Ends x q v from
    this q traces _ steps rfl
  intro q traces target steps
  induction steps with
  | refl =>
    intro htarget
    subst htarget
    exact .final ⟨memory, by rw [hx]; rfl⟩
  | @cons source _ _ _ _ hstep _ ih =>
    intro htarget
    refine .step ?_ ⟨_, hstep⟩ (ih htarget)
    rintro v' ⟨m', hq⟩
    rw [hx] at hq
    subst hq
    exact ClightSemantics.Step.not_returning_stop hstep

/-- **The value that a call returns is the specified one (partial correctness, every program).** Let partial correctness
hold for `f` over the runs of `clightSystem program runtime function`, with inputs `I` that
represent `a` by the call on the Clight values of `arguments` from the empty memory and the
continuation `stop` (`hrep`). If the call on `arguments` returns the scalar `result` at `runtime`
(`EndToEnd.ReturnsAt`), then the outputs `O` represent `f a` by the Clight value of `result` (the
run from the empty memory to `stop`, `clightSystem_ends_of_returning_stop`). For the outputs
`clightOutputs program runtime out _` this is `scalarValue result = out (f a)`
(`ReturnsAt.of_totalCorrect`); for `clightValueOutputs program runtime Rep _` it is
`Rep (f a) (scalarValue result)`. -/
theorem _root_.CertiLean.EndToEnd.ReturnsAt.rep_of_partialCorrect {A B : Type}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {I : Inputs A (ClightCall program runtime)}
    {O : Outputs (ClightCall program runtime) B Concrete.Value} {f : A → B}
    (partialCorrect : PartialCorrect (clightSystem program runtime function).Run I O f) {a : A}
    {arguments : List CertiLean.Runtime.Scalar}
    (hrep : I.Rep a ⟨arguments.map scalarValue, Memory.empty, .stop⟩)
    {result : CertiLean.Runtime.Scalar}
    (returns : ReturnsAt program runtime function arguments result) :
    O.Rep ⟨arguments.map scalarValue, Memory.empty, .stop⟩ (f a) (scalarValue result) :=
  let ⟨_, _, steps⟩ := returns Memory.empty .stop
  partialCorrect a _ hrep _ (clightSystem_ends_of_returning_stop rfl steps)

/-- **A call that returns, with the result written as the Lean definition applied (every program,
one runtime interface).** Let `f.certified.total` hold at `runtime` in the form that certify states
for a scalar result (`TotalCorrect` over `clightSystem program runtime function` from the call
inputs `args` to the outputs `fun b => scalarValue (res b)`), and let `arguments` be scalars whose
Clight values are `args a`. If the call on `arguments` returns some scalar `result` at `runtime`
(`EndToEnd.ReturnsAt`, for example the scalar that `f.certified.returns` computes with the
interpreter), it returns `res (f a)`: the scalars have the same Clight value
(`ReturnsAt.rep_of_partialCorrect`). `runtime` is a parameter: a total and a `ReturnsAt` at the
runtime interfaces that meet a contract give the conclusion at those. -/
theorem _root_.CertiLean.EndToEnd.ReturnsAt.of_totalCorrect {A B : Type}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {args : A → List Concrete.Value}
    {res : B → CertiLean.Runtime.Scalar}
    {inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b'} {f : A → B}
    (total : TotalCorrect (clightSystem program runtime function)
      (clightCallInputs program runtime args)
      (clightOutputs program runtime (fun b => scalarValue (res b)) inj) f)
    {a : A} {arguments : List CertiLean.Runtime.Scalar}
    (hargs : arguments.map scalarValue = args a) {result : CertiLean.Runtime.Scalar}
    (returns : ReturnsAt program runtime function arguments result) :
    ReturnsAt program runtime function arguments (res (f a)) := by
  have same : scalarValue result = scalarValue (res (f a)) :=
    returns.rep_of_partialCorrect total.partialCorrect (I := clightCallInputs program runtime args)
      ⟨hargs, trivial⟩
  unfold ReturnsAt at returns ⊢
  rw [← same]
  exact returns

/-- **A call that returns at every runtime interface, with the result written as the Lean
definition applied (every program).** `f.certified.total` at every runtime interface, in the form
certify states for a scalar result, and `Returns` of the call on scalars whose Clight values are
`args a` give `Returns` of `res (f a)`: `ReturnsAt.of_totalCorrect` at each runtime interface. -/
theorem _root_.CertiLean.EndToEnd.Returns.of_totalCorrect {A B : Type}
    {program : CheckedProgram} {function : Clight.Function}
    {args : A → List Concrete.Value} {res : B → CertiLean.Runtime.Scalar}
    {inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b'} {f : A → B}
    (total : ∀ runtime, TotalCorrect (clightSystem program runtime function)
      (clightCallInputs program runtime args)
      (clightOutputs program runtime (fun b => scalarValue (res b)) inj) f)
    {a : A} {arguments : List CertiLean.Runtime.Scalar}
    (hargs : arguments.map scalarValue = args a) {result : CertiLean.Runtime.Scalar}
    (returns : Returns program function arguments result) :
    Returns program function arguments (res (f a)) :=
  returns_iff_forall_returnsAt.2 fun runtime =>
    (returns_iff_forall_returnsAt.1 returns runtime).of_totalCorrect (total runtime) hargs


/-! ### The value that a call returns, from total correctness -/

/-- An execution of `clightSystem` from the call `x` that ends with `v` from the state `q` is a
sequence of Clight steps from `q` to the returning state with the value `v` and the continuation
`x.continuation.callContinuation` (a final state of `x`), for some traces and final memory. -/
theorem clightSystem_steps_of_ends {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {x : ClightCall program runtime}
    {q : ClightSemantics.State (clightModel program runtime)} {v : Concrete.Value}
    (ends : (clightSystem program runtime function).Ends x q v) :
    ∃ traces finalMemory, ClightSemantics.Steps (clightModel program runtime)
      (Clight1FunctionEntry program runtime) q traces
      (.returning v x.continuation.callContinuation finalMemory) := by
  induction ends with
  | final hfinal =>
    obtain ⟨memory, rfl⟩ := hfinal
    exact ⟨[], memory, .refl _⟩
  | step _ hstep _ ih =>
    obtain ⟨trace, hstep⟩ := hstep
    obtain ⟨traces, memory, steps⟩ := ih
    exact ⟨trace :: traces, memory, .cons hstep steps⟩

/-- **A call returns the Lean definition applied, from total correctness at any output relation that pins
the result scalar (every program, one runtime interface).** Let `f.certified.total` hold at
`runtime` from the call inputs `fun a => (enc a).map scalarValue` to the outputs
`clightValueOutputs program runtime Rep _`, where every value that `Rep` relates to a result `b`
is the Clight value of the scalar `res b` (`value`). Then for every `a` the call on the scalars
`enc a` returns the scalar `res (f a)` from every memory and every call continuation of `runtime`
(`EndToEnd.ReturnsAtCalls`): the execution from that call halts (`Terminates`), so one of its
executions ends (`StepSystem.Halts.ends`), at an outcome that `Rep` relates to `f a`
(`PartialCorrect`), which is `scalarValue (res (f a))` by `value`, and that execution is the run
(`clightSystem_steps_of_ends`). No `Returns` of the row is a premise, and `res` need not be
injective: the tagged `Nat` results of `MemRep.nat` (`res n = .uint64 (taggedWord n)`,
`MemRep.nat_value`) are injective only below `2 ^ 63`. `ReturnsAtCalls.of_totalCorrect` is the
case `Rep b v := v = scalarValue (res b)`. -/
theorem _root_.CertiLean.EndToEnd.ReturnsAtCalls.of_totalValue {A B : Type}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {enc : A → List CertiLean.Runtime.Scalar}
    {res : B → CertiLean.Runtime.Scalar} {Rep : B → Concrete.Value → Prop}
    {distinguishes : ∀ b b' v, Rep b v → Rep b' v → b = b'} {f : A → B}
    (value : ∀ b v, Rep b v → v = scalarValue (res b))
    (total : TotalCorrect (clightSystem program runtime function)
      (clightCallInputs program runtime fun a => (enc a).map scalarValue)
      (clightValueOutputs program runtime Rep distinguishes) f) (a : A) :
    ReturnsAtCalls program runtime function (enc a) (res (f a)) := by
  intro initialMemory continuation call
  let x : ClightCall program runtime := ⟨(enc a).map scalarValue, initialMemory, continuation⟩
  have rep : (clightCallInputs program runtime fun a => (enc a).map scalarValue).Rep a x :=
    ⟨rfl, call⟩
  obtain ⟨v, ends⟩ := (total.terminates a x rep).ends
  have same : v = scalarValue (res (f a)) := value _ _ (total.partialCorrect a x rep v ends)
  subst same
  exact clightSystem_steps_of_ends ends

/-- **A call returns the Lean definition applied, from total correctness (every program, one runtime
interface).** Let `f.certified.total` hold at `runtime` in the form that certify states for scalar
arguments and a scalar result (`TotalCorrect` over `clightSystem program runtime function` from
the call inputs `fun a => (enc a).map scalarValue` to the outputs `fun b => scalarValue (res b)`).
Then for every `a` the call on the scalars `enc a` returns the scalar `res (f a)` from every
memory and every call continuation of `runtime` (`EndToEnd.ReturnsAtCalls`):
`ReturnsAtCalls.of_totalValue` at `Rep b v := v = scalarValue (res b)`. No `Returns` of the row
is a premise. `runtime` is a parameter: a total at every runtime interface, at every
`GeneratedRuntime base program dispatcherIds` or at `EndToEnd.dispatcher program` gives the
conclusion there (`f.certified.returnsAtCalls`). The total covers only call continuations
(`clightCallInputs`); `ReturnsAt` at the same runtime interface follows (`ReturnsAt.of_atCalls`,
Simulation/Runtime/ReturnsAt.lean). -/
theorem _root_.CertiLean.EndToEnd.ReturnsAtCalls.of_totalCorrect {A B : Type}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {enc : A → List CertiLean.Runtime.Scalar}
    {res : B → CertiLean.Runtime.Scalar}
    {inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b'} {f : A → B}
    (total : TotalCorrect (clightSystem program runtime function)
      (clightCallInputs program runtime fun a => (enc a).map scalarValue)
      (clightOutputs program runtime (fun b => scalarValue (res b)) inj) f) (a : A) :
    ReturnsAtCalls program runtime function (enc a) (res (f a)) :=
  ReturnsAtCalls.of_totalValue (Rep := fun b v => v = scalarValue (res b))
    (distinguishes := fun b b' _ h h' => inj b b' (h.symm.trans h')) (fun _ _ h => h) total a

end CertiLean.Source.Claim
