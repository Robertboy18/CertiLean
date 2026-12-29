/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Source.Claim.Memory
public import Init.System.ST

/-!
# Reading stateful results from a single execution

The return channel can carry a result or an exception while the memory
channel describes the final state. The two observations must refer to the
same input and outcome, even when execution is nondeterministic.
-/

@[expose] public section

namespace CertiLean.Source.Claim

variable {X Y Q A B C D : Type}

/-- Read a result through two observations that together determine it.
Neither observation has to determine the whole result on its own. -/
def Outputs.joint (left : Outputs X C Y) (right : Outputs X D Y)
    (view : B → C × D) (inj : Function.Injective view) : Outputs X B Y where
  Rep x b y := left.Rep x (view b).1 y ∧ right.Rep x (view b).2 y
  distinguishes x _ _ y h k := inj (Prod.ext
    (left.distinguishes x _ _ y h.1 k.1) (right.distinguishes x _ _ y h.2 k.2))

/-- Prove termination once. The second observation must hold for every
return from the same system, even on runs ending in an exception. -/
theorem totalCorrect_joint_iff {S : StepSystem X Q Y} {I : Inputs A X}
    {left : Outputs X C Y} {right : Outputs X D Y}
    {view : B → C × D} {inj : Function.Injective view} {f : A → B} :
    TotalCorrect S I (left.joint right view inj) f ↔
      TotalCorrect S I left (fun a => (view (f a)).1) ∧
      PartialCorrect S.Run I right (fun a => (view (f a)).2) := by
  constructor
  · exact fun h => ⟨⟨fun a x hx y r => (h.1 a x hx y r).1, h.2⟩,
      fun a x hx y r => (h.1 a x hx y r).2⟩
  · exact fun ⟨h, k⟩ => ⟨fun a x hx y r => ⟨h.1 a x hx y r, k a x hx y r⟩, h.2⟩

/-- Retaining extra observations changes neither termination nor the
answer. For Clight, take `clightSystem_projection` to reuse a return-value
proof while inspecting the final memory. -/
theorem StepSystem.Projection.totalCorrect_iff {Z : Type}
    {T : StepSystem X Q Z} {S : StepSystem X Q Y} {g : Z → Y}
    (p : T.Projection S g) {I : Inputs A X} {O : Outputs X B Y} {f : A → B} :
    TotalCorrect T I (O.comap g) f ↔ TotalCorrect S I O f := by
  refine ⟨p.totalCorrect, fun h => ⟨?_, ?_⟩⟩
  · intro a x hx z hz
    apply h.1 a x hx (g z)
    rw [StepSystem.Run, p.start]
    exact p.ends hz
  · intro a x hx
    rw [← p.start]
    have halts := h.2 a x hx
    generalize S.start x = q at halts ⊢
    induction halts with
    | final hf =>
      obtain ⟨_, ht, _⟩ := (p.final _ _ _).mp hf
      exact .final ht
    | step ex _ ih =>
      obtain ⟨q, hq⟩ := ex
      exact .step ⟨q, (p.step _ _).mp hq⟩ fun r hr => ih r ((p.step _ _).mpr hr)

variable {ε σ α : Type}

/-- Lean macros use this result type. On failure the state is the one
returned with the exception, which can differ from the initial state. -/
def Outputs.eState (result : Outputs X (Except ε α) Y) (state : Outputs X σ Y) :
    Outputs X (EStateM.Result ε σ α) Y :=
  result.joint state (fun
    | .ok a s => (.ok a, s)
    | .error e s => (.error e, s)) (by
      intro x y
      cases x <;> cases y <;> simp)

/-- Running the elaborator stack ends in an `EIO` action. Its world token
is opaque. A separate proof must account for it and any modeled effects. -/
def Outputs.est (result : Outputs X (Except ε α) Y)
    (world : Outputs X (ST.Internal.Void σ) Y) : Outputs X (EST.Out ε σ α) Y :=
  result.joint world (fun
    | .ok a s => (.ok a, s)
    | .error e s => (.error e, s)) (by
      intro x y
      cases x <;> cases y <;> simp)

section
variable {U Z P W : Type}

/-- Interpret a returned object by running it. The caller selects the context
and the argument. A missing entry or an unrepresentable argument cannot serve
as evidence of correct behavior. All observations together determine the result. -/
def Outputs.byApplication
    (applyAt : X → Y → U → StepSystem Z P W)
    (arguments : X → Y → U → Option (Inputs C Z))
    (results : U → Outputs Z D W)
    (observe : B → U → C → D) (separates : Function.Injective observe) : Outputs X B Y where
  Rep x b y := ∀ u, ∃ inputs, arguments x y u = some inputs ∧
    TotalCorrect (applyAt x y u) inputs (results u) (observe b u)
  distinguishes x b b' y first second := by
    apply separates
    funext u
    obtain ⟨inputs, found, h⟩ := first u
    obtain ⟨other, same, k⟩ := second u
    cases Option.some.inj (found.symm.trans same)
    exact h.unique k

/-- Combine a total proof for a closure producer with a proof for every
application from its actual final state. Neither system needs to be deterministic.
The producer's result representation can be a lower-level description of the
returned closure. -/
theorem TotalCorrect.byApplication {S : StepSystem X Q Y} {I : Inputs A X}
    {V : Type} {layout : Outputs X V Y} {g : A → V}
    (producer : TotalCorrect S I layout g)
    (applyAt : X → Y → U → StepSystem Z P W)
    (arguments : X → Y → U → Option (Inputs C Z))
    (results : U → Outputs Z D W)
    (observe : B → U → C → D) (separates : Function.Injective observe) (f : A → B)
    (calls : ∀ a x, I.Rep a x → ∀ y, S.Run x y → layout.Rep x (g a) y →
      ∀ u, ∃ inputs, arguments x y u = some inputs ∧
        TotalCorrect (applyAt x y u) inputs (results u) (observe (f a) u)) :
    TotalCorrect S I (Outputs.byApplication applyAt arguments results observe separates) f :=
  ⟨fun a x hx y hy => calls a x hx y hy (producer.1 a x hx y hy), producer.2⟩

/-- Reuse a source certificate with a different calling convention. The
concrete input determines which old specification applies. All possible
representations of a new argument must give the requested result. -/
theorem TotalCorrect.reindex {S : StepSystem X Q Y} {I : Inputs A X}
    {O : Outputs X B Y} {f : A → B} (h : TotalCorrect S I O f)
    {J : Inputs C X} {g : C → B}
    (pack : ∀ c x, J.Rep c x → ∃ a, I.Rep a x ∧ f a = g c) :
    TotalCorrect S J O g := by
  constructor
  · intro c x hx y run
    obtain ⟨a, ha, value⟩ := pack c x hx
    rw [← value]
    exact h.1 a x ha y run
  · intro c x hx
    obtain ⟨a, ha, _⟩ := pack c x hx
    exact h.2 a x ha

/-- Certify a returned function with one certificate for its entry point.
For each reachable closure the caller supplies a representation for the
remaining arguments. Packing those with the captured values must give
valid inputs to the entry point, in the very same concrete call. No new
termination or execution proof is needed at each partial application. -/
theorem TotalCorrect.byCallee {S : StepSystem X Q Y} {I : Inputs A X}
    {V E : Type} {layout : Outputs X V Y} {g : A → V}
    (producer : TotalCorrect S I layout g)
    {T : StepSystem Z P W} {J : Inputs E Z} {O : Outputs Z D W} {target : E → D}
    (callee : TotalCorrect T J O target)
    (arguments : X → Y → U → Option (Inputs C Z))
    (observe : B → U → C → D) (separates : Function.Injective observe) (f : A → B)
    (pack : ∀ a x, I.Rep a x → ∀ y, S.Run x y → layout.Rep x (g a) y →
      ∀ u, ∃ inputs, arguments x y u = some inputs ∧
        ∀ c z, inputs.Rep c z → ∃ e, J.Rep e z ∧ target e = observe (f a) u c) :
    TotalCorrect S I
      (Outputs.byApplication (fun _ _ _ => T) arguments (fun _ => O) observe separates) f := by
  apply producer.byApplication
  intro a x hx y run h u
  obtain ⟨inputs, found, valid⟩ := pack a x hx y run h u
  exact ⟨inputs, found, callee.reindex valid⟩

end

end CertiLean.Source.Claim
