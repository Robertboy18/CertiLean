/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Entry

/-! # Carry a checked Clight entry through a compiler and a machine model

A backend relates checked programs to actual artifacts. The relation can
record compilation choices and evidence for each choice. The target model
accounts for all outcomes, including divergence and failure.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318 Concrete

/-- A nonempty set of initial states, all of which run to the specified word. -/
structure EntryResult (p : CheckedProgram) (rt : Concrete.Runtime.Interface) (w : UInt32) : Prop where
  initial : ∃ s, ClightSemantics.InitialState (clightModel p rt) p.input s
  runs : ∀ s, ClightSemantics.InitialState (clightModel p rt) p.input s → RunsToFinal p rt s w

/-- The target supplies its own observations and interpretation of a silent
return. A world includes external calls or other environment choices. -/
structure Target (Artifact World Outcome : Type) where
  behaves : Artifact → World → Outcome → Prop
  returns : UInt32 → Outcome
  worlds : Nonempty World
  faithful : Function.Injective returns

namespace Target

variable {A W B A' W' B' : Type} (t : Target A W B)

/-- The expected observation occurs and no other behavior is possible. -/
def Exact (a : A) (w : UInt32) : Prop :=
  ∀ world b, t.behaves a world b ↔ b = t.returns w

/-- A backend must justify every artifact accepted by its compilation relation. -/
def Correct {S : Type} (source : S → UInt32 → Prop) (compiles : S → A → Prop) : Prop :=
  ∀ {p a w}, compiles p a → source p w → t.Exact a w

/-- A further translation has to account for every target behavior, map
silent results correctly and supply at least one run in every world. -/
structure Extension (u : Target A' W' B') (link : A → A' → Prop) where
  observe : B → B'
  returns : ∀ w, observe (t.returns w) = u.returns w
  live : ∀ {a a'}, link a a' → ∀ env, ∃ b, u.behaves a' env b
  sound : ∀ {a a'}, link a a' → ∀ env b, u.behaves a' env b →
    ∃ world result, t.behaves a world result ∧ observe result = b

variable {t} {S : Type} {source : S → UInt32 → Prop} {compiles : S → A → Prop}

/-- The same artifact cannot certify two distinct result words. -/
theorem Exact.unique {a : A} {m n : UInt32} (h : t.Exact a m) (k : t.Exact a n) : m = n := by
  obtain ⟨world⟩ := t.worlds
  exact t.faithful ((k world _).mp ((h world _).mpr rfl))

/-- Backward simulation gives uniqueness. Existence also rules out a stuck target. -/
theorem exact_of_live {a : A} {w : UInt32}
    (live : ∀ world, ∃ b, t.behaves a world b)
    (only : ∀ world b, t.behaves a world b → b = t.returns w) : t.Exact a w := by
  intro world b
  refine ⟨only world b, ?_⟩
  obtain ⟨y, run⟩ := live world
  intro eq
  rwa [eq, ← only world y run]

/-- Compose through an intermediate artifact without assuming that the
second machine is deterministic or that compilation always succeeds. -/
theorem Correct.extend {u : Target A' W' B'} {link : A → A' → Prop}
    (h : t.Correct source compiles) (step : t.Extension u link) :
    u.Correct source (fun p a' => ∃ a, compiles p a ∧ link a a') := by
  rintro p a' w ⟨a, compiled, linked⟩ entry
  apply exact_of_live (step.live linked)
  intro env y run
  obtain ⟨world, result, before, rfl⟩ := step.sound linked env y run
  rw [(h compiled entry world result).mp before, step.returns]

/-- Compile a whole input family. The existence proof is required for
every input and the selected artifact comes with its compilation evidence. -/
theorem Correct.family {ι : Type} {program : ι → S} {result : ι → UInt32}
    (h : t.Correct source compiles) (entry : ∀ i, source (program i) (result i))
    (success : ∀ i, ∃ a, compiles (program i) a) :
    ∃ code : ι → A, ∀ i, compiles (program i) (code i) ∧ t.Exact (code i) (result i) := by
  let code := fun i => Classical.choose (success i)
  have compiled (i) : compiles (program i) (code i) := Classical.choose_spec (success i)
  exact ⟨code, fun i => ⟨compiled i, h (compiled i) (entry i)⟩⟩

end Target
end CertiLean.EndToEnd
