/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Claim

/-!
# Lean source → C correctness with the returned value and the final memory as outcome

`clightSystem` ends with the returned value only: its final states hide the final memory, so an
output relation over it can read only the memory of the call. A result that the call allocates (a
constructor object in a block that the call adds) cannot be read there. `clightMemorySystem` is the
same transition system whose outcome is the returned value together with the final memory, and
`clightMemoryRun` is its run relation as finite Clight executions.

* `StepSystem.Projection T S g`: `S` has the states, steps and start states of `T`, and its final
  states are those of `T` with the outcome mapped by `g`. Ends, termination, determinism and level
  (3) carry over from `T` to `S` (`Projection.ends`, `Projection.halts`,
  `Projection.deterministic`, `Projection.totalCorrect`), for the outputs pulled back along `g`
  (`Outputs.comap`).
* `clightSystem_projection`: `clightSystem` is the projection of `clightMemorySystem` along
  `Prod.fst`, so every total correctness result over `clightMemorySystem` gives one over `clightSystem`.
* `clightMemoryRun_of_clightRun`, `ReturnsCorrectly.memory`: a run of `clightRun` is a run of
  `clightMemoryRun` with its final memory.
* `memoryOutputs`: results represented by a relation on the returned value and the final memory.
-/

@[expose] public section

namespace CertiLean.Source.Claim

variable {A B X Y Y' : Type}

/-- The outputs `O` over the outcomes `g y'`: `y'` represents `b` when `g y'` does. -/
def Outputs.comap (O : Outputs X B Y) (g : Y' → Y) : Outputs X B Y' where
  Rep x b y' := O.Rep x b (g y')
  distinguishes x b b' y' := O.distinguishes x b b' (g y')

namespace StepSystem

variable {Q : Type}

/-- `S` is the projection of `T` along `g`: the two systems have the same steps and start states,
and the final states of `S` with outcome `y` are the final states of `T` with an outcome that `g`
maps to `y`. -/
structure Projection (T : StepSystem X Q Y') (S : StepSystem X Q Y) (g : Y' → Y) : Prop where
  /-- The steps agree. -/
  step : ∀ q q', S.Step q q' ↔ T.Step q q'
  /-- The start states agree. -/
  start : ∀ x, S.start x = T.start x
  /-- A final state of `S` with outcome `y` is a final state of `T` with an outcome mapped to
  `y`. -/
  final : ∀ x q y, S.Final x q y ↔ ∃ y', T.Final x q y' ∧ g y' = y

namespace Projection

variable {T : StepSystem X Q Y'} {S : StepSystem X Q Y} {g : Y' → Y}

/-- A state is final for `S` exactly when it is final for `T`. -/
theorem not_final_iff (h : Projection T S g) {x : X} {q : Q} :
    (∀ y, ¬ S.Final x q y) ↔ ∀ y', ¬ T.Final x q y' :=
  ⟨fun hS y' hT => hS _ ((h.final x q _).2 ⟨y', hT, rfl⟩),
    fun hT y hS => let ⟨y', hy', _⟩ := (h.final x q y).1 hS; hT y' hy'⟩

/-- An execution of `T` that ends with `y'` is an execution of `S` that ends with `g y'`. -/
theorem ends (h : Projection T S g) {x : X} {q : Q} {y' : Y'} (hends : T.Ends x q y') :
    S.Ends x q (g y') := by
  induction hends with
  | final hf => exact .final ((h.final x _ _).2 ⟨_, hf, rfl⟩)
  | step hnf hstep _ ih => exact .step (h.not_final_iff.2 hnf) ((h.step _ _).2 hstep) ih

/-- An execution of `S` that ends with `y` is an execution of `T` that ends with an outcome that
`g` maps to `y`. -/
theorem ends_inv (h : Projection T S g) {x : X} {q : Q} {y : Y} (hends : S.Ends x q y) :
    ∃ y', T.Ends x q y' ∧ g y' = y := by
  induction hends with
  | final hf =>
    obtain ⟨y', hf', hy⟩ := (h.final x _ _).1 hf
    exact ⟨y', .final hf', hy⟩
  | step hnf hstep _ ih =>
    obtain ⟨y', hends', hy⟩ := ih
    exact ⟨y', .step (h.not_final_iff.1 hnf) ((h.step _ _).1 hstep) hends', hy⟩

/-- The executions of `S` and `T` from a state reach the same states. -/
theorem reaches (h : Projection T S g) {x : X} {q q' : Q} (hr : S.Reaches x q q') :
    T.Reaches x q q' := by
  induction hr with
  | refl => exact .refl _
  | step hnf hstep _ ih => exact .step (h.not_final_iff.1 hnf) ((h.step _ _).1 hstep) ih

/-- A state from which every execution of `T` ends is one from which every execution of `S`
ends. -/
theorem halts (h : Projection T S g) {x : X} {q : Q} (hhalts : T.Halts x q) : S.Halts x q := by
  induction hhalts with
  | final hf => exact .final ((h.final x _ _).2 ⟨_, hf, rfl⟩)
  | step hex _ ih =>
    obtain ⟨q', hq'⟩ := hex
    exact .step ⟨q', (h.step _ _).2 hq'⟩ fun q'' hq'' => ih q'' ((h.step _ _).1 hq'')

/-- When the executions of `T` from `x` are deterministic up to their end, so are those of `S`. -/
theorem deterministic (h : Projection T S g) {x : X} (det : T.Deterministic x) :
    S.Deterministic x := by
  intro q hr
  rw [h.start] at hr
  have hq := det q (h.reaches hr)
  refine ⟨fun hnf a b ha hb => hq.1 (h.not_final_iff.1 hnf) a b ((h.step _ _).1 ha)
    ((h.step _ _).1 hb), fun y z hy hz => ?_⟩
  obtain ⟨y', hy', rfl⟩ := (h.final x q y).1 hy
  obtain ⟨z', hz', rfl⟩ := (h.final x q z).1 hz
  rw [hq.2 y' z' hy' hz']

/-- **Total correctness carries over to the projection.** Total correctness for `T` with the outputs `O` pulled back
along `g` is total correctness for `S` with the outputs `O`. -/
theorem totalCorrect (h : Projection T S g) {I : Inputs A X} {O : Outputs X B Y} {f : A → B}
    (htotal : TotalCorrect T I (O.comap g) f) : TotalCorrect S I O f := by
  refine ⟨fun a x hx y hrun => ?_, fun a x hx => ?_⟩
  · have hrun : S.Ends x (T.start x) y := h.start x ▸ hrun
    obtain ⟨y', hrun', rfl⟩ := h.ends_inv hrun
    exact htotal.1 a x hx y' hrun'
  · rw [h.start]
    exact h.halts (htotal.2 a x hx)

end Projection

end StepSystem

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EndToEnd

/-- The Clight transition system of a call of `function` in `clightModel program runtime` with
the Clight1 entry, with the returned value and the final memory as outcome: the steps and start
states of `clightSystem`, and the execution from the call `x` ends at the first state that returns
to `x.continuation.callContinuation`, with the returned value and the memory of that state as
outcome. -/
def clightMemorySystem (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (function : Clight.Function) :
    StepSystem (ClightCall program runtime) (ClightSemantics.State (clightModel program runtime))
      (Concrete.Value × Memory.State) where
  Step q q' := ∃ trace, ClightSemantics.Step (clightModel program runtime)
    (Clight1FunctionEntry program runtime) q trace q'
  start x := .calling (.internal function) x.arguments x.continuation x.memory
  Final x q y := q = .returning y.1 x.continuation.callContinuation y.2

/-- `clightSystem` is the projection of `clightMemorySystem` along `Prod.fst`: it forgets the final
memory. -/
theorem clightSystem_projection (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (function : Clight.Function) :
    (clightMemorySystem program runtime function).Projection (clightSystem program runtime function)
      Prod.fst where
  step _ _ := Iff.rfl
  start _ := rfl
  final _ _ _ := ⟨fun ⟨m, h⟩ => ⟨(_, m), h, rfl⟩, by rintro ⟨⟨_, m⟩, h, rfl⟩; exact ⟨m, h⟩⟩

/-- The call `x` of `function` returns the value `y.1` in the memory `y.2`: Clight steps of
`clightModel program runtime` from the call state to a returning state with value `y.1`, memory
`y.2` and continuation `x.continuation.callContinuation`, for some trace. -/
def clightMemoryRun (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (function : Clight.Function) (x : ClightCall program runtime)
    (y : Concrete.Value × Memory.State) : Prop :=
  ∃ traces,
    ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
      (.calling (.internal function) x.arguments x.continuation x.memory)
      traces (.returning y.1 x.continuation.callContinuation y.2)

/-- A run of `clightRun` that returns `v` is a run of `clightMemoryRun` that returns `v` in some
final memory. -/
theorem clightMemoryRun_of_clightRun {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {x : ClightCall program runtime} {v : Concrete.Value}
    (h : clightRun program runtime function x v) :
    ∃ m, clightMemoryRun program runtime function x (v, m) :=
  let ⟨traces, m, steps⟩ := h
  ⟨m, traces, steps⟩

/-- The existential form over `clightRun` is the existential form over `clightMemoryRun` for the
outputs pulled back along `Prod.fst`. -/
theorem ReturnsCorrectly.memory {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {I : Inputs A (ClightCall program runtime)}
    {O : Outputs (ClightCall program runtime) B Concrete.Value} {f : A → B}
    (h : ReturnsCorrectly (clightRun program runtime function) I O f) :
    ReturnsCorrectly (clightMemoryRun program runtime function) I (O.comap Prod.fst) f := by
  intro a x hx
  obtain ⟨v, hrun, hrep⟩ := h a x hx
  obtain ⟨m, hrun⟩ := clightMemoryRun_of_clightRun hrun
  exact ⟨(v, m), hrun, hrep⟩

/-- Results represented by the returned value and the final memory that `Rep` relates to them,
where a value and a memory represent at most one result (`distinguishes`). The memory of the call
and the trace are not constrained. -/
def memoryOutputs (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (Rep : B → Concrete.Value → Memory.State → Prop)
    (distinguishes : ∀ b b' v m, Rep b v m → Rep b' v m → b = b') :
    Outputs (ClightCall program runtime) B (Concrete.Value × Memory.State) where
  Rep _ b y := Rep b y.1 y.2
  distinguishes _ b b' y := distinguishes b b' y.1 y.2

end CertiLean.Source.Claim
