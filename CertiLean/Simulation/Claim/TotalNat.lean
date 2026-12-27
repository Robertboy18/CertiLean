/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.InternalRun
public import CertiLean.Source.Claim.Represent

/-!
# Total correctness at every runtime from the runs of the silent runtime, and tagged `Nat` results

`totalCorrect_of_callFree_values` needs a call-free Clight body. This module drops that
hypothesis: a run of a call in `clightModel program runtime.silent`, the runtime with no external
call (`Concrete.Runtime.Interface.silent`), is an internal run (`InternalSteps`) of the same call
in every runtime interface `runtime` (`Concrete.InternalSteps.ofSilent`), and the steps from the
states that call no external function are deterministic (`Step.unique`). So every execution of
`clightSystem program runtime function` from a call follows that run and ends with its value.
A refinement (`EndToEnd.Refines`) holds at every runtime interface, the silent one included, so
compiler IR → C refinement and a readback equation give the run.

* `clightSystem_ends_of_internalSteps`, `clightSystem_deterministic_of_internalSteps`: an internal
  run of the call with the continuation `stop` that returns, rebased onto a call continuation, is
  the one execution of `clightSystem` from that call, and it ends.
* `totalCorrect_of_silentStopRuns`, `totalCorrect_of_silentRuns`: total correctness at every runtime
  interface from the runs of the silent runtime (with the continuation `stop`, or with every
  continuation), for values related by any `Rep` with `distinguishes`.
* `EndToEnd.Refines.returns_tagged`: `Refines.returns` for a body that returns a tagged natural
  number `.tagged payload`: the call returns `.long (taggedWord payload)`, `lean_box(payload)`.
* `returnsCorrectly_of_refines_denote_nat`, `totalCorrect_of_refines_denote_nat`: the
  existential form and total correctness at every runtime interface for a body whose readback returns
  `.tagged (f a)`, with the representation of `MemRep.nat` (`n < smallNatBound lean64` and the
  value `.long (taggedWord n)`). The Clight body may call the header's `lean_unsigned_to_nat`:
  its run at the silent runtime takes the small branch (`lean_box`), and the large branch, which
  calls the external `lean_big_usize_to_nat`, is not on it.
* `MemRep.nat_value`: the Clight value that `MemRep.nat` relates to `n` is the value of the
  scalar `.uint64 (taggedWord n)`, the `value` premise of `ReturnsAtCalls.of_totalValue` and
  `Returns.of_forall_totalValue` at a tagged result.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws

/--
`Refines.returns` for a body that returns the tagged natural number `payload`: under a refinement
whose contract holds for `literalPrimitives`, from every memory and continuation of every runtime
interface, `payload` is below `smallNatBound lean64` and the call of `function` on the Clight
values of `arguments` returns `.long (taggedWord payload)`, the word of `lean_box(payload)`.
-/
theorem Refines.returns_tagged
    {program : CheckedProgram} {function : Clight.Function}
    {parameters : List (Param .impure)} {code : Code .impure}
    {contract : CertiLean.Runtime.Primitives → Prop}
    (refines : Refines program function parameters code contract)
    (holds : contract literalPrimitives)
    {arguments : List CertiLean.Runtime.Scalar}
    (typed : arguments.map CertiLean.Runtime.Scalar.impureType = parameters.map (·.type))
    {payload : Nat} {finalState : CertiLean.Runtime.State}
    (execution :
      Exec (CertiLean.Runtime.model literalPrimitives) JoinEnv.empty
        (entryState parameters arguments) code (.returned (.tagged payload) finalState))
    (runtime : Concrete.Runtime.Interface) (initialMemory : Memory.State)
    (continuation : ClightSemantics.Continuation (clightModel program runtime)) :
    payload < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64 ∧
      ∃ traces finalMemory,
        ClightSemantics.Steps (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          (.calling (.internal function) (arguments.map scalarValue) continuation
            initialMemory)
          traces
          (.returning (.long (Concrete.Runtime.taggedWord payload))
            continuation.callContinuation finalMemory) := by
  -- The statement does not mention the projection-helper identifiers, so any will do.
  obtain ⟨entryLocals, rootAllocation, traces, targetState, steps, related⟩ :=
    refines runtime literalPrimitives holds
      (by repeat' first | exact Clight.Positive.one | constructor)
      arguments typed initialMemory continuation _ execution
  cases targetState with
  | returning value finalContinuation finalMemory =>
      obtain ⟨rfl, finalAllocation, _, _, valueRelated⟩ := related
      cases valueRelated.representation with
      | tagged _ fits => exact ⟨fits, traces, finalMemory, steps⟩
  | _ => cases related

end CertiLean.EndToEnd

namespace CertiLean.Source.Claim

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EndToEnd
open CertiLean.Runtime

/-- An internal execution (`InternalSteps`) of `clightModel program runtime` from `q` to a state
that returns `v` to `stop`, rebased onto the call continuation of the call `x`, is an execution of
`clightSystem` from `x` that ends with `v`: the states before the last have a step, so they are
not `returning _ .stop _` (`Step.not_returning_stop`), and their rebased states do not return to
the call continuation (`Continuation.eq_stop_of_rebase_eq`). -/
theorem clightSystem_ends_of_internalSteps {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {x : ClightCall program runtime} (hk : x.continuation.IsCall)
    {q : ClightSemantics.State (clightModel program runtime)}
    {traces : List (clightModel program runtime).Trace} {v : Concrete.Value}
    {memory : Memory.State}
    (steps : ClightSemantics.InternalSteps (clightModel program runtime)
      (Clight1FunctionEntry program runtime) q traces (.returning v .stop memory)) :
    (clightSystem program runtime function).Ends x (q.rebase x.continuation) v := by
  suffices ∀ q traces target, ClightSemantics.InternalSteps (clightModel program runtime)
      (Clight1FunctionEntry program runtime) q traces target →
      target = .returning v .stop memory →
      (clightSystem program runtime function).Ends x (q.rebase x.continuation) v from
    this q traces _ steps rfl
  intro q traces target steps
  induction steps with
  | refl =>
    intro htarget
    subst htarget
    exact .final ⟨memory, by rw [ClightSemantics.Continuation.callContinuation_of_isCall hk]; rfl⟩
  | @cons source _ _ _ _ _ hstep _ ih =>
    intro htarget
    refine .step ?_ ⟨_, hstep.rebase hk⟩ (ih htarget)
    rintro v' ⟨m', h⟩
    rw [ClightSemantics.Continuation.callContinuation_of_isCall hk] at h
    cases source with
    | returning value continuation memory' =>
      obtain ⟨-, hcont, -⟩ := ClightSemantics.State.returning.inj h
      cases ClightSemantics.Continuation.eq_stop_of_rebase_eq hcont
      exact ClightSemantics.Step.not_returning_stop hstep
    | _ => cases h

/-- The executions of `clightSystem` from a call `x` with a call continuation are deterministic up
to their end when the call with the continuation `stop` has an internal execution that returns:
every state they reach lies on that execution rebased onto `x.continuation`
(`InternalSteps.rebase`), so it calls no external function and has one successor (`Step.unique`
with `Concrete.Laws.stepFunctional`), or it returns to the call continuation (final, with one
outcome). -/
theorem clightSystem_deterministic_of_internalSteps {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {x : ClightCall program runtime} (hk : x.continuation.IsCall)
    {traces : List (clightModel program runtime).Trace} {v : Concrete.Value}
    {memory : Memory.State}
    (steps : ClightSemantics.InternalSteps (clightModel program runtime)
      (Clight1FunctionEntry program runtime)
      (.calling (.internal function) x.arguments .stop x.memory) traces
      (.returning v .stop memory)) :
    (clightSystem program runtime function).Deterministic x := by
  have hfinal : (clightSystem program runtime function).Final x
      (.returning v x.continuation memory) v :=
    ⟨memory, by rw [ClightSemantics.Continuation.callContinuation_of_isCall hk]⟩
  have inv : ∀ q q', (clightSystem program runtime function).Reaches x q q' →
      (∃ traces, ClightSemantics.InternalSteps (clightModel program runtime)
        (Clight1FunctionEntry program runtime) q traces (.returning v x.continuation memory)) →
      ∃ traces, ClightSemantics.InternalSteps (clightModel program runtime)
        (Clight1FunctionEntry program runtime) q' traces (.returning v x.continuation memory) := by
    intro q q' hr
    induction hr with
    | refl => exact id
    | step hnf hstep _ ih =>
      rintro ⟨_, hq⟩
      obtain ⟨_, hstep⟩ := hstep
      cases hq with
      | refl => exact absurd hfinal (hnf v)
      | cons internal hstep' tail =>
        obtain ⟨-, rfl⟩ :=
          ClightSemantics.Step.unique (stepFunctional program runtime) internal hstep' hstep
        exact ih ⟨_, tail⟩
  intro q hr
  obtain ⟨_, hq⟩ := inv _ _ hr ⟨traces, steps.rebase hk⟩
  refine ⟨fun hnf a b ha hb => ?_, fun y y' hy hy' => ?_⟩
  · obtain ⟨_, ha⟩ := ha
    obtain ⟨_, hb⟩ := hb
    cases hq with
    | refl => exact absurd hfinal (hnf v)
    | cons internal _ _ =>
      exact (ClightSemantics.Step.unique (stepFunctional program runtime) internal ha hb).2
  · obtain ⟨m, h⟩ := hy
    obtain ⟨m', h'⟩ := hy'
    exact (ClightSemantics.State.returning.inj (h.symm.trans h')).1

/-- **Lean source → C correctness at every runtime, from the runs of the silent runtime with the
continuation `stop`.** If for every input `a` and memory the call of `function` on `args a` with
the continuation `stop` has a run in `clightModel program runtime.silent` (the runtime interface
with no external call) that returns a value that `Rep` relates to `f a`, then at the runtime
interface `runtime` every execution of `clightSystem` from a call on `args a` with a call
continuation ends, and every outcome at which it ends represents `f a`. The run of the silent
runtime is an internal run of `runtime` (`Concrete.InternalSteps.ofSilent`); the executions follow
it (`clightSystem_deterministic_of_internalSteps`), and rebased onto the call continuation it ends
(`clightSystem_ends_of_internalSteps`). There is no hypothesis on the Clight body: the calls it
makes are those on the run. -/
theorem totalCorrect_of_silentStopRuns {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {args : A → List Concrete.Value}
    {Rep : B → Concrete.Value → Prop} {distinguishes : ∀ b b' v, Rep b v → Rep b' v → b = b'}
    {f : A → B}
    (runs : ∀ a memory, ∃ v traces finalMemory,
      ClightSemantics.Steps (clightModel program runtime.silent)
        (Clight1FunctionEntry program runtime.silent)
        (.calling (.internal function) (args a) .stop memory) traces
        (.returning v .stop finalMemory) ∧ Rep (f a) v) :
    TotalCorrect (clightSystem program runtime function) (clightCallInputs program runtime args)
      (clightValueOutputs program runtime Rep distinguishes) f := by
  have run : ∀ a (x : ClightCall program runtime), x.arguments = args a → ∃ v traces memory,
      ClightSemantics.InternalSteps (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        (.calling (.internal function) x.arguments .stop x.memory) traces
        (.returning v .stop memory) ∧ Rep (f a) v := by
    intro a x hx
    obtain ⟨v, traces, memory, steps, hrep⟩ := runs a x.memory
    rw [hx]
    exact ⟨v, traces, memory, Concrete.InternalSteps.ofSilent steps, hrep⟩
  refine ReturnsCorrectly.totalCorrect (fun a x hx => ?_) ?_
  · obtain ⟨_, _, _, steps, _⟩ := run a x hx.1
    exact clightSystem_deterministic_of_internalSteps hx.2 steps
  · rintro a x ⟨hx, hk⟩
    obtain ⟨v, _, _, steps, hrep⟩ := run a x hx
    exact ⟨v, clightSystem_ends_of_internalSteps hk steps, hrep⟩

/-- A scalar return at every runtime gives total correctness when its value represents the
source result: use the return at the silent runtime, where every step on the run is internal. -/
theorem totalCorrect_of_representedReturns {A B : Type} {program : CheckedProgram} {function : Clight.Function}
    {args : A → List Scalar} {out : A → Scalar} {f : A → B} {Rep : B → Concrete.Value → Prop}
    {distinguishes : ∀ left right value, Rep left value → Rep right value → left = right}
    (returned : ∀ input, Returns program function (args input) (out input))
    (represented : ∀ input, Rep (f input) (scalarValue (out input)))
    (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem program runtime function)
      (clightCallInputs program runtime fun input => (args input).map scalarValue)
      (clightValueOutputs program runtime Rep distinguishes) f := by
  apply totalCorrect_of_silentStopRuns
  intro input memory
  obtain ⟨traces, final, runs⟩ := returned input runtime.silent memory .stop
  exact ⟨_, traces, final, runs, represented input⟩

/-- A byte-encoded index with a tagged-word return satisfies the original tagged-Nat total
at every runtime. The encoding bounds the result on every input, not just on some calls. -/
theorem totalCorrect_of_byteIndexReturns {A : Type} {program : CheckedProgram} {function : Clight.Function}
    {encode : A → UInt8} {index : A → Nat} (encoded : ∀ input, (encode input).toNat = index input)
    (returned : ∀ input, Returns program function [.uint8 (encode input)]
      (.uint64 (Concrete.Runtime.taggedWord (index input)))) (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem program runtime function)
      (clightCallInputs program runtime fun input => [scalarValue (.uint8 (encode input))])
      (clightValueOutputs program runtime (MemRep.nat.holds Memory.empty)
        (MemRep.nat.functional Memory.empty)) index := by
  refine totalCorrect_of_representedReturns (args := fun input => [.uint8 (encode input)])
    (out := fun input => .uint64 (Concrete.Runtime.taggedWord (index input))) returned ?_ runtime
  intro input
  refine ⟨?_, rfl⟩
  rw [← encoded input]
  exact Nat.lt_trans (encode input).toNat_lt_size (by decide)

/-- **Lean source → C correctness at every runtime, from the runs of the silent runtime.** If every
represented call of `function` has a run in `clightModel program runtime.silent` that returns a
value that `Rep` relates to `f a`, then at the runtime interface `runtime` every execution of
`clightSystem` from a represented call with a call continuation ends, and every outcome at which
it ends represents `f a`: `totalCorrect_of_silentStopRuns` at the calls with the continuation
`stop`. -/
theorem totalCorrect_of_silentRuns {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {args : A → List Concrete.Value}
    {Rep : B → Concrete.Value → Prop} {distinguishes : ∀ b b' v, Rep b v → Rep b' v → b = b'}
    {f : A → B}
    (h : ReturnsCorrectly (clightRun program runtime.silent function)
      (clightInputs program runtime.silent args)
      (clightValueOutputs program runtime.silent Rep distinguishes) f) :
    TotalCorrect (clightSystem program runtime function) (clightCallInputs program runtime args)
      (clightValueOutputs program runtime Rep distinguishes) f :=
  totalCorrect_of_silentStopRuns fun a memory =>
    let ⟨v, ⟨traces, finalMemory, steps⟩, hrep⟩ := h a ⟨args a, memory, .stop⟩ rfl
    ⟨v, traces, finalMemory, steps, hrep⟩

/-- **The existential form at Clight for a tagged `Nat` result, from compiler IR → C refinement and a readback
equation.** `returnsCorrectly_of_refines_denote` for a body whose denotation with
`literalSummaries` from the entry state of every input returns the tagged natural number
`.tagged (f a)`: in every runtime interface every represented call of `function` has a run that
returns a value that `MemRep.nat` relates to `f a` (`f a < smallNatBound lean64` and the value
`.long (taggedWord (f a))`; the memory argument of `MemRep.nat.holds` is not used). -/
theorem returnsCorrectly_of_refines_denote_nat {A : Type} {program : CheckedProgram}
    {function : Clight.Function} {parameters : List (Param .impure)} {code : Code .impure}
    {contract : Primitives → Prop} (refines : Refines program function parameters code contract)
    (holds : contract literalPrimitives) {enc : A → List CertiLean.Runtime.Scalar}
    {f : A → Nat}
    (typed : ∀ a, (enc a).map Scalar.impureType = parameters.map (·.type))
    (hscoped : Guard.scopedOk [] code = true)
    (readback : ∀ a, (Readback.denote literalSummaries code Readback.JoinDen.empty
      (entryState parameters (enc a))).map Prod.fst = some (.tagged (f a)))
    (runtime : Concrete.Runtime.Interface) :
    ReturnsCorrectly (clightRun program runtime function)
      (clightInputs program runtime fun a => (enc a).map scalarValue)
      (clightValueOutputs program runtime (MemRep.nat.holds Memory.empty)
        (MemRep.nat.functional Memory.empty)) f := by
  intro a x hx
  obtain ⟨arguments, memory, continuation⟩ := x
  simp only [clightInputs] at hx
  subst hx
  obtain ⟨⟨r, s'⟩, h, e⟩ := Option.map_eq_some_iff.1 (readback a)
  simp only at e
  subst e
  obtain ⟨fits, traces, finalMemory, steps⟩ :=
    refines.returns_tagged holds (typed a) (exec_literalPrimitives_of_denote hscoped h) runtime
      memory continuation
  exact ⟨_, ⟨traces, finalMemory, steps⟩, fits, rfl⟩

/-- The Clight value that `MemRep.nat` relates to `n` is the value of the scalar
`.uint64 (taggedWord n)` (every memory): the `value` premise of `ReturnsAtCalls.of_totalValue`
at the tagged `Nat` results. -/
theorem MemRep.nat_value (memory : Memory.State) (n : Nat) (v : Concrete.Value)
    (holds : MemRep.nat.holds memory n v) :
    v = EndToEnd.scalarValue (.uint64 (Concrete.Runtime.taggedWord n)) :=
  holds.2

/-- **Lean source → C correctness at every runtime for a tagged `Nat` result.** A refinement whose contract
holds for `literalPrimitives`, a body whose join points are lexically scoped, and the readback
equation that the body returns `.tagged (f a)` from the entry state of every input give, in every
runtime interface, that every execution of `clightSystem` from a call on
`(enc a).map scalarValue` with a call continuation ends, and that every outcome at which it ends
is `.long (taggedWord (f a))` with `f a < smallNatBound lean64`: `totalCorrect_of_silentRuns` with
the runs of `returnsCorrectly_of_refines_denote_nat` at `runtime.silent`. The Clight body is not
required to be call-free. -/
theorem totalCorrect_of_refines_denote_nat {A : Type} {program : CheckedProgram}
    {function : Clight.Function} {parameters : List (Param .impure)} {code : Code .impure}
    {contract : Primitives → Prop} (refines : Refines program function parameters code contract)
    (holds : contract literalPrimitives) {enc : A → List CertiLean.Runtime.Scalar}
    {f : A → Nat}
    (typed : ∀ a, (enc a).map Scalar.impureType = parameters.map (·.type))
    (hscoped : Guard.scopedOk [] code = true)
    (readback : ∀ a, (Readback.denote literalSummaries code Readback.JoinDen.empty
      (entryState parameters (enc a))).map Prod.fst = some (.tagged (f a)))
    (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem program runtime function)
      (clightCallInputs program runtime fun a => (enc a).map scalarValue)
      (clightValueOutputs program runtime (MemRep.nat.holds Memory.empty)
        (MemRep.nat.functional Memory.empty)) f :=
  totalCorrect_of_silentRuns
    (returnsCorrectly_of_refines_denote_nat refines holds typed hscoped readback runtime.silent)

end CertiLean.Source.Claim
