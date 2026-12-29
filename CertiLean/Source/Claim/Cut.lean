/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Source.Claim.Observations
public import CertiLean.CompCert.V318.Semantics.Unrebase
public import CertiLean.CompCert.V318.Semantics.DeterministicCalls

/-!
# Composing source proofs inside one execution

Stop the first proof at a selected program point or at an early return,
whichever comes first. The second proof starts from that exact state,
including the heap and the continuation. A divergent branch before the cut
invalidates the first proof. A divergent branch after it invalidates the second.
-/

@[expose] public section

namespace CertiLean.Source.Claim

variable {A B C X Q Y : Type}

namespace StepSystem

/-- Return the first state satisfying `stop`, or the final state if execution
ends earlier. An exception that skips the normal return point stays visible. -/
def cut (S : StepSystem X Q Y) (stop : X → Q → Prop) : StepSystem X Q Q where
  start := S.start
  Step := S.Step
  Final x q r := q = r ∧ (stop x q ∨ ∃ y, S.Final x q y)

/-- Every execution from this state terminates, and every return satisfies
the postcondition. The original input still determines what counts as final. -/
def Meets (S : StepSystem X Q Y) (x : X) (q : Q) (post : Y → Prop) : Prop :=
  S.Halts x q ∧ ∀ y, S.Ends x q y → post y

variable {S : StepSystem X Q Y} {x : X} {q : Q} {post : Y → Prop}

/-- At a nonfinal state with a successor, the obligation passes to every
successor. No determinism assumption is needed. -/
private theorem meets_step (nf : ∀ y, ¬ S.Final x q y) (ex : ∃ r, S.Step q r) :
    S.Meets x q post ↔ ∀ r, S.Step q r → S.Meets x r post := by
  constructor
  · rintro ⟨halt, correct⟩ r hr
    exact ⟨halt.reaches (.step nf hr (.refl _)), fun y h => correct y (.step nf hr h)⟩
  · intro h
    refine ⟨.step ex (fun r hr => (h r hr).1), ?_⟩
    intro y run
    cases run with
    | final hf => exact absurd hf (nf _)
    | step _ hr hy => exact (h _ hr).2 _ hy

/-- Factor total correctness at a cut. The prefix must terminate, even
when some executions never reach the selected program point. -/
theorem meets_cut_iff {stop : X → Q → Prop} (halt : (S.cut stop).Halts x q) :
    S.Meets x q post ↔ ∀ r, (S.cut stop).Ends x q r → S.Meets x r post := by
  have done (r : Q) (hit : stop x r ∨ ∃ y, S.Final x r y) :
      S.Meets x r post ↔ ∀ t, (S.cut stop).Ends x r t → S.Meets x t post := by
    refine ⟨fun h t run => ?_, fun h => h _ (.final ⟨rfl, hit⟩)⟩
    cases run with
    | final k => exact k.1 ▸ h
    | step nf _ _ => exact (nf r ⟨rfl, hit⟩).elim
  induction halt with
  | final hf => exact done _ hf.2
  | @step q ex _ ih =>
    by_cases hit : stop x q ∨ ∃ y, S.Final x q y
    · exact done _ hit
    have nf : ∀ r, ¬ (S.cut stop).Final x q r := fun _ h => hit h.2
    rw [meets_step (fun y h => hit (.inr ⟨y, h⟩)) ex]
    constructor
    · intro h r run
      cases run with
      | final hf => exact absurd hf (nf _)
      | step _ hr hy => exact (ih _ hr).mp (h _ hr) _ hy
    · intro h r hr
      exact (ih r hr).mpr fun t ht => h t (.step nf hr ht)

end StepSystem

variable {S : StepSystem X Q Y} {stop : X → Q → Prop} {I : Inputs A X}
    {R : Outputs X B Q} {O : Outputs X C Y} {f : A → B}

/-- A certificate for the prefix reduces verification of the original
machine to the reachable continuations, with the decoded intermediate
result available. This applies equally to pure calls and stateful binds. -/
theorem TotalCorrect.cut_iff (first : TotalCorrect (S.cut stop) I R f) (k : A → B → C) :
    TotalCorrect S I O (fun a => k a (f a)) ↔
      ∀ a x, I.Rep a x → ∀ q b, (S.cut stop).Run x q → R.Rep x b q →
        S.Meets x q (O.Rep x (k a b)) := by
  constructor
  · intro h a x hx q b run hb
    have eq := R.distinguishes x b (f a) q hb (first.1 a x hx q run)
    subst b
    exact (StepSystem.meets_cut_iff (first.2 a x hx)).mp ⟨h.2 a x hx, h.1 a x hx⟩ q run
  · intro h
    have all : ∀ a x, I.Rep a x → S.Meets x (S.start x) (O.Rep x (k a (f a))) :=
      fun a x hx => (StepSystem.meets_cut_iff (first.2 a x hx)).mpr fun q run =>
        h a x hx q (f a) run (first.1 a x hx q run)
    exact ⟨fun a x hx => (all a x hx).2, fun a x hx => (all a x hx).1⟩

open CertiLean.CompCert.V318 Concrete Concrete.Laws ClightSemantics CertiLean.EmitC CertiLean.EndToEnd

namespace StepSystem

variable {p : CheckedProgram} {rt : Concrete.Runtime.Interface}
local notation "M" => clightModel p rt

/-- A single non-external, non-final Clight step suffices to reduce a
continuation proof to one successor. The callee may still call externs. -/
theorem Meets.of_internal {caller : Clight.Function} {x : ClightCall p rt}
    {q r : ClightSemantics.State M} {trace : (M).Trace}
    {post : Value × Memory.State → Prop}
    (nf : ∀ y, ¬(clightMemorySystem p rt caller).Final x q y)
    (internal : ¬ q.CallsExternal)
    (step : ClightSemantics.Step M (Clight1FunctionEntry p rt) q trace r)
    (h : (clightMemorySystem p rt caller).Meets x r post) :
    (clightMemorySystem p rt caller).Meets x q post := by
  refine (meets_step nf ⟨_, _, step⟩).mpr ?_
  rintro t ⟨_, other⟩
  obtain rfl := (step.unique (Concrete.Laws.stepFunctional p rt) internal other).2
  exact h

/-- A callee certified at the empty stack can run inside a caller. A return
from the callee resumes the actual caller with the returned memory and
the assigned temporary. Every possible callee outcome must suffice. -/
theorem Meets.of_call {callee caller : Clight.Function} {x : ClightCall p rt}
    {J : Inputs A (ClightCall p rt)} {V : Outputs (ClightCall p rt) B (Value × Memory.State)}
    {a : A} {args : List Value} {mem : Memory.State}
    {post : Value × Memory.State → Prop}
    (cert : TotalCorrect (clightMemorySystem p rt callee) J V f)
    (valid : J.Rep a ⟨args, mem, .stop⟩)
    (dst : Option Clight.Ident) (locals : LocalEnvironment M) (temps : TempEnvironment M)
    (rest : Continuation M)
    (resume : ∀ v m, V.Rep ⟨args, mem, .stop⟩ (f a) (v, m) →
      (clightMemorySystem p rt caller).Meets x
        (.executing caller .skip (rest.rebase x.continuation.callContinuation)
          locals (setOptionalTemp dst v temps) m) post) :
    (clightMemorySystem p rt caller).Meets x
      (.calling (.internal callee) args
        (.call dst caller locals temps (rest.rebase x.continuation.callContinuation)) mem)
      post := by
  let inner : ClightCall p rt := ⟨args, mem, .stop⟩
  let base := x.continuation.callContinuation
  let frame : Continuation M := .call dst caller locals temps (rest.rebase base)
  have call : frame.IsCall := trivial
  have nf (q : ClightSemantics.State M) (y : Value × Memory.State) :
      ¬(clightMemorySystem p rt caller).Final x (q.rebase frame) y := by
    intro h
    change q.rebase frame = .returning y.1 base y.2 at h
    cases q with
    | returning _ k _ =>
      have eq : k.rebase frame = base := (ClightSemantics.State.returning.inj h).2.1
      have upper := Continuation.sizeOf_le_rebase k frame
      rw [eq] at upper
      have lower := Continuation.sizeOf_le_rebase rest base
      simp only [frame, Continuation.call.sizeOf_spec] at upper
      omega
    | _ => contradiction
  have finish (v : Value) (m : Memory.State) (hv : V.Rep inner (f a) (v, m)) :
      (clightMemorySystem p rt caller).Meets x (.returning v frame m) post := by
    exact Meets.of_internal (nf (.returning v .stop m)) (fun h => h.elim)
      .returnState (resume v m hv)
  suffices lift : ∀ q, (clightMemorySystem p rt callee).Halts inner q →
      (∀ y, (clightMemorySystem p rt callee).Ends inner q y → V.Rep inner (f a) y) →
      (clightMemorySystem p rt caller).Meets x (q.rebase frame) post from
    lift _ (cert.2 a inner valid) (cert.1 a inner valid)
  intro q halt
  induction halt with
  | @final q y hf =>
    intro correct
    have hv := correct y (.final hf)
    change q = .returning y.1 .stop y.2 at hf
    subst q
    exact finish y.1 y.2 hv
  | @step q ex _ ih =>
    intro correct
    obtain ⟨r, t, h⟩ := ex
    have before (v : Value) (m : Memory.State) : q ≠ .returning v .stop m := by
      rintro rfl
      exact Step.not_returning_stop h
    refine (meets_step (nf q) ⟨_, _, h.rebase call⟩).mpr ?_
    rintro target ⟨trace, step⟩
    obtain ⟨nextState, hs, rfl⟩ := Step.unrebase call before step
    exact ih nextState ⟨_, hs⟩ fun y run =>
      correct y (.step (fun z => before z.1 z.2) ⟨_, hs⟩ run)

/-- Discharge a caller suffix consisting of a return expression. This covers
both forwarding a callee result and transforming it, including casts and
the effect of freeing the caller's locals. -/
theorem Meets.of_return {caller : Clight.Function} {x : ClightCall p rt}
    {locals : LocalEnvironment M} {temps : TempEnvironment M}
    {post : Value × Memory.State → Prop} {expr : Clight.Expr}
    {mem last : Memory.State} {v out : Value}
    (eval : EvalExpr M locals temps mem expr v)
    (cast : (M).cast v expr.typeOf caller.returnType mem = some out)
    (free : (M).freeLocals ((M).blocksOfLocals locals) mem last)
    (result : post (out, last)) :
    (clightMemorySystem p rt caller).Meets x
      (.executing caller .skip
        (.sequence (.return (some expr)) x.continuation.callContinuation)
        locals temps mem) post := by
  refine Meets.of_internal (fun _ h => by cases h) (fun h => h.elim) .skipSequence ?_
  refine Meets.of_internal (fun _ h => by cases h) (fun h => h.elim)
    (.returnSome eval cast free) ?_
  rw [Continuation.callContinuation_of_isCall (Continuation.isCall_callContinuation _)]
  refine ⟨.final (y := (out, last)) rfl, ?_⟩
  rintro ⟨w, m⟩ run
  cases run with
  | final eq =>
    obtain ⟨rfl, _, rfl⟩ := ClightSemantics.State.returning.inj eq
    exact result
  | step nf _ _ => exact (nf (out, last) rfl).elim

end StepSystem

end CertiLean.Source.Claim
