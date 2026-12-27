/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.ReplayStack
public import CertiLean.Source.Decide

import all CertiLean.Contract.Replay
import all CertiLean.Contract.Replay.Step

/-!
# Exact coverage of closed Clight replay

A terminating execution can be replayed exactly when its reachable
external calls and builtins are supported. Internal steps follow from
Clight semantics. A total correctness source proof supplies termination and identifies
the answer. Each runtime call can require a different finite budget.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Replay
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.ClightSemantics CertiLean.Source.Claim

variable {p : CheckedProgram} {r : Runtime.Interface} {f : Clight.Function}

/-- The replay algorithm has a checked successor at every state reachable
before the outer return. Reachability uses Clight semantics, not replay. -/
def Covered (handler : Handler r) (f : Clight.Function) (x : ClightCall p r) (q : ClightSemantics.State (clightModel p r)) : Prop :=
  ∀ z, (clightSystem p r f).Reaches x q z →
    (∀ v, ¬ (clightSystem p r f).Final x z v) → (next handler z).isSome = true

variable {handler : Handler r} {x : ClightCall p r} {q : ClightSemantics.State (clightModel p r)} {v : Value}

/-- At a nonfinal state zero fuel fails and one unit pays for the checked step. -/
private theorem run_step (stop : x.continuation = .stop)
    (nf : ∀ y, ¬ (clightSystem p r f).Final x q y) (handler : Handler r) :
    run handler 0 q = none ∧ ∀ n, run handler (n+1) q =
      (next handler q).bind fun z => run handler n z.val := by
  cases q with
  | calling | executing => exact ⟨rfl, fun _ => rfl⟩
  | returning w k m =>
    cases k with
    | stop =>
      exfalso
      apply nf w
      exact ⟨m, by rw [stop]; rfl⟩
    | _ => exact ⟨rfl, fun _ => rfl⟩

/-- No replay success can hide a missing case along another Clight path.
Every accepted successor is unique among all semantic steps. -/
theorem covered_of_run (stop : x.continuation = .stop) {fuel : Nat}
    (ok : run handler fuel q = some v) : Covered handler f x q := by
  intro z reachable nf
  induction reachable generalizing fuel with
  | refl =>
    obtain ⟨zero, more⟩ := run_step stop nf handler
    cases fuel with
    | zero => rw [zero] at ok; contradiction
    | succ n =>
      rw [more] at ok
      obtain ⟨_, step, _⟩ := Option.bind_eq_some_iff.mp ok
      exact Option.isSome_iff_exists.mpr ⟨_, step⟩
  | step nonfinal sem _ ih =>
    obtain ⟨zero, more⟩ := run_step stop nonfinal handler
    cases fuel with
    | zero => rw [zero] at ok; contradiction
    | succ n =>
      rw [more] at ok
      obtain ⟨out, _, tail⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_, transition⟩ := sem
      rw [← out.property.unique transition] at tail
      exact ih tail nf

/-- Each reachable nonfinal state has a checked successor once the handler
has enough fuel. The threshold may differ at every state. -/
def EventuallyCovered (handlers : Nat → Handler r) (f : Clight.Function)
    (x : ClightCall p r) (q : ClightSemantics.State (clightModel p r)) : Prop :=
  ∀ z, (clightSystem p r f).Reaches x q z →
    (∀ v, ¬ (clightSystem p r f).Final x z v) →
    ∃ bound, ∀ n ≥ bound, (next (handlers n) z).isSome = true

/-- A terminating path turns the local handler budgets into one uniform
bound for the whole execution. Handler fuel and step fuel can grow independently. -/
theorem eventually_run {handlers : Nat → Handler r} (stop : x.continuation = .stop)
    (path : (clightSystem p r f).Ends x q v) (covered : EventuallyCovered handlers f x q) :
    ∃ bound, ∀ n ≥ bound, ∀ fuel ≥ bound, run (handlers n) fuel q = some v := by
  induction path with
  | final final =>
    obtain ⟨mem, eq⟩ := final
    rw [stop] at eq
    subst eq
    exact ⟨0, fun _ _ fuel _ => by cases fuel <;> rfl⟩
  | step nf sem _ ih =>
    obtain ⟨first, supported⟩ := covered _ (.refl _) nf
    obtain ⟨bound, later⟩ := ih fun z reach => covered z (.step nf sem reach)
    obtain ⟨_, transition⟩ := sem
    refine ⟨max first (bound + 1), ?_⟩
    rintro n enough (_ | fuel) large
    · omega
    obtain ⟨out, check⟩ := Option.isSome_iff_exists.mp (supported n (by omega))
    rw [(run_step stop nf (handlers n)).2, check, Option.bind_some]
    rw [← out.property.unique transition]
    exact later n (by omega) fuel (by omega)

/-- Coverage of the actual function entry with the empty caller continuation.
No assumption is made about which Boolean value it returns. -/
def EntryCovered (p : CheckedProgram) (handler : Handler r) (f : Clight.Function)
    (args : List Value) (m : Memory.State) : Prop :=
  Covered handler f (p := p) ⟨args, m, .stop⟩ (.calling (.internal f) args .stop m)

/-- Termination of one semantic execution suffices. Neither a source
specification nor a prior total correctness proof is needed. -/
theorem eventually_checkFrom {handlers : Nat → Handler r} {id : Clight.Ident} {args : List Value}
    {m : Memory.State} (entry : entry? p id = some f)
    (path : (clightSystem p r f).Run ⟨args, m, .stop⟩ v)
    (supported : EventuallyCovered (p := p) handlers f ⟨args, m, .stop⟩
      (.calling (.internal f) args .stop m)) :
    ∃ bound, ∀ n ≥ bound, ∀ fuel ≥ bound,
      checkFrom (some m) p (handlers n) id args fuel = some (f, v) := by
  let start : ClightCall p r := ⟨args, m, .stop⟩
  obtain ⟨bound, finish⟩ := eventually_run (x := start) (f := f) rfl path supported
  refine ⟨bound, fun n enough fuel large => ?_⟩
  unfold checkFrom
  rw [entry]
  change (run (p := p) (handlers n) fuel ((clightSystem p r f).start start)).bind
    (fun v => some (f, v)) = _
  rw [finish n enough fuel large]
  rfl

/-- Exact characterization for any Clight result, even without a Lean source
term. The forward direction uses the replay soundness theorem with the
identity encoding. The reverse direction follows a terminating path. -/
theorem checkFrom_iff {id : Clight.Ident} {args : List Value} {m : Memory.State}
    (entry : entry? p id = some f) :
    (∃ fuel, checkFrom (some m) p handler id args fuel = some (f, v)) ↔
      EntryCovered p handler f args m ∧ (clightSystem p r f).Run ⟨args, m, .stop⟩ v := by
  constructor
  · rintro ⟨fuel, check⟩
    have observed := totalFrom (some m) p handler id f args fuel (fun w => w)
      (fun _ _ h => h) v check
    obtain ⟨w, path, eq⟩ := observed.returnsCorrectly () ⟨args, m, .stop⟩ ⟨rfl, rfl, trivial⟩
    change w = v at eq
    refine ⟨?_, eq ▸ path⟩
    unfold checkFrom at check
    rw [entry] at check
    change (run (p := p) handler fuel (.calling (.internal f) args .stop m)).bind
      (fun v => some (f, v)) = _ at check
    obtain ⟨_, runOk, _⟩ := Option.bind_eq_some_iff.mp check
    exact covered_of_run (x := ⟨args, m, .stop⟩) (f := f) rfl runOk
  · rintro ⟨supported, path⟩
    obtain ⟨n, sufficient⟩ := eventually_checkFrom (handlers := fun _ => handler) entry path
      (fun z reach nf => ⟨0, fun _ _ => supported z reach nf⟩)
    exact ⟨n, sufficient n (Nat.le_refl _) n (Nat.le_refl _)⟩

/-- With a source certificate, the semantic result is exactly Lean's decision. -/
theorem run_decision_iff {args : List Value}
    {m : Memory.State} {out : Bool → Value} {inj : ∀ a b, out a = out b → a = b}
    {spec : Unit → Bool} {goal : Prop} [Decidable goal]
    (total : TotalCorrect (clightSystem p r f) (inputsAt p r args (some m))
      (clightOutputs p r out inj) spec)
    (decision : spec () = decide goal) (answer : Bool) :
    (clightSystem p r f).Run ⟨args, m, .stop⟩ (out answer) ↔ decide goal = answer := by
  rw [total.decide_iff_run decision (x := ⟨args, m, .stop⟩) ⟨rfl, rfl, trivial⟩ answer]
  exact ⟨fun path => ⟨_, path, rfl⟩, fun ⟨w, path, (eq : w = out answer)⟩ => eq ▸ path⟩

/-- Transfer the local criterion to a checker that can batch several steps.
Only conversions of successful certificates are needed in each direction. -/
private theorem bounded_iff {handlers : Nat → Handler r} {id : Clight.Ident} {args : List Value}
    {m : Memory.State} (entry : entry? p id = some f)
    (checker : Nat → Option (Clight.Function × Value))
    (sound : ∀ n, checker n = some (f, v) →
      ∃ k, checkFrom (some m) p (handlers n) id args k = some (f, v))
    (complete : ∀ n, (∀ k ≥ n, checkFrom (some m) p (handlers n) id args k = some (f, v)) →
      checker n = some (f, v)) :
    (∃ bound, ∀ n ≥ bound, checker n = some (f, v)) ↔
      EventuallyCovered (p := p) handlers f ⟨args, m, .stop⟩
        (.calling (.internal f) args .stop m) ∧ (clightSystem p r f).Run ⟨args, m, .stop⟩ v := by
  constructor
  · rintro ⟨bound, ok⟩
    have result (n : Nat) (enough : n ≥ bound) :=
      (checkFrom_iff (handler := handlers n) entry).mp
        (sound n (ok n enough))
    exact ⟨fun z reach nf => ⟨bound, fun n enough => (result n enough).1 z reach nf⟩,
      (result bound (Nat.le_refl _)).2⟩
  · rintro ⟨supported, path⟩
    obtain ⟨bound, finish⟩ := eventually_checkFrom entry path supported
    refine ⟨bound, fun n enough => ?_⟩
    apply complete
    intro k large
    exact finish n enough k (Nat.le_trans enough large)

/-- Batched replay accepts exactly the covered terminating executions. -/
theorem rounds_iff {handlers : Nat → Handler r} {id : Clight.Ident} {args : List Value}
    {m : Memory.State} (entry : entry? p id = some f) :
    (∃ bound, ∀ n ≥ bound, checkRounds (some m) p (handlers n) id args n = some (f, v)) ↔
      EventuallyCovered (p := p) handlers f ⟨args, m, .stop⟩
        (.calling (.internal f) args .stop m) ∧ (clightSystem p r f).Run ⟨args, m, .stop⟩ v := by
  refine bounded_iff entry _
    (fun n h => ⟨_, checkFrom_of_rounds _ _ _ _ _ n _ h⟩) ?_
  intro n ok
  obtain ⟨g, lookup, step⟩ := Option.bind_eq_some_iff.mp (ok n (Nat.le_refl _))
  obtain ⟨mem, found, step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨v, runOk, result⟩ := Option.bind_eq_some_iff.mp step
  exact Option.bind_eq_some_iff.mpr ⟨g, lookup, Option.bind_eq_some_iff.mpr
    ⟨mem, found, Option.bind_eq_some_iff.mpr ⟨v, rounds_complete runOk, result⟩⟩⟩

/-- Caching preserves the same criterion for every Clight output value. -/
theorem Stack.check_iff {id : Clight.Ident} {args : List Value}
    {m : Memory.State} (entry : entry? p id = some f) :
    (∃ bound, ∀ n ≥ bound, Stack.check (some m) p id args n = some (f, v)) ↔
      EventuallyCovered (p := p) (applications p) f ⟨args, m, .stop⟩
        (.calling (.internal f) args .stop m) ∧ (clightSystem p (applicationRuntime p) f).Run ⟨args, m, .stop⟩ v := by
  refine bounded_iff entry _
    (fun n h => ⟨_, Stack.checked _ _ _ _ n _ h⟩) ?_
  intro n ok
  rw [Stack.check_eq]
  exact ok _ (by unfold stepBound; omega)

/-- Exact replay criterion for any closed decidable proposition, including
negative answers. A successful replay implies local coverage of every
reachable nonfinal state and equality with Lean's source decision. The
reverse implication uses the source certificate's termination guarantee. -/
theorem decision_replay_iff {id : Clight.Ident} {args : List Value}
    {m : Memory.State} {out : Bool → Value} {inj : ∀ a b, out a = out b → a = b}
    {spec : Unit → Bool} {goal : Prop} [Decidable goal]
    (entry : entry? p id = some f)
    (total : TotalCorrect (clightSystem p r f) (inputsAt p r args (some m))
      (clightOutputs p r out inj) spec)
    (decision : spec () = decide goal) (answer : Bool) :
    (∃ fuel, checkFrom (some m) p handler id args fuel = some (f, out answer)) ↔
      EntryCovered p handler f args m ∧ decide goal = answer := by
  rw [checkFrom_iff entry, run_decision_iff total decision]

/-- The checker that batches steps into rounds has the same eventual
success criterion, including when the runtime has its own fuel budget. -/
theorem rounds_decision_iff {handlers : Nat → Handler r} {id : Clight.Ident} {args : List Value}
    {m : Memory.State} {out : Bool → Value} {inj : ∀ a b, out a = out b → a = b}
    {spec : Unit → Bool} {goal : Prop} [Decidable goal]
    (entry : entry? p id = some f)
    (total : TotalCorrect (clightSystem p r f)
      (inputsAt p r args (some m))
      (clightOutputs p r out inj) spec)
    (decision : spec () = decide goal) (answer : Bool) :
    (∃ bound, ∀ n ≥ bound, checkRounds (some m) p (handlers n) id args n = some (f, out answer)) ↔
      EventuallyCovered (p := p) handlers f ⟨args, m, .stop⟩
        (.calling (.internal f) args .stop m) ∧ decide goal = answer := by
  rw [rounds_iff entry, run_decision_iff total decision]

/-- Exact criterion for the cached checker used by literal replay. For any
closed decision with a total correctness source proof, eventual success at the claimed
answer is equivalent to local coverage and agreement with the source.
The application handler and the outer interpreter share the tactic's fuel. -/
theorem Stack.decision_iff {id : Clight.Ident} {args : List Value}
    {m : Memory.State} {out : Bool → Value} {inj : ∀ a b, out a = out b → a = b}
    {spec : Unit → Bool} {goal : Prop} [Decidable goal]
    (entry : entry? p id = some f)
    (total : TotalCorrect (clightSystem p (applicationRuntime p) f)
      (inputsAt p (applicationRuntime p) args (some m))
      (clightOutputs p (applicationRuntime p) out inj) spec)
    (decision : spec () = decide goal) (answer : Bool) :
    (∃ bound, ∀ n ≥ bound, Stack.check (some m) p id args n = some (f, out answer)) ↔
      EventuallyCovered (p := p) (applications p) f ⟨args, m, .stop⟩
        (.calling (.internal f) args .stop m) ∧ decide goal = answer := by
  rw [Stack.check_iff entry, run_decision_iff total decision]


/-- Only reachable external calls and builtins need a runtime certificate.
The budget may depend on the operation, its arguments and its memory. -/
def RuntimeCovered (handlers : Nat → Handler r) (f : Clight.Function)
    (x : ClightCall p r) (q : ClightSemantics.State (clightModel p r)) : Prop :=
  ∀ z, (clightSystem p r f).Reaches x q z → z.CallsExternal →
    ∃ bound, ∀ n ≥ bound, Handles (handlers n) z

/-- The handler contributes no information to an internal transition. -/
private theorem handles_internal (handler : Handler r) (internal : ¬q.CallsExternal) :
    Handles handler q := by
  cases q with
  | executing _ s _ _ _ _ => cases s <;> first | trivial | exact absurd trivial internal
  | calling fn _ _ _ => cases fn <;> first | trivial | exact absurd trivial internal
  | returning => trivial

/-- A runtime can be verified once for all programs. Each operation the
relation admits must eventually produce an effect certificate. This is
vacuous for the interface with no external transitions. -/
def HandlerComplete (handlers : Nat → Handler r) : Prop :=
  ∀ ef vs m t v m', r.externalCall ef vs m t v m' →
    ∃ bound, ∀ n ≥ bound, (handlers n ef vs m).isSome = true

/-- No runtime implementation is needed when the relation permits no calls. -/
theorem HandlerComplete.of_closed {handlers : Nat → Handler r}
    (closed : ∀ ef vs m t v m', ¬r.externalCall ef vs m t v m') :
    HandlerComplete handlers :=
  fun ef vs m t v m' h => absurd h (closed ef vs m t v m')

/-- A complete runtime handles every executable external step. In a builtin,
the evaluated arguments must be those of the semantic transition. -/
private theorem HandlerComplete.handles {handlers : Nat → Handler r} (complete : HandlerComplete handlers)
    {q' : ClightSemantics.State (clightModel p r)} {t}
    (step : Step (clightModel p r) (Concrete.Laws.Clight1FunctionEntry p r) q t q') (ext : q.CallsExternal) :
    ∃ bound, ∀ n ≥ bound, Handles (handlers n) q := by
  cases step <;> try exact False.elim ext
  case externalFunction call => exact complete _ _ _ _ _ _ call
  case builtin args call =>
    obtain ⟨bound, ok⟩ := complete _ _ _ _ _ _ call
    refine ⟨bound, fun n large vs other => ?_⟩
    cases EvalExprList.unique (Concrete.Laws.stepFunctional p r).toEvalFunctional args other
    exact ok n large

/-- One terminating path suffices. Each certified successor is unique,
so every alternative execution follows the same path. -/
private theorem covered_of_steps {handlers : Nat → Handler r}
    (path : (clightSystem p r f).Ends x q v)
    (runtime : ∀ z, (clightSystem p r f).Reaches x q z → z.CallsExternal →
      ∀ t s, Step (clightModel p r) (Concrete.Laws.Clight1FunctionEntry p r) z t s →
        ∃ bound, ∀ n ≥ bound, Handles (handlers n) z) :
    EventuallyCovered handlers f x q := by
  induction path with
  | final final =>
    intro z reach nf
    cases reach with
    | refl => exact absurd final (nf _)
    | step notFinal _ _ => exact absurd final (notFinal _)
  | @step a b _ nf sem _ ih =>
    have after := ih (fun s rs => runtime s (.step nf sem rs))
    obtain ⟨_, transition⟩ := sem
    have here : ∃ bound, ∀ n ≥ bound, (next (handlers n) a).isSome = true := by
      by_cases ext : a.CallsExternal
      · obtain ⟨bound, ok⟩ := runtime a (.refl _) ext _ _ transition
        exact ⟨bound, fun n large => next_complete transition (ok n large)⟩
      · exact ⟨0, fun n _ => next_complete transition (handles_internal _ ext)⟩
    intro z reach notFinal
    cases reach with
    | refl => exact here
    | step _ other tail =>
      obtain ⟨n, ok⟩ := here
      obtain ⟨out, _⟩ := Option.isSome_iff_exists.mp (ok n (Nat.le_refl _))
      obtain ⟨_, alternative⟩ := other
      rw [(out.property.unique alternative).trans (out.property.unique transition).symm] at tail
      exact after z tail notFinal

/-- A single runtime proof suffices for all entries and all results.
No program-specific coverage or source certificate is required. -/
theorem HandlerComplete.rounds_iff_run {handlers : Nat → Handler r} (complete : HandlerComplete handlers)
    {id : Clight.Ident} {args : List Value} {m : Memory.State} (entry : entry? p id = some f) :
    (∃ bound, ∀ n ≥ bound, checkRounds (some m) p (handlers n) id args n = some (f, v)) ↔
    (clightSystem p r f).Run ⟨args, m, .stop⟩ v := by
  rw [rounds_iff entry]
  exact ⟨And.right, fun path => ⟨covered_of_steps path
    (fun _ _ ext _ _ step => complete.handles step ext), path⟩⟩

/-- Along any terminating path, internal steps add no coverage obligations.
It suffices to handle the external requests reached on that path. -/
theorem coverage_iff_runtime {handlers : Nat → Handler r}
    (path : (clightSystem p r f).Ends x q v) :
    EventuallyCovered handlers f x q ↔ RuntimeCovered handlers f x q := by
  constructor
  · intro covered z reach ext
    have nf : ∀ v, ¬ (clightSystem p r f).Final x z v := by
      rintro v ⟨m, rfl⟩
      exact ext
    obtain ⟨bound, ok⟩ := covered z reach nf
    exact ⟨bound, fun n large => handles_of_next (ok n large)⟩
  · intro runtime
    exact covered_of_steps path (fun z reach ext _ _ _ => runtime z reach ext)

/-- A total correctness entry always supplies the path required to reduce coverage
to runtime calls. The source result may have any type. -/
theorem entry_coverage_iff_runtime {handlers : Nat → Handler r} {args : List Value}
    {m : Memory.State} {B : Type} {out : B → Value} {inj : ∀ a b, out a = out b → a = b}
    {spec : Unit → B}
    (total : TotalCorrect (clightSystem p r f) (inputsAt p r args (some m))
      (clightOutputs p r out inj) spec) :
    EventuallyCovered (p := p) handlers f ⟨args, m, .stop⟩ (.calling (.internal f) args .stop m) ↔
    RuntimeCovered (p := p) handlers f ⟨args, m, .stop⟩ (.calling (.internal f) args .stop m) := by
  obtain ⟨_, path⟩ := (total.terminates () ⟨args, m, .stop⟩ ⟨rfl, rfl, trivial⟩).ends
  exact coverage_iff_runtime path

/-- For any source-certified decision whose runtime operations are supported,
batched replay eventually returns true exactly when the proposition holds. -/
theorem rounds_true_iff {handlers : Nat → Handler r} {id : Clight.Ident} {args : List Value}
    {m : Memory.State} {out : Bool → Value} {inj : ∀ a b, out a = out b → a = b}
    {spec : Unit → Bool} {goal : Prop} [Decidable goal]
    (entry : entry? p id = some f)
    (total : TotalCorrect (clightSystem p r f) (inputsAt p r args (some m))
      (clightOutputs p r out inj) spec)
    (decision : spec () = decide goal)
    (runtime : RuntimeCovered (p := p) handlers f ⟨args, m, .stop⟩
      (.calling (.internal f) args .stop m)) :
    (∃ bound, ∀ n ≥ bound, checkRounds (some m) p (handlers n) id args n = some (f, out true)) ↔
      goal := by
  rw [rounds_decision_iff entry total decision, entry_coverage_iff_runtime total,
    and_iff_right runtime, decide_eq_true_iff]

/-- Any execution that stays inside Clight needs no runtime support.
This includes internal calls, recursion, loops and memory operations. -/
theorem RuntimeCovered.of_internal {handlers : Nat → Handler r}
    (internal : ∀ z, (clightSystem p r f).Reaches x q z → ¬z.CallsExternal) :
    RuntimeCovered handlers f x q :=
  fun z reach ext => absurd ext (internal z reach)

/-- The cached checker shares the batched checker's eventual results
for every value, regardless of whether there is a source certificate. -/
theorem Stack.eventually_iff_rounds {id : Clight.Ident} {args : List Value}
    {m : Memory.State} (entry : entry? p id = some f) :
    (∃ bound, ∀ n ≥ bound, Stack.check (some m) p id args n = some (f, v)) ↔
    (∃ bound, ∀ n ≥ bound,
      checkRounds (some m) p (applications p n) id args n = some (f, v)) := by
  rw [Stack.check_iff entry, rounds_iff entry]

/-- A single terminating execution determines the result for every caller
when its external calls are covered. In particular, no separate determinism or
termination proof is needed for internal Clight programs. -/
theorem total_iff_run {handlers : Nat → Handler r} {id : Clight.Ident} {args : List Value}
    {m : Memory.State} {B : Type} {out : B → Value} {inj : ∀ a b, out a = out b → a = b}
    {spec : Unit → B} (entry : entry? p id = some f)
    (runtime : RuntimeCovered (p := p) handlers f ⟨args, m, .stop⟩
      (.calling (.internal f) args .stop m)) :
    TotalCorrect (clightSystem p r f) (inputsAt p r args (some m))
      (clightOutputs p r out inj) spec ↔
    (clightSystem p r f).Run ⟨args, m, .stop⟩ (out (spec ())) := by
  constructor
  · intro total
    obtain ⟨w, path, result⟩ := total.returnsCorrectly () ⟨args, m, .stop⟩ ⟨rfl, rfl, trivial⟩
    change w = out (spec ()) at result
    exact result ▸ path
  · intro path
    obtain ⟨n, ok⟩ := eventually_checkFrom entry path ((coverage_iff_runtime path).mpr runtime)
    have total := totalFrom (some m) p (handlers n) id f args n out inj (spec ())
      (ok n (Nat.le_refl _) n (Nat.le_refl _))
    exact total

/-- Replay needs certificates only for the external calls of a checked, call-closed
set of functions. The path supplies progress, and the call graph excludes builtins
and calls outside `allowed`. The handler can use a different bound at each call. -/
theorem EventuallyCovered.of_callsClosedCheck {handlers : Nat → Handler r}
    {functions : List Clight.Ident} {allowed : List Clight.ExternalFunction}
    {args : List Value} {m : Memory.State} {v : Value}
    (names : (p.input.definitions.map Prod.fst).Nodup)
    (closed : callsClosedCheck p functions = true)
    (checked : calledExternalsCheck p functions allowed = true)
    (member : DefinedFunctions p functions f)
    (complete : ∀ ef ∈ allowed, ∀ vs m t v m', r.externalCall ef vs m t v m' →
      ∃ bound, ∀ n ≥ bound, (handlers n ef vs m).isSome = true)
    (path : (clightSystem p r f).Run ⟨args, m, .stop⟩ v) :
    EventuallyCovered (p := p) handlers f ⟨args, m, .stop⟩ (.calling (.internal f) args .stop m) := by
  have graph := externalCallsClosed_of_callsClosedCheck (runtime := r) names closed
  let inside := ExternalCallsState (Concrete.Laws.Clight1FunctionEntry p r)
    (DefinedFunctions p functions) (CalledExternals p functions) (calledCallee p functions) .stop
  -- Propagate the call graph invariant up to the first return to the entry continuation.
  have follows : ∀ {a z}, (clightSystem p r f).Reaches ⟨args, m, .stop⟩ a z →
      inside a → inside z := by
    intro a z reaches
    induction reaches with
    | refl => exact id
    | step nf sem _ ih =>
      obtain ⟨_, transition⟩ := sem
      exact fun start => ih (ExternalCallsState.step graph
        (show (Continuation.stop : Continuation (clightModel p r)).IsCall from trivial) start
        (fun y memory eq => nf y ⟨memory, eq⟩) transition)
  apply covered_of_steps path
  intro z reach ext t target step
  cases follows reach (.internal (.calling member rfl)) with
  | internal h => exact absurd ext h.not_callsExternal
  | external called =>
    cases step with
    | externalFunction call =>
      exact complete _ (mem_of_calledExternalsCheck checked called) _ _ _ _ _ call

end CertiLean.EndToEnd.Replay
