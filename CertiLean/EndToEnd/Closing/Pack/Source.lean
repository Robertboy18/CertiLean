/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Source.Ownership.MarkTotal
import CertiLean.EndToEnd.Closing.ForwardedInitializer
import CertiLean.Source.Readback

/-! # Evaluating constructor-building initializers

`Graph` and `Frame` describe the source states of such an initializer: the heap lies below the
allocation frontier, which is at least a base, and every counted object lies at an address at
least that base and is a constructor with present fields; the listed roots are persistent and
present, and locals are present. `evaluate` and `run?` evaluate let values and a body of lets, persistent increments
and a returned heap address, passing calls to a `Handler`. Assuming `Sound` for the handler and the
stored values of the listed roots, `evaluate_sound` and `run_sound` show that each successful
evaluation is a source execution in `machine P stored` that keeps the graph, and `build` adds a
persistence walk of the result after leaving the frame.
-/

namespace CertiLean.EndToEnd.Closing.Pack

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Ownership.Invariant
open CertiLean.Runtime

/-- Counted objects must lie above the old frontier and have constructor fields. Uncounted children may be
arrays, strings or any other payload, and several fields may point to them. -/
structure Graph (base : Nat) (s : State) : Prop where
  frontier : base ≤ s.next
  below : s.HeapBelowNext
  fields : ∀ a o, s.heap a = some o → o.header.references ≠ .uncounted →
    ∃ vs us bs, o.payload = .constructor vs us bs ∧ base ≤ a ∧ ∀ v ∈ vs, PresentValue s v

variable {base : Nat} {s : State} {names : List Name} {value : Name → Value}

/-- Marking only visits children of counted constructors. -/
theorem Graph.closed (g : Graph base s) : s.MarkClosed := by
  intro a o found nz
  obtain ⟨vs, _, _, payload, _, live⟩ := g.fields a o found nz
  exact ⟨vs, by rw [payload]; rfl, live⟩

/-- Returning to a caller restores its locals and leaves the graph intact. -/
theorem Graph.leave (g : Graph base s) (caller : State) : Graph base (Source.Model.leave caller s) := by
  refine ⟨g.frontier, g.below, ?_⟩
  intro a o found nz
  obtain ⟨vs, us, bs, payload, fresh, live⟩ := g.fields a o found nz
  exact ⟨vs, us, bs, payload, fresh, fun v mem => PresentValue.mono (fun _ h => h) (live v mem)⟩

/-- A frame may read the supplied persistent roots and any local it bound. -/
structure Frame (base : Nat) (names : List Name) (value : Name → Value) (s : State) : Prop extends Graph base s where
  roots : ∀ n ∈ names, s.Persistent (value n) ∧ PresentValue s (value n)
  locals : ∀ x v, s.read x = some v → PresentValue s v

/-- Writing a live value keeps every lookup in the frame live. -/
theorem Frame.write (f : Frame base names value s) (x : FVarId) {v : Value} (live : PresentValue s v) :
    Frame base names value (s.write x v) := by
  refine ⟨⟨f.frontier, f.below, ?_⟩, ?_, ?_⟩
  · intro a o found nz
    obtain ⟨vs, us, bs, payload, fresh, all⟩ := f.fields a o found nz
    exact ⟨vs, us, bs, payload, fresh, fun w mem => PresentValue.mono (fun _ h => h) (all w mem)⟩
  · intro n mem
    exact ⟨(f.roots n mem).1, PresentValue.mono (fun _ h => h) (f.roots n mem).2⟩
  · intro y w read
    rw [State.read_write] at read
    apply PresentValue.mono (state := s) (fun _ h => h)
    split at read
    · cases read; exact live
    · exact f.locals _ _ read

/-- Allocation above the frontier preserves persistent roots and all live
values. The fresh object's fields may repeat any earlier live address. -/
theorem Frame.ctor (f : Frame base names value s) (info : CtorInfo) {vs : List Value}
    (live : ∀ v ∈ vs, PresentValue s v) :
    Frame base names value (s.constructorAllocation info vs).1 ∧
      PresentValue (s.constructorAllocation info vs).1 (s.constructorAllocation info vs).2 ∧
      (∀ a o, s.heap a = some o → (s.constructorAllocation info vs).1.heap a = some o) := by
  unfold State.constructorAllocation
  split
  · exact ⟨f, trivial, fun _ _ h => h⟩
  let t := (s.allocateConstructor info vs).1
  have kept : ∀ a o, s.heap a = some o → t.heap a = some o := by
    intro a o found
    exact (s.allocateConstructor_heap_of_lt info vs (f.below a o found)).trans found
  have remains : ∀ {v}, PresentValue s v → PresentValue t v := by
    intro v hp
    refine PresentValue.mono ?_ hp
    intro a h
    obtain ⟨o, lookup⟩ := Option.isSome_iff_exists.mp h
    exact Option.isSome_iff_exists.mpr ⟨o, kept a o lookup⟩
  refine ⟨⟨⟨Nat.le.step f.frontier, s.allocate_heapBelowNext _ f.below, ?_⟩, ?_, ?_⟩, ?_, kept⟩
  · intro a o found nz
    change (if a = s.next then some (HeapObject.initialConstructor info vs)
      else s.heap a) = some o at found
    split at found
    · subst a; cases found; exact ⟨vs, _, _, rfl, f.frontier, fun v mem => remains (live v mem)⟩
    · obtain ⟨us, ws, bs, payload, fresh, all⟩ := f.fields a o found nz
      exact ⟨us, ws, bs, payload, fresh, fun v mem => remains (all v mem)⟩
  · intro n mem
    refine ⟨?_, remains (f.roots n mem).2⟩
    intro a eq
    obtain ⟨o, lookup, zero⟩ := (f.roots n mem).1 a eq
    exact ⟨o, kept _ _ lookup, zero⟩
  · exact fun x v found => remains (f.locals x v found)
  · simp [PresentValue, State.allocateConstructor, State.allocate, Heap.insert]

/-- A warm initializer calls members of its module and reads from its certified table. -/
abbrev machine (P : List (Decl .impure)) (stored : Name → Option Value) :=
  CertiLean.Runtime.model ((Source.Model.prims.withWarmCells stored).closeCallsAt
    (GlobalInfo.ofDecls P) P)

variable {P : List (Decl .impure)} {stored : Name → Option Value}

/-- All object arguments in a frame are present, including erased fields. -/
theorem Frame.args (f : Frame base names value s) {as : List (Arg .impure)} {vs : List (machine P stored).Value}
    (args : EvalArgs (machine P stored) s as vs) : ∀ v ∈ vs, PresentValue s v := by
  induction args with
  | nil => simp
  | cons a _ ih =>
    intro v mem
    rcases List.mem_cons.mp mem with eq | rest
    · subst v
      cases a with
      | erased => trivial
      | fvar read => exact f.locals _ _ read
    · exact ih v rest


/-- A call handler: from a callee name, argument values and a state it returns the final state
and the result, or `none`. `Sound` states when its successful results are source calls. -/
abbrev Handler := Name → List Value → State → Option (State × Value)

/-- Each successful helper call must implement the source call relation
and frame every pre-existing object, even one not passed as an argument. -/
def Sound (P : List (Decl .impure)) (stored : Name → Option Value) (names : List Name)
    (value : Name → Value) (call : Handler) : Prop :=
  ∀ {base} {s t : State} {n} {vs : List Value} {v}, Frame base names value s → (∀ x ∈ vs, PresentValue s x) →
    call n vs s = some (t, v) →
    (machine P stored).call n vs s t v ∧ Frame base names value t ∧ PresentValue t v ∧
      (∀ a o, s.heap a = some o → t.heap a = some o)

variable {call : Handler}

/-- Evaluate one let value. A constructor reads its arguments before allocating; a `.fap` of a
listed name without arguments returns the value of that persistent root; any other `.fap`
evaluates its arguments and passes them to `call`; a natural literal below `smallNatBound` gives a
tagged value; an erased value stays erased. Any other let value gives `none`. -/
def evaluate (call : Handler) (P : List (Decl .impure)) (stored : Name → Option Value)
    (names : List Name) (value : Name → Value) (s : State) :
    LetValue .impure → Option (State × Value)
  | .ctor info args =>
    (Source.Readback.evalArgs? (machine P stored) s args.toList).map (s.constructorAllocation info)
  | .fap n args =>
    if n ∈ names ∧ args.toList = [] then some (s, value n)
    else (Source.Readback.evalArgs? (machine P stored) s args.toList).bind fun vs => call n vs s
  | .lit (.nat n) =>
    if n < smallNatBound RuntimeLimits.lean64 then some (s, .tagged n) else none
  | .erased => some (s, Value.erased)
  | _ => none

/-- The executable check provides an actual LCNF step and the live inputs
for the next step, for every assignment of values to the warm roots. -/
theorem evaluate_sound (sound : Sound P stored names value call) (f : Frame base names value s)
    (table : ∀ n ∈ names, stored n = some (value n))
    {rhs : LetValue .impure} {t : State} {v : Value}
    (eq : evaluate call P stored names value s rhs = some (t, v)) (ty : Expr) :
    EvalLet (machine P stored) s ty rhs t v ∧ Frame base names value t ∧
      PresentValue t v ∧ (∀ a o, s.heap a = some o → t.heap a = some o) := by
  unfold evaluate at eq
  split at eq
  · rename_i info args
    obtain ⟨vs, found, same⟩ := Option.map_eq_some_iff.mp eq
    have arguments := Source.Readback.evalArgs?_sound found
    have good := f.ctor info (f.args arguments)
    rw [same] at good
    exact ⟨.constructor arguments (ConstructorAllocation.iff_constructorAllocation_eq.mpr same), good⟩
  · rename_i n args
    split at eq
    · rename_i ok
      cases eq
      have cell := table n ok.1
      refine ⟨.fullApply (values := []) ?_ ?_, f, (f.roots n ok.1).2, fun _ _ h => h⟩
      · rw [ok.2]; exact .nil
      · apply Source.closedCall_prim
        rw [Primitives.withWarmCells_call_stored cell]
        exact .read cell (f.roots n ok.1).1
    · obtain ⟨vs, args, callEq⟩ := Option.bind_eq_some_iff.mp eq
      have arguments := Source.Readback.evalArgs?_sound args
      obtain ⟨run, rest⟩ := sound f (f.args arguments) callEq
      exact ⟨.fullApply arguments run, rest⟩
  · split at eq
    · rename_i small
      cases eq
      exact ⟨.literal (.natImmediate small), f, trivial, fun _ _ h => h⟩
    · contradiction
  · cases eq; exact ⟨.erased, f, trivial, fun _ _ h => h⟩
  · contradiction

/-- Compute the result of a sequence of let bindings evaluated by `evaluate` and
persistent increments. Require a pointer result for the object publisher. -/
def run? (call : Handler) (P : List (Decl .impure)) (stored : Name → Option Value)
    (names : List Name) (value : Name → Value) (s : State) :
    Code .impure → Option (State × Address)
  | .let d k =>
    match evaluate call P stored names value s d.value with
    | some (t, v) => run? call P stored names value (t.write d.fvarId v) k
    | none => none
  | .inc x _ _ true k =>
    if (s.read x).isSome then run? call P stored names value s k else none
  | .return x =>
    match s.read x with
    | some (.heap a) => some (s, a)
    | _ => none
  | _ => none

/-- Every successful evaluation is an execution of the original body. The
resulting graph still has all its counted objects and live edges accounted for. -/
theorem run_sound (sound : Sound P stored names value call) {s : State} (f : Frame base names value s)
    (table : ∀ n ∈ names, stored n = some (value n))
    {code : Code .impure} {t : State} {a : Address}
    (eq : run? call P stored names value s code = some (t, a)) :
    Exec (machine P stored) .empty s code (.returned (.heap a) t) ∧
      Graph base t ∧ PresentValue t (.heap a) ∧
      (∀ b o, s.heap b = some o → t.heap b = some o) := by
  cases code with
  | «let» d k =>
    rw [run?] at eq
    split at eq
    · rename_i u v step
      obtain ⟨letRun, safe, live, preserves⟩ := evaluate_sound sound f table step d.type
      obtain ⟨more, g, out, kept⟩ := run_sound sound (safe.write d.fvarId live) table eq
      exact ⟨(Exec.let_iff _ _ _ _ _ _).mpr ⟨u, v, letRun, more⟩, g, out,
        fun b o h => kept b o (preserves b o h)⟩
    · contradiction
  | inc x n check persistent k =>
    cases persistent <;> simp only [run?, reduceCtorEq] at eq
    split at eq
    · rename_i found
      obtain ⟨v, read⟩ := Option.isSome_iff_exists.mp found
      obtain ⟨more, result⟩ := run_sound sound f table eq
      exact ⟨.increment read (Increment.persistent v _ _ _) more, result⟩
    · contradiction
  | «return» x =>
    rw [run?] at eq
    split at eq
    · rename_i read
      cases eq
      exact ⟨.return read, f.toGraph, f.locals _ _ read, fun _ _ h => h⟩
    · contradiction
  | _ => simp [run?] at eq
termination_by structural code

/-- The caller provides only persistent inputs. The check supplies the
execution and the complete finite marking walk, including repeated references. -/
theorem build (sound : Sound P stored names value call) (table : ∀ n ∈ names, stored n = some (value n))
    (roots : ∀ n ∈ names, s.Persistent (value n) ∧ PresentValue s (value n))
    (g : Graph base s) {code : Code .impure}
    (ok : (run? call P stored names value (Source.Model.enter s) code).isSome = true) :
    ∃ t a final, Exec (machine P stored) .empty (Source.Model.enter s) code
        (.returned (.heap a) t) ∧
      Graph base (Source.Model.leave s t) ∧
      MarkPersistent (.heap a) (Source.Model.leave s t) final ∧
      run? call P stored names value (Source.Model.enter s) code = some (t, a) ∧
      (∀ b o, s.heap b = some o → (Source.Model.leave s t).heap b = some o) := by
  have start : Frame base names value (Source.Model.enter s) :=
    ⟨g.leave (Source.Model.enter s), fun n mem =>
      ⟨(roots n mem).1, PresentValue.mono (fun _ h => h) (roots n mem).2⟩,
      fun _ _ h => nomatch h⟩
  obtain ⟨⟨t, a⟩, eq⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨exec, graph, live, kept⟩ := run_sound sound start table eq
  have left := graph.leave s
  obtain ⟨final, mark⟩ := left.closed.exists_mark left.below
    (PresentValue.mono (state := t) (fun _ h => h) live)
  exact ⟨t, a, final, exec, left, mark, eq, kept⟩

/-- Marking clears counts without losing any of the edges that a later
publication might need. Unreachable allocations may stay counted. -/
theorem Graph.mark {base : Nat} {s t : State} {xs ys : List Value}
    (g : Graph base s) (run : MarkPersistentRun xs s ys t) :
    Graph base t := by
  induction run with
  | refl => exact g
  | tail step _ ih =>
    apply ih
    cases step with
    | tagged | persistent => exact g
    | @mark a _ _ _ obj lookup counted children =>
      obtain ⟨_, live, old⟩ := markClosed_clear (a := a) (o := obj) g.closed
      refine ⟨g.frontier, ?_, ?_⟩
      · intro b p h
        by_cases eq : b = a
        · subst b; exact g.below _ _ lookup
        · exact g.below b p (by simpa [State.replaceObject, Heap.insert, eq] using h)
      · intro b p h nz
        obtain ⟨vs, us, bs, payload, lower, kids⟩ := g.fields b p (old b p h nz).2 nz
        exact ⟨vs, us, bs, payload, lower, fun v mem => live v (kids v mem)⟩
end CertiLean.EndToEnd.Closing.Pack
