/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Simulation.Concrete.Closure.DirectApplications
public import CertiLean.Simulation.Concrete.Closure.NestedCalls

/-! # Direct closure calls inside module bodies

The depth counts nested calls of a function whose body is certified in
the module. At each application the bound counts the returned closures
that receive excess arguments. Neither limit consumes the other.
-/

@[expose] public section
namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean CertiLean.EmitC
open CertiLean.Runtime
  (HeapLaw Increments KeepInPlace Primitives ReferenceDecrement State SynchronousRelease)

variable {call : SourceCalls} {bound : Nat}

/-- Direct applications preserve every transitive relation preserved
by their calls, allocations and count operations. -/
theorem DirectApplications.keeps {rel : State → State → Prop}
    (trans : ∀ {s t u}, rel s t → rel t u → rel s u)
    (allocate : ∀ (s : State) f n xs, rel s (s.allocateClosure f n xs).1)
    (increments : ∀ {xs s t}, Increments xs s t → rel s t)
    (release : ∀ {xs ys s t}, SynchronousRelease xs s ys t → rel s t)
    (decrement : ∀ {a s t}, ReferenceDecrement (.heap a) 1 false false none s t → rel s t)
    (erase : ∀ (s : State) a, rel s (s.eraseObject a))
    (calls : ∀ {f xs s t v}, call f xs s t v → rel s t)
    {c xs s t v} (step : DirectApplications call bound c xs s t v) : rel s t := by
  induction bound generalizing c xs s with
  | zero =>
    rcases step with (matched | shared) | exclusive
    · exact matched.keeps (call := call) (rel := rel) trans increments release erase calls
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, make, copy, _, _, drop⟩ := shared
      rw [make.state_eq] at copy
      exact trans (allocate _ _ _ _) (trans (increments copy) (decrement drop))
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, make, rfl⟩ := exclusive
      rw [make.state_eq]
      exact trans (allocate _ _ _ _) (erase _ _)
  | succ _ ih =>
    rcases step with previous | over
    · exact ih previous
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hold, run, suffix⟩ := over
    refine trans ?_ (ih suffix)
    cases hold with
    | exclusive => exact trans (calls run) (erase _ _)
    | shared _ copy _ _ _ drop =>
      exact trans (increments copy) (trans (calls run) (decrement drop))

/-- The setter and deletion facts are preserved through every prefix
allocation and through the applications of returned closures. -/
theorem _root_.CertiLean.Runtime.Primitives.KeepsInPlace.withDirectApplications
    {primitives : Primitives} (keeps : primitives.KeepsInPlace) (calls : KeepInPlace call)
    (bound : Nat) :
    (primitives.withApplyClosure (DirectApplications call bound)).KeepsInPlace where
  counted :=
    { keeps.counted with
      applyClosure := fun step =>
        DirectApplications.keeps (call := call) (rel := State.KeepsCounted)
          State.KeepsCounted.trans
          (fun s f n xs => State.KeepsCounted.allocate s
            (object := .initialClosure f n xs) (by nofun))
          Increments.keepsCounted SynchronousRelease.keepsCounted
          ReferenceDecrement.keepsCounted State.KeepsCounted.eraseObject
          (fun run => (calls run).1) step }
  constructors :=
    have law := State.keepsConstructors_law
    { keeps.constructors with
      applyClosure := fun step =>
        DirectApplications.keeps (call := call) (rel := State.KeepsConstructors)
          law.trans (fun s _ _ _ => law.allocate s _) law.increments law.release
          law.decrement law.erase (fun run => (calls run).2) step }

/-- A body called through a closure enters with the actual parameter
types and returns into the caller's original local environment. -/
def DirectBodyCall (primitives : Primitives) (globals : GlobalInfo) (P : List (Decl .impure))
    (declaration : Decl .impure) (body : Code .impure) (applied : SourceCalls)
    (bound : Nat) (args : List SourceValue) (s t : State) (v : SourceValue) : Prop :=
  let rt := CertiLean.Runtime.model
    ((primitives.withApplyClosure (DirectApplications applied bound)).closeCallsAt globals P)
  ParametersTyped declaration.params.toList args ∧
    ∃ entry finish,
      bindParams rt declaration.params.toList args (Source.Model.enter s) = some entry ∧
      Exec rt .empty entry body (.returned v finish) ∧ t = Source.Model.leave s finish

/-- The call of a function that the module builds as a closure.
A terminating execution of its body supplies the result. -/
def DirectMemberCalls (primitives : Primitives) (globals : GlobalInfo) (P : List (Decl .impure))
    (built : List Name) (applied : SourceCalls) (bound : Nat) : SourceCalls :=
  fun f xs s t v => f ∈ built ∧ v.IsObject ∧
    ∃ d ∈ P, d.name = f ∧ ∃ body, d.value = .code body ∧
      DirectBodyCall primitives globals P d body applied bound xs s t v

/-- At depth zero only external callees can run. A module callee at
positive depth executes its body with one less level of nested calls. -/
def directCalls (primitives : Primitives) (globals : GlobalInfo) (P : List (Decl .impure))
    (built : List Name) (calls : Nat → SourceCalls) (bound : Nat) : Nat → SourceCalls
  | 0 => fun f xs s t v => f ∉ built ∧ calls 0 f xs s t v
  | depth + 1 => fun f xs s t v =>
    (f ∉ built ∧ calls (depth + 1) f xs s t v) ∨
      DirectMemberCalls primitives globals P built
        (directCalls primitives globals P built calls bound depth) bound f xs s t v

variable {primitives : Primitives} {globals : GlobalInfo} {P : List (Decl .impure)}
    {built : List Name} {calls : Nat → SourceCalls} {depth : Nat}

/-- External callees supply the preservation facts at every depth
where they can run. For module callees they follow from the body. -/
theorem directCalls_keepInPlace (keeps : primitives.KeepsInPlace)
    (given : ∀ below ≤ depth, KeepInPlace (calls below)) :
    KeepInPlace (directCalls primitives globals P built calls bound depth) := by
  induction depth with
  | zero => exact fun _ _ _ _ _ h => given 0 (Nat.le_refl _) h.2
  | succ depth ih =>
    rintro _ _ _ _ _ (⟨_, run⟩ | ⟨_, _, d, declared, _, _, value, _, _, _, bind, exec, rfl⟩)
    · exact given _ (Nat.le_refl _) run
    have previous := ih fun below le => given below (Nat.le_succ_of_le le)
    exact ((Primitives.KeepsInPlace.withPartialApply
        (keeps.withDirectApplications previous bound) globals).closedCall
          fun _ _ _ _ _ called => called).keepInPlace
      (Primitives.closeCallsAt_call declared value bind exec)

/-- Calls of the module preserve the caller's locals by construction. -/
theorem directCalls_reads
    (reads : ∀ f xs s t v, calls depth f xs s t v → ∀ id, t.read id = s.read id) :
    ∀ f xs s t v, directCalls primitives globals P built calls bound depth f xs s t v →
      ∀ id, t.read id = s.read id := by
  cases depth with
  | zero => exact fun _ _ _ _ _ h => reads _ _ _ _ _ h.2
  | succ =>
    rintro _ _ _ _ _ (⟨_, run⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩)
    · exact reads _ _ _ _ _ run
    · exact fun _ => rfl

/-- Calls of the module explicitly require an object result. -/
theorem directCalls_results (results : ∀ {f xs s t v}, calls depth f xs s t v → v.IsObject)
    {f xs s t v} (run : directCalls primitives globals P built calls bound depth f xs s t v) :
    v.IsObject := by
  cases depth with
  | zero => exact results run.2
  | succ => exact run.elim (fun outside => results outside.2) fun inside => inside.2.1

end CertiLean.CompCert.V318.Concrete.Runtime
