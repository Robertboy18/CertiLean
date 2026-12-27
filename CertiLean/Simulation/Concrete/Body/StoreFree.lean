/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.HeapBelow

import all CertiLean.Source.Extern
import all Lean.Compiler.LCNF.Basic

/-!
# Runs with no store keep the heap

* `storeFree p code`: every `let` of `code` passes `p`, and `code` has no store, count step or
  deletion, through join point bodies and the alternatives of `cases`.
* `Exec.invariant_of_storeFree`: a state predicate that every write and every evaluation of a `let`
  that passes `p` keeps holds after every terminating run of a `storeFree p` code.
* `Exec.heap_eq_of_storeFree`: in the concrete model with the concrete literals, a run of code
  whose `let`s only read (`heapReadValue`), make fixed-width scalar literals and call names whose
  calls keep the heap keeps the heap.
* `Source.closedCall_heap_eq`: every closed call of a name of a set whose bodies pass
  `storeFree` and whose primitive calls keep the heap keeps the heap, by
  `Source.closedCall_induction`.
* `Source.Model.Prim.state_eq_of_mem_rowNames`: a primitive step of a name with a header row
  (`UInt8.decEq` among them) keeps the state, so its calls keep the heap.

All results hold for every runtime model or primitives, module, code and run.
-/

@[expose] public section

namespace CertiLean

open Lean Lean.Compiler.LCNF

mutual
/-- `storeFree p code`: every `let` of `code` passes `p` and `code` has no store, count step or
deletion, through join point bodies and the alternatives of `cases`. -/
def storeFree (p : LetDecl .impure → Bool) : Code .impure → Bool
  | .let d k => p d && storeFree p k
  | .fun _ _ _ => true
  | .jp d k => storeFreeFunDecl p d && storeFree p k
  | .jmp _ _ => true
  | .cases cs => storeFreeCases p cs
  | .return _ => true
  | .unreach _ => true
  | .oset .. => false
  | .uset .. => false
  | .sset .. => false
  | .setTag .. => false
  | .inc .. => false
  | .dec .. => false
  | .del .. => false
  termination_by structural c => c
/-- `storeFree p` of the body of a join point. -/
def storeFreeFunDecl (p : LetDecl .impure → Bool) : FunDecl .impure → Bool
  | .mk _ _ _ _ b => storeFree p b
  termination_by structural d => d
/-- `storeFree p` of every alternative of a `cases`. -/
def storeFreeCases (p : LetDecl .impure → Bool) : Cases .impure → Bool
  | .mk _ _ _ alts => storeFreeAlts p alts
  termination_by structural cs => cs
/-- `storeFree p` of every alternative in an array. -/
def storeFreeAlts (p : LetDecl .impure → Bool) : Array (Alt .impure) → Bool
  | ⟨alts⟩ => storeFreeAltList p alts
  termination_by structural alts => alts
/-- `storeFree p` of every alternative in a list. -/
def storeFreeAltList (p : LetDecl .impure → Bool) : List (Alt .impure) → Bool
  | [] => true
  | a :: alts => storeFreeAlt p a && storeFreeAltList p alts
  termination_by structural alts => alts
/-- `storeFree p` of the code of an alternative. -/
def storeFreeAlt (p : LetDecl .impure → Bool) : Alt .impure → Bool
  | .alt _ _ k _ => storeFree p k
  | .ctorAlt _ k _ => storeFree p k
  | .default k => storeFree p k
  termination_by structural a => a
end

/-- The code of an alternative of a `storeFree p` alternative list is `storeFree p`. -/
theorem storeFreeAltList_mem {p : LetDecl .impure → Bool} :
    ∀ {alts : List (Alt .impure)}, storeFreeAltList p alts = true →
      ∀ alt ∈ alts, storeFree p alt.getCode = true
  | [], _, _, member => nomatch member
  | a :: alts, checked, alt, member => by
    simp only [storeFreeAltList, Bool.and_eq_true] at checked
    rcases List.mem_cons.mp member with rfl | member
    · cases alt with
      | alt _ _ k _ => exact checked.1
      | ctorAlt _ k _ => exact checked.1
      | default k => exact checked.1
    · exact storeFreeAltList_mem checked.2 alt member

/-- `JoinsStoreFree p joins`: the body of every join point of `joins` is `storeFree p`. -/
def JoinsStoreFree (p : LetDecl .impure → Bool) (joins : JoinEnv) : Prop :=
  ∀ ⦃fvarId : FVarId⦄ ⦃decl : FunDecl .impure⦄, joins fvarId = some decl → storeFree p decl.value = true

/-- A join point whose body passes `storeFree p` keeps `JoinsStoreFree p`. -/
theorem JoinsStoreFree.insert {p : LetDecl .impure → Bool} {joins : JoinEnv}
    (held : JoinsStoreFree p joins) {decl : FunDecl .impure} (body : storeFreeFunDecl p decl = true) :
    JoinsStoreFree p (joins.insert decl) := by
  intro fvarId found lookup
  simp only [JoinEnv.insert] at lookup
  split at lookup
  · cases lookup
    cases decl
    simp only [storeFreeFunDecl] at body
    exact body
  · exact held lookup

/-- The alternative that a `cases` that passes `storeFree p` selects passes `storeFree p`. -/
theorem storeFree_select {p : LetDecl .impure → Bool} {cs : Cases .impure} {tag : Nat}
    {body : Code .impure} (checked : storeFree p (.cases cs) = true)
    (selected : selectAlt? tag cs.alts.toList = some body) : storeFree p body = true := by
  obtain ⟨alt, member, rfl⟩ := selectAlt?_mem selected
  rcases cs with ⟨_, _, _, ⟨alts⟩⟩
  simp only [storeFree, storeFreeCases, storeFreeAlts] at checked
  exact storeFreeAltList_mem checked alt member

/-- **A state predicate that writes and the `let`s of a store-free code keep holds after its runs.**
For a check `p` of `let` declarations and a state predicate `Q` that every write and every
evaluation of a `let` that passes `p` keeps, every terminating run of a `storeFree p` code, under join
points whose bodies are `storeFree p`, from a state where `Q` holds ends in a state where `Q` holds.
It holds for every runtime model, code and run. -/
theorem Exec.invariant_of_storeFree {rt : RuntimeModel} (p : LetDecl .impure → Bool)
    (Q : rt.State → Prop)
    (write : ∀ state fvarId value, Q state → Q (rt.write state fvarId value))
    (evalLet : ∀ {decl : LetDecl .impure} {state state' result}, p decl = true →
      EvalLet rt state decl.type decl.value state' result → Q state → Q state')
    {joins : JoinEnv} {state finalState : rt.State} {code : Code .impure} {result : rt.Value}
    (execution : Exec rt joins state code (.returned result finalState))
    (checked : storeFree p code = true) (joinsChecked : JoinsStoreFree p joins) (holds : Q state) :
    Q finalState := by
  suffices ∀ {joins state code outcome}, Exec rt joins state code outcome → storeFree p code = true →
      JoinsStoreFree p joins → Q state → outcome = .returned result finalState → Q finalState from
    this execution checked joinsChecked holds rfl
  intro _ _ _ _ execution
  induction execution with
  | letStep evaluation _ induction =>
    intro checked joinsChecked holds
    simp only [storeFree, Bool.and_eq_true] at checked
    exact induction checked.2 joinsChecked (write _ _ _ (evalLet checked.1 evaluation holds))
  | joinPoint _ induction =>
    intro checked joinsChecked
    simp only [storeFree, Bool.and_eq_true] at checked
    exact induction checked.2 (joinsChecked.insert checked.1)
  | jump found _ bound _ induction =>
    exact fun _ joinsChecked holds =>
      induction (joinsChecked found) joinsChecked (bindParams_invariant Q write bound holds)
  | cases _ _ selected _ induction =>
    exact fun checked => induction (storeFree_select checked selected)
  | «return» => intro _ _ holds outcome_eq; cases outcome_eq; exact holds
  | unreachable => intro _ _ _ outcome_eq; cases outcome_eq
  | objectSet => intro checked; simp [storeFree] at checked
  | usizeSet => intro checked; simp [storeFree] at checked
  | scalarSet => intro checked; simp [storeFree] at checked
  | setTag => intro checked; simp [storeFree] at checked
  | increment => intro checked; simp [storeFree] at checked
  | decrement => intro checked; simp [storeFree] at checked
  | delete => intro checked; simp [storeFree] at checked

/-- `heapReadValue names value`: the `let` value `value` reads the heap and writes nothing: an
erased value, a `UInt8`, `UInt16`, `UInt32`, `UInt64` or `USize` literal, an object, `size_t` or
scalar field read, an `isShared` test, or a full application of a name that `names` accepts. -/
def heapReadValue (names : Name → Bool) : LetValue .impure → Bool
  | .erased => true
  | .lit (.uint8 _) | .lit (.uint16 _) | .lit (.uint32 _) | .lit (.uint64 _) | .lit (.usize _) =>
    true
  | .oproj .. => true
  | .uproj .. => true
  | .sproj .. => true
  | .isShared .. => true
  | .fap name .. => names name
  | _ => false

/-- **A store-free run in the concrete model keeps the heap.** Every terminating run, in the
concrete model of any primitives with the concrete literals (`literals`) and a call relation `calls`
whose calls of the names `names` accepts keep the heap, of a code whose `let`s pass `heapReadValue
names` and that has no store, count step or deletion (`storeFree`), under join points whose bodies
pass the same check, ends with the heap it started with. It holds for every program, code and run. -/
theorem Exec.heap_eq_of_storeFree {primitives : Runtime.Primitives} {limits : RuntimeLimits}
    (literals : Runtime.LiteralRefinement primitives limits)
    {calls : Source.CallRel (Runtime.model primitives)} {names : Name → Bool}
    (callKeeps : ∀ {name values} {state finalState : Runtime.State} {result}, names name = true →
      calls name values state finalState result → finalState.heap = state.heap)
    {joins : JoinEnv} {state finalState : Runtime.State} {code : Code .impure}
    {result : Runtime.Value}
    (execution : Exec (Source.withCall (Runtime.model primitives) calls) joins state code
      (.returned result finalState))
    (checked : storeFree (fun decl => heapReadValue names decl.value) code = true)
    (joinsChecked : JoinsStoreFree (fun decl => heapReadValue names decl.value) joins) :
    finalState.heap = state.heap := by
  refine Exec.invariant_of_storeFree _ (fun later : Runtime.State => later.heap = state.heap)
    (fun _ _ _ kept => kept) ?_ execution checked joinsChecked rfl
  intro decl _ _ _ accepted evaluation kept
  rcases decl with ⟨_, _, _, value⟩
  cases evaluation with
  | erased => exact kept
  | objectProjection _ step =>
    obtain rfl := step.preservesState
    exact kept
  | usizeProjection _ step => cases step; exact kept
  | scalarProjection _ step => cases step; exact kept
  | isShared _ step => cases step; exact kept
  | fullApply _ step =>
    exact (callKeeps (by simpa only [heapReadValue] using accepted) step).trans kept
  | literal step =>
    cases literals _ _ _ _ step <;> first | exact kept | simp [heapReadValue] at accepted
  | _ => simp [heapReadValue] at accepted

/-- `storeFreeBodies names P` checks that every declaration of `P` named by `names` whose value is
code passes `storeFree (heapReadValue names)`; declarations with an `extern` value pass. -/
def storeFreeBodies (names : Name → Bool) (P : List (Decl .impure)) : Bool :=
  P.all fun d => !names d.name || match d.value with
    | .code body => storeFree (fun decl => heapReadValue names decl.value) body
    | .extern _ => true

/-- **`storeFreeBodies` is sound.** A declaration of a checked module named by `names` with a code
value has a body that passes `storeFree (heapReadValue names)`. It holds for every module. -/
theorem storeFreeBodies_sound {names : Name → Bool} {P : List (Decl .impure)}
    (checked : storeFreeBodies names P = true) {d : Decl .impure} (member : d ∈ P)
    (named : names d.name = true) {body : Code .impure} (value : d.value = .code body) :
    storeFree (fun decl => heapReadValue names decl.value) body = true := by
  have passed := List.all_eq_true.mp checked d member
  simp only [named, value, Bool.not_true, Bool.false_or] at passed
  exact passed

/-- **Closed calls of store-free bodies keep the heap.** For primitives with the concrete literals
(`literals`) whose calls of the names `names` accepts keep the heap and a module `P` that passes
`storeFreeBodies names`, every closed call of a name of `names` keeps the heap. It holds for every
program, module and run. -/
theorem Source.closedCall_heap_eq {primitives : Runtime.Primitives} {P : List (Decl .impure)}
    {names : Name → Bool} {limits : RuntimeLimits}
    (literals : Runtime.LiteralRefinement primitives limits)
    (primKeeps : ∀ name values (state finalState : Runtime.State) result, names name = true →
      primitives.call name values state finalState result → finalState.heap = state.heap)
    (bodies : storeFreeBodies names P = true)
    {name : Name} {values : List Runtime.Value} {state finalState : Runtime.State}
    {result : Runtime.Value} (accepted : names name = true)
    (called : Source.closedCall (rt := Runtime.model primitives) P primitives.call
      Source.Model.enter Source.Model.leave name values state finalState result) :
    finalState.heap = state.heap := by
  refine Source.closedCall_induction
    (T := fun name _ state finalState _ =>
      names name = true → Runtime.State.heap finalState = Runtime.State.heap state)
    (fun name values state finalState result call accepted =>
      primKeeps name values state finalState result accepted call) ?_ called accepted
  intro calls _ keeps d member body value _ state _ _ _ bound execution accepted
  exact (Exec.heap_eq_of_storeFree literals (names := names)
    (fun accepted call => keeps _ _ _ _ _ call accepted) execution
    (storeFreeBodies_sound bodies member accepted value) (fun _ _ found => by cases found)).trans
    (bindParams_invariant (fun later : Runtime.State => later.heap = state.heap)
      (fun _ _ _ kept => kept) bound rfl)

/-- **A primitive step of a name with a header row keeps the state.** The names of `rowNames` are
outside `externNames` (`not_mem_rowNames_of_mem_externNames`): their only steps are the row calls,
and no step of a name of `externNames` or of a C alias applies. It holds for every name of
`rowNames`, arguments and state. -/
theorem Source.Model.Prim.state_eq_of_mem_rowNames {f : Name} {vs : List Runtime.Value}
    {s s' : Runtime.State} {r : Runtime.Value} (h : Source.Model.Prim f vs s s' r)
    (row : f ∈ Source.rowNames) : s' = s := by
  have outside : ∀ {name : Name}, name ∈ Source.externNames → name ∉ Source.rowNames :=
    fun mem => Source.not_mem_rowNames_of_mem_externNames _ mem
  cases h with
  | row => rfl
  | cAlias named ne _ =>
    exact absurd ((Source.canonical_of_not_mem fun mem => outside mem row).symm.trans named) ne
  | intArith => exact absurd row (outside (Source.Model.IntOp.facts ‹Source.Model.IntOp›).1)
  | natAdd | natSub | natMul | intOfNat | natDiv | natLand | natLor | natXor | natMod
    | intNatAbs | natShiftRight =>
    exact absurd row (outside (by mem_by_index))
  | _ => rfl

end CertiLean
