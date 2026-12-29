/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Claim.Retained.Binding
import all CertiLean.EndToEnd.Claim.Retained.Binding
import CertiLean.Simulation.Concrete.SelfTail.Let

/-!
# Reading constructor trees through recursive calls

`Traversal.step?` computes one pass through a compiled function body. It follows
constructor alternatives and field projections, checks retains and stops at a
return or a tail call. Its fuel bounds a single pass through the syntax.
`Traversal.recursiveArgs` proves termination for every input by a separate decreasing
measure on the source values. The input size and number of calls have no fixed bound.
-/

@[expose] public section

namespace CertiLean.Source.Claim.Traversal

open Lean Lean.Compiler.LCNF CertiLean.Runtime

attribute [local instance high] EmitC.Utf8.Name.bytesDecEq

/-- The result of one traversal of a function body, before following any tail call. -/
inductive Exit where
  | done (image : Image)
  | call (name : Name) (arg : Image)
  | many (name : Name) (args : List Image)

/-- Use the unary result directly for one-argument workers. -/
def Exit.invoke (f : Name) : List Image → Exit
  | [i] => .call f i
  | is => .many f is

/-- Store a projected field without losing earlier bindings used by sibling projections. -/
private def put (get : FVarId → Option Image) (x : FVarId) (i : Image) (y : FVarId) :=
  if y.name = x.name then some i else get y

/-- The constructor index, represented immediately for a nullary constructor. -/
private def tag : Image → Nat
  | .tagged n => n
  | .ctor n _ => n

/-- A tagged value needs a checked increment unless the operation is erased. -/
private def heapCell : Image → Bool
  | .tagged _ => false
  | .ctor .. => true

/-- Recover arguments in the order in which the caller passes them. -/
private def arguments (get : FVarId → Option Image) : List (Arg .impure) → Option (List Image)
  | [] => some []
  | .fvar x :: xs => do return (← get x) :: (← arguments get xs)
  | _ => none

/-- Accept a call only if the very next instruction returns the value it binds. -/
private def tail? (get : FVarId → Option Image) (f : Name) (args : Array (Arg .impure))
    (x : FVarId) (next : Code .impure) : Option Exit := do
  let .return y := next | none
  if y.name = x.name then Exit.invoke f <$> arguments get args.toList else none

/-- Follow a single finite path in the emitted body. Case selection uses the same
alternative lookup as `Exec.cases`, including the default alternative. -/
private def walk (get : FVarId → Option Image) : Nat → Code .impure → Option Exit
  | 0, _ => none
  | _ + 1, .return x => Exit.done <$> get x
  | fuel + 1, .cases c => do
    let i ← get c.discr
    if tag i < 2 ^ 32 then
      walk get fuel (← selectAlt? (tag i) c.alts.toList)
    else none
  | fuel + 1, .inc x _ check persistent next => do
    let i ← get x
    if check || persistent || heapCell i then walk get fuel next else none
  | fuel + 1, .let d next =>
    match d.value with
    | .oproj index x => do
      let .ctor _ fields ← get x | none
      walk (put get d.fvarId (← fields[index]?)) fuel next
    | .fap f args => tail? get f args d.fvarId next
    | _ => none
  | _, _ => none

/-- Start from the argument images, respecting the actual parameter binding order. -/
@[no_expose] def step? (fuel : Nat) (params : List (Param .impure)) (images : List Image) :=
  walk (fun x => do images[← parameterSlot x params]?) fuel

/-- Readbacks in a call need not have a common depth. -/
def Runs (p : Primitives) (expected : Image) (f : Name) (is : List Image) : Prop :=
  ∀ (s : State) vs, List.Forall₂ (fun v i => ∃ n, Image.read? n s v = some i) vs is →
    ∃ t r m, p.call f vs s t r ∧ Image.read? m t r = some expected

/-- A returned image must match the source result. A call must actually run
from every state holding the indicated argument and return the required image. -/
def Returns (p : Primitives) (expected : Image) : Exit → Prop
  | .done i => i = expected
  | .call f i => ∀ (s : State) v n, Image.read? n s v = some i →
      ∃ t r m, p.call f [v] s t r ∧ Image.read? m t r = some expected
  | .many f is => Runs p expected f is

/-- A single call contract for both unary and general tail calls. -/
theorem returns_invoke (p : Primitives) (expected : Image) (f : Name) (is : List Image) :
    Returns p expected (.invoke f is) ↔ Runs p expected f is := by
  match is with
  | [] | _ :: _ :: _ => rfl
  | [i] =>
    constructor
    · intro run s vs hv
      cases hv with
      | cons hi hs =>
        cases hs
        obtain ⟨d, read⟩ := hi
        exact run s _ d read
    · intro run s v n read
      exact run s [v] (.cons ⟨n, read⟩ .nil)

/-- Each image in the local map is a readback of the corresponding runtime value. -/
private def Reads (s : State) (get : FVarId → Option Image) : Prop :=
  ∀ x i, get x = some i → ∃ v n, s.read x = some v ∧ Image.read? n s v = some i

variable {p : Primitives} {s : State} {get : FVarId → Option Image} {x : FVarId}
  {i expected : Image} {v : Value} {n : Nat} {exit : Exit}

/-- Both immediate and heap constructor images determine the tag of the
source value. The size check also covers runtimes requesting small tags. -/
private theorem read_tag (read : Image.read? n s v = some i) (small : tag i < 2 ^ 32) :
    (model p).tag v s = some (tag i) := by
  refine Value.readTag?_of_caseTag? ?_ (fun _ => small)
  cases n with
  | zero => cases read
  | succ n =>
    cases v with
    | scalar => cases read
    | tagged => cases read; rfl
    | heap a =>
      rw [Image.read?.eq_3] at read
      split at read
      · rename_i header fields found
        obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp read
        cases eq
        exact congrArg (Option.map (·.header.tag)) found
      · contradiction

/-- Projecting a field changes only the locals, including when it shadows an older value. -/
private theorem Reads.write (reads : Reads s get) (read : Image.read? n s v = some i) :
    Reads (s.write x v) (put get x i) := by
  intro y j h
  unfold put at h
  split at h
  · rename_i eq
    cases h
    refine ⟨v, n, ?_, ?_⟩
    · simp [State.read, State.write, eq]
    · rw [Image.read?_heap_eq (s := s) (t := s.write x v) rfl, read]
  · rename_i ne
    obtain ⟨w, m, localRead, held⟩ := reads y j h
    refine ⟨w, m, ?_, ?_⟩
    · simpa [State.read, State.write, ne] using localRead
    · rw [Image.read?_heap_eq (s := s) (t := s.write x v) rfl, held]

/-- Incrementing a reference preserves all local readbacks, including aliases. -/
private theorem Reads.inc {count : Nat} {check persistent : Bool} {t : State}
    (reads : Reads s get) (inc : Increment v count check persistent s t) : Reads t get := by
  intro y j h
  obtain ⟨w, m, localRead, held⟩ := reads y j h
  exact ⟨w, m, (Increment.preserves_read _ _ _ _ _ _ inc y).trans localRead,
    (congrFun (Image.read?_increment inc m) w).trans held⟩

/-- Each computed argument image is read from its actual call operand. -/
private theorem eval_arguments {args : List (Arg .impure)} {is : List Image}
    (reads : Reads s get) (step : arguments get args = some is) :
    ∃ vs, EvalArgs (model p) s args vs ∧
      List.Forall₂ (fun v i => ∃ n, Image.read? n s v = some i) vs is := by
  induction args generalizing is with
  | nil => cases step; exact ⟨[], .nil, .nil⟩
  | cons a args ih =>
    cases a <;> try contradiction
    rename_i x
    obtain ⟨i, found, tail⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨js, rest, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨v, n, bound, held⟩ := reads x i found
    obtain ⟨vs, args, related⟩ := ih rest
    exact ⟨v :: vs, .cons (.fvar bound) args, .cons ⟨n, held⟩ related⟩

/-- Enter the actual tail call. The result is returned in the caller's frame
even if the callee changed the heap. -/
private theorem tail_exec {f : Name} {args : Array (Arg .impure)} {k : Code .impure}
    {d : LetDecl .impure} (matchCall : d.value = .fap f args)
    (reads : Reads s get) (step : tail? get f args d.fvarId k = some exit)
    (ok : Returns p expected exit) :
    ∃ r t m, Exec (model p) .empty s (.let d k) (.returned r t) ∧
      Image.read? m t r = some expected := by
  unfold tail? at step
  split at step <;> try contradiction
  rename_i y
  split at step <;> try contradiction
  rename_i eq
  obtain ⟨is, found, rfl⟩ := Option.map_eq_some_iff.mp step
  obtain ⟨vs, eval, read⟩ := eval_arguments (p := p) reads found
  obtain ⟨t, r, m, call, held⟩ := (returns_invoke ..).mp ok s vs read
  have load : EvalLet (model p) s d.type d.value t r := by
    rw [matchCall]
    exact .fullApply eval call
  refine ⟨r, t.write d.fvarId r, m, .letStep load (.return ?_), ?_⟩
  · change (t.write d.fvarId r).read y = some r
    simp [State.read, State.write, eq]
  · rw [Image.read?_heap_eq (s := t) (t := t.write d.fvarId r) rfl, held]

/-- A successful pass through the syntax and a run of its final call give a run
of the original body. Projections, tags and retains are justified by readback. -/
private theorem walk_exec {fuel : Nat} {code : Code .impure} (reads : Reads s get)
    (computed : walk get fuel code = some exit) (ok : Returns p expected exit) :
    ∃ r t m, Exec (model p) .empty s code (.returned r t) ∧
      Image.read? m t r = some expected := by
  induction fuel generalizing s get code with
  | zero => cases computed
  | succ fuel ih =>
    rw [walk.eq_def] at computed
    split at computed <;> try contradiction
    all_goals rename_i fuelEq; cases fuelEq
    · rename_i x
      obtain ⟨i, found, rfl⟩ := Option.map_eq_some_iff.mp computed
      obtain ⟨v, n, localRead, read⟩ := reads x i found
      change i = expected at ok
      subst i
      exact ⟨v, s, n, .return localRead, read⟩
    · rename_i c
      obtain ⟨i, found, step⟩ := Option.bind_eq_some_iff.mp computed
      split at step <;> try contradiction
      rename_i small
      obtain ⟨body, selected, walkBody⟩ := Option.bind_eq_some_iff.mp step
      obtain ⟨v, n, localRead, read⟩ := reads c.discr i found
      obtain ⟨r, t, m, run, holds⟩ := ih reads walkBody
      exact ⟨r, t, m, .cases localRead (read_tag read small) selected run, holds⟩
    · rename_i x count check persistent next
      obtain ⟨i, found, step⟩ := Option.bind_eq_some_iff.mp computed
      split at step <;> try contradiction
      rename_i guard
      obtain ⟨v, n, localRead, read⟩ := reads x i found
      have guarded : check = true ∨ persistent = true ∨ ∃ tag fields, i = .ctor tag fields := by
        cases i <;> simp [heapCell] at guard ⊢
        exact guard
      obtain ⟨t, inc⟩ := Image.increment_exists read guarded count
      obtain ⟨r, u, m, run, holds⟩ := ih (reads.inc inc) step
      exact ⟨r, u, m, .increment localRead inc run, holds⟩
    · rename_i d next
      split at computed
      · rename_i index arg projection
        obtain ⟨i, found, step⟩ := Option.bind_eq_some_iff.mp computed
        cases i with
        | tagged => contradiction
        | ctor tag fields =>
          obtain ⟨child, field, follow⟩ := Option.bind_eq_some_iff.mp step
          obtain ⟨v, depth, localRead, read⟩ := reads arg _ found
          cases depth with
          | zero => cases read
          | succ n =>
            obtain ⟨a, header, fs, value, rfl, obj, member, held⟩ := Image.read?_field read field
            have load : EvalLet (model p) s d.type d.value s value := by
              rw [projection]
              exact .objectProjection localRead (ObjectProjection.constructor obj rfl member)
            obtain ⟨r, t, m, run, holds⟩ := ih (reads.write (x := d.fvarId) held) follow
            exact ⟨r, t, m, .letStep load run, holds⟩
      · rename_i f args matchCall
        exact tail_exec matchCall reads computed ok
      · contradiction

/-- Recover a complete source execution from an actual layout and binding.
Erased parameters can be included in `images` alongside the data arguments. -/
theorem exec_step {program : CompCert.V318.Concrete.CheckedProgram}
    {params : List (Param .impure)} {images : List Image} {depth fuel : Nat}
    {state entry : State} {args : List Value} {code : Code .impure}
    {B : Type} {encoding : Encoding B} {b : B}
    (fit : ∀ child ∈ images, child.Buildable depth)
    (step : step? fuel params images code = some exit)
    (ok : Returns p (encoding.image b) exit)
    (layout : EndToEnd.InitialLayout program (images.map Image.tree) state args)
    (bound : bindParams (model p) params args (Model.enter state) = some entry) :
    ∃ r t, Exec (model p) .empty entry code (.returned r t) ∧
      (Represent.image encoding).holds (Model.leave state t) b r := by
  have reads : Reads entry (fun x => do images[← parameterSlot x params]?) := by
    intro x i found
    obtain ⟨k, slot, field⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨v, localRead, read⟩ := Image.read_bound fit slot field layout bound
    exact ⟨v, _, localRead, read⟩
  obtain ⟨r, t, n, run, held⟩ := walk_exec reads step ok
  exact ⟨r, t, run, n, (congrFun
    (Image.read?_heap_eq (s := t) (t := Model.leave state t) rfl n) r).trans held⟩

/-- Read one argument of a recursive invocation at its bound slot. -/
private theorem slot_read {vs : List Value} {is : List Image} {k : Nat}
    (all : List.Forall₂ (fun v j => ∃ n, Image.read? n s v = some j) vs is)
    (hit : is[k]? = some i) : ∃ v n, vs[k]? = some v ∧ Image.read? n s v = some i := by
  induction all generalizing k with
  | nil => simp at hit
  | cons head _ ih =>
    cases k with
    | zero => cases hit; obtain ⟨n, read⟩ := head; exact ⟨_, n, rfl, read⟩
    | succ k => exact ih (k := k) hit

/-- Recursive calls may change any number of arguments. A single step must
return the specified image or preserve it while decreasing the source rank. -/
theorem recursiveArgs {A : Type} {members : List (Decl .impure)}
    {d : Decl .impure} {code : Code .impure} (member : d ∈ members)
    (body : d.value = .code code) (fuel : Nat) (input : A → List Image) (output : A → Image)
    (rank : A → Nat) (arity : ∀ a, d.params.toList.length = (input a).length)
    (step : ∀ a, step? fuel d.params.toList (input a) code = some (.done (output a)) ∨
      ∃ b, rank b < rank a ∧ output b = output a ∧
        step? fuel d.params.toList (input a) code = some (.invoke d.name (input b))) (a : A) :
    Returns (p.closeCalls members) (output a) (.invoke d.name (input a)) := by
  induction a using (measure rank).wf.induction with
  | h a ih =>
    have finish : ∃ e, step? fuel d.params.toList (input a) code = some e ∧
        Returns (p.closeCalls members) (output a) e := by
      rcases step a with done | ⟨b, smaller, same, again⟩
      · exact ⟨_, done, rfl⟩
      · refine ⟨_, again, ?_⟩
        rw [← same]
        exact ih b smaller
    obtain ⟨e, computed, ok⟩ := finish
    rw [returns_invoke]
    intro state vs held
    obtain ⟨entry, bound⟩ := CompCert.V318.Concrete.Runtime.bindParams_exists_of_length_eq
      (rt := model (p.withPartialApply (GlobalInfo.ofDecls members)))
      (sourceState := Model.enter state)
      ((arity a).trans held.length_eq.symm)
    have reads : Reads entry (fun x => do (input a)[← parameterSlot x d.params.toList]?) := by
      intro x i found
      obtain ⟨k, slot, selected⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨v, n, hit, read⟩ := slot_read held selected
      obtain ⟨heap, localRead⟩ := binding bound x
      rw [slot] at localRead
      exact ⟨v, n, localRead.trans hit,
        (congrFun (Image.read?_heap_eq (s := state) (t := entry) heap n) v).trans read⟩
    obtain ⟨r, t, m, run, result⟩ := walk_exec reads computed ok
    refine ⟨Model.leave state t, r, m, ?_,
      (congrFun (Image.read?_heap_eq (s := t) (t := Model.leave state t) rfl m) r).trans result⟩
    refine Source.closedCall_body (rt := model (p.withPartialApply (GlobalInfo.ofDecls members)))
      (prim := p.call) (enter := Model.enter) (leave := Model.leave) member body ?_ run
    exact bound

/-- Unbounded unary recursion through projected fields. The declarations and
body equation come from the certified module. Each pass either returns the
source image or makes the same call on a smaller input with the same result. -/
theorem recursive {A : Type} {members : List (Decl .impure)}
    {d : Decl .impure} {code : Code .impure} (member : d ∈ members)
    (body : d.value = .code code) (unary : d.params.toList.length = 1)
    (fuel : Nat) (input output : A → Image) (rank : A → Nat)
    (step : ∀ a, step? fuel d.params.toList [input a] code = some (.done (output a)) ∨
      ∃ b, rank b < rank a ∧ output b = output a ∧
        step? fuel d.params.toList [input a] code = some (.call d.name (input b))) (a : A) :
    Returns (p.closeCalls members) (output a) (.call d.name (input a)) := by
  exact recursiveArgs member body fuel (fun x => [input x]) output rank (fun _ => unary) step a

end CertiLean.Source.Claim.Traversal
