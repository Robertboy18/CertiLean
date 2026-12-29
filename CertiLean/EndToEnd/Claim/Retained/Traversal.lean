/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Claim.Retained.Binding
public import CertiLean.EndToEnd.Claim.Retained.AfterAllocation
import all CertiLean.EndToEnd.Claim.Retained.Binding
import CertiLean.Simulation.Concrete.SelfTail.Let

/-!
# Reading constructor trees through recursive calls

`Traversal.step?` computes one pass through a compiled function body. It follows
constructor alternatives and field projections, checks retains and stops at a
return or a tail call. With stable readback the traversal may also
allocate arbitrarily many objects whose fields are drawn from the local map. Its fuel bounds a single pass through the syntax.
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
  | .erased :: xs => do return .tagged 0 :: (← arguments get xs)
  | .fvar x :: xs => do return (← get x) :: (← arguments get xs)
  | _ => none

/-- Accept a call only if the very next instruction returns the value it binds. -/
private def tail? (get : FVarId → Option Image) (f : Name) (args : Array (Arg .impure))
    (x : FVarId) (next : Code .impure) : Option Exit := do
  let .return y := next | none
  if y.name = x.name then Exit.invoke f <$> arguments get args.toList else none

/-- Recover a constructor image from its evaluated operands. Nullary
constructors have no heap effects. Heap constructors require readbacks
stable across allocations, and no unboxed fields. -/
private def construct? (fresh : Bool) (get : FVarId → Option Image) (c : CtorInfo)
    (args : Array (Arg .impure)) : Option Image := do
  if c.isScalar then
    if args.isEmpty then some (.tagged c.cidx) else none
  else if fresh && c.usize == 0 && c.ssize == 0 then
    return .ctor c.cidx (← arguments get args.toList)
  else none

/-- Follow a single finite path in the emitted body. Case selection uses the same
alternative lookup as `Exec.cases`, including the default alternative. -/
private def walk (fresh : Bool) (get : FVarId → Option Image) : Nat → Code .impure → Option Exit
  | 0, _ => none
  | _ + 1, .return x => Exit.done <$> get x
  | fuel + 1, .cases c => do
    let i ← get c.discr
    if tag i < 2 ^ 32 then
      walk fresh get fuel (← selectAlt? (tag i) c.alts.toList)
    else none
  | fuel + 1, .inc x _ check persistent next => do
    let i ← get x
    if check || persistent || heapCell i then walk fresh get fuel next else none
  | fuel + 1, .let d next =>
    match d.value with
    | .oproj index x => do
      let .ctor _ fields ← get x | none
      walk fresh (put get d.fvarId (← fields[index]?)) fuel next
    | .fap f args => tail? get f args d.fvarId next
    | .ctor c args => do
      let i ← construct? fresh get c args
      walk fresh (put get d.fvarId i) fuel next
    | _ => none
  | _, _ => none

/-- Start from the argument images, respecting the actual parameter binding order. -/
@[no_expose] def stepWith? (fresh : Bool) (fuel : Nat) (params : List (Param .impure)) (images : List Image) :=
  walk fresh (fun x => do images[← parameterSlot x params]?) fuel

/-- An ordinary pass, with no allocation in the result. -/
@[no_expose] def step? := stepWith? false

/-- Readbacks in a call need not have a common depth. -/
def RunsWith (fresh : Bool) (p : Primitives) (expected : Image) (f : Name) (is : List Image) : Prop :=
  ∀ (s : State) vs, List.Forall₂ (fun v i => ∃ n, Ready fresh n s v i) vs is →
    ∃ t r m, p.call f vs s t r ∧ Image.read? m t r = some expected

/-- A returned image must match the source result. A call must actually run
from every state holding the indicated argument and return the required image. -/
def ReturnsWith (fresh : Bool) (p : Primitives) (expected : Image) : Exit → Prop
  | .done i => i = expected
  | .call f i => ∀ (s : State) v n, Ready fresh n s v i →
      ∃ t r m, p.call f [v] s t r ∧ Image.read? m t r = some expected
  | .many f is => RunsWith fresh p expected f is

/-- A single call contract for both unary and general tail calls. -/
theorem returnsWith_invoke (fresh : Bool) (p : Primitives) (expected : Image) (f : Name) (is : List Image) :
    ReturnsWith fresh p expected (.invoke f is) ↔ RunsWith fresh p expected f is := by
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

/-- The nonallocating call contract is defined using plain readbacks. -/
def Runs := RunsWith false

/-- The ordinary traversal contract, independent of the allocation frontier. -/
def Returns := ReturnsWith false

/-- The original invocation rule with plain readbacks. -/
theorem returns_invoke (p : Primitives) (expected : Image) (f : Name) (is : List Image) :
    Returns p expected (.invoke f is) ↔ Runs p expected f is :=
  returnsWith_invoke false p expected f is

/-- Each image in the local map is a readback of the corresponding runtime value. -/
private def Reads (fresh : Bool) (s : State) (get : FVarId → Option Image) : Prop :=
  ∀ x i, get x = some i → ∃ v n, s.read x = some v ∧ Ready fresh n s v i

variable {fresh : Bool} {p : Primitives} {s : State} {get : FVarId → Option Image} {x : FVarId}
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
private theorem Reads.write (reads : Reads fresh s get) (read : Ready fresh n s v i) :
    Reads fresh (s.write x v) (put get x i) := by
  intro y j h
  unfold put at h
  split at h
  · rename_i eq
    cases h
    refine ⟨v, n, ?_, ?_⟩
    · simp [State.read, State.write, eq]
    · exact read.locals rfl rfl
  · rename_i ne
    obtain ⟨w, m, localRead, held⟩ := reads y j h
    refine ⟨w, m, ?_, ?_⟩
    · simpa [State.read, State.write, ne] using localRead
    · exact held.locals rfl rfl

/-- Incrementing a reference preserves all local readbacks, including aliases. -/
private theorem Reads.inc {count : Nat} {check persistent : Bool} {t : State}
    (reads : Reads fresh s get) (inc : Increment v count check persistent s t) : Reads fresh t get := by
  intro y j h
  obtain ⟨w, m, localRead, held⟩ := reads y j h
  exact ⟨w, m, (Increment.preserves_read _ _ _ _ _ _ inc y).trans localRead,
    held.inc inc⟩

/-- Each computed argument image is read from its actual call operand. -/
private theorem eval_arguments {args : List (Arg .impure)} {is : List Image}
    (reads : Reads fresh s get) (step : arguments get args = some is) :
    ∃ vs, EvalArgs (model p) s args vs ∧
      List.Forall₂ (fun v i => ∃ n, Ready fresh n s v i) vs is := by
  induction args generalizing is with
  | nil => cases step; exact ⟨[], .nil, .nil⟩
  | cons a args ih =>
    cases a
    case type => contradiction
    case erased =>
      obtain ⟨js, rest, eq⟩ := Option.bind_eq_some_iff.mp step
      cases eq
      obtain ⟨vs, args, related⟩ := ih rest
      have erased : Ready fresh 1 s Value.erased (.tagged 0) := by
        cases fresh
        · rfl
        · exact fun _ _ _ => rfl
      exact ⟨Value.erased :: vs, .cons .erased args, .cons ⟨1, erased⟩ related⟩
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
    (reads : Reads fresh s get) (step : tail? get f args d.fvarId k = some exit)
    (ok : ReturnsWith fresh p expected exit) :
    ∃ r t m, Exec (model p) .empty s (.let d k) (.returned r t) ∧
      Image.read? m t r = some expected := by
  unfold tail? at step
  split at step <;> try contradiction
  rename_i y
  split at step <;> try contradiction
  rename_i eq
  obtain ⟨is, found, rfl⟩ := Option.map_eq_some_iff.mp step
  obtain ⟨vs, eval, read⟩ := eval_arguments (p := p) reads found
  obtain ⟨t, r, m, call, held⟩ := (returnsWith_invoke ..).mp ok s vs read
  have load : EvalLet (model p) s d.type d.value t r := by
    rw [matchCall]
    exact .fullApply eval call
  refine ⟨r, t.write d.fvarId r, m, .letStep load (.return ?_), ?_⟩
  · change (t.write d.fvarId r).read y = some r
    simp [State.read, State.write, eq]
  · rw [Image.read?_heap_eq (s := t) (t := t.write d.fvarId r) rfl, held]

/-- Execute a checked constructor and extend the invariant to arbitrary
following code. Allocation leaves the existing locals in scope. -/
private theorem construct_exec {c : CtorInfo} {args : Array (Arg .impure)}
    {d : LetDecl .impure} (rhs : d.value = .ctor c args)
    (reads : Reads fresh s get) (step : construct? fresh get c args = some i) :
    ∃ t v n, EvalLet (model p) s d.type d.value t v ∧
      Reads fresh t get ∧ Ready fresh n t v i := by
  unfold construct? at step
  split at step
  · rename_i scalar
    split at step <;> try contradiction
    rename_i empty
    have : args = #[] := Array.isEmpty_iff.mp empty
    subst args
    cases step
    refine ⟨s, .tagged c.cidx, 1, ?_, reads, ?_⟩
    · rw [rhs]
      refine .constructor .nil ?_
      change ConstructorAllocation c [] s s (.tagged c.cidx)
      simp [ConstructorAllocation, scalar]
    · cases fresh
      · rfl
      · exact fun _ _ _ => rfl
  · rename_i ns
    split at step <;> try contradiction
    rename_i guard
    simp only [Bool.and_eq_true, beq_iff_eq] at guard
    obtain ⟨⟨rfl, u⟩, z⟩ := guard
    obtain ⟨is, found, e⟩ := Option.bind_eq_some_iff.mp step
    cases e
    obtain ⟨vs, eval, related⟩ := eval_arguments (p := p) reads found
    obtain ⟨load, m, held⟩ := allocate rhs (Bool.eq_false_iff.mpr ns) u z eval related
    refine ⟨_, _, m, load, ?_, held⟩
    intro y j h
    obtain ⟨w, k, localRead, read⟩ := reads y j h
    exact ⟨w, k, localRead, read.allocate _⟩

/-- A successful pass through the syntax and a run of its final call give a run
of the original body. Projections, tags and retains are justified by readback. -/
private theorem walk_exec {fuel : Nat} {code : Code .impure} (reads : Reads fresh s get)
    (computed : walk fresh get fuel code = some exit) (ok : ReturnsWith fresh p expected exit) :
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
      exact ⟨v, s, n, .return localRead, read.read⟩
    · rename_i c
      obtain ⟨i, found, step⟩ := Option.bind_eq_some_iff.mp computed
      split at step <;> try contradiction
      rename_i small
      obtain ⟨body, selected, walkBody⟩ := Option.bind_eq_some_iff.mp step
      obtain ⟨v, n, localRead, read⟩ := reads c.discr i found
      obtain ⟨r, t, m, run, holds⟩ := ih reads walkBody
      exact ⟨r, t, m, .cases localRead (read_tag read.read small) selected run, holds⟩
    · rename_i x count check persistent next
      obtain ⟨i, found, step⟩ := Option.bind_eq_some_iff.mp computed
      split at step <;> try contradiction
      rename_i guard
      obtain ⟨v, n, localRead, read⟩ := reads x i found
      have guarded : check = true ∨ persistent = true ∨ ∃ tag fields, i = .ctor tag fields := by
        cases i <;> simp [heapCell] at guard ⊢
        exact guard
      obtain ⟨t, inc⟩ := Image.increment_exists read.read guarded count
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
          | zero => cases read.read
          | succ n =>
            obtain ⟨value, project, held⟩ := read.field field
            have load : EvalLet (model p) s d.type d.value s value := by
              rw [projection]
              exact .objectProjection localRead project
            obtain ⟨r, t, m, run, holds⟩ := ih (reads.write (x := d.fvarId) held) follow
            exact ⟨r, t, m, .letStep load run, holds⟩
      · rename_i f args matchCall
        exact tail_exec matchCall reads computed ok
      · rename_i c args rhs
        obtain ⟨i, built, follow⟩ := Option.bind_eq_some_iff.mp computed
        obtain ⟨t, v, n, load, kept, read⟩ := construct_exec (p := p) rhs reads built
        obtain ⟨r, u, m, run, held⟩ := ih (kept.write (x := d.fvarId) read) follow
        exact ⟨r, u, m, .letStep load run, held⟩
      · contradiction

/-- Recover a complete source execution from an actual layout and binding.
Erased parameters can be included in `images` alongside the data arguments. -/
theorem exec_stepWith {program : CompCert.V318.Concrete.CheckedProgram}
    {params : List (Param .impure)} {images : List Image} {depth fuel : Nat}
    {state entry : State} {args : List Value} {code : Code .impure}
    {B : Type} {encoding : Encoding B} {b : B}
    (fit : ∀ child ∈ images, child.Buildable depth)
    (step : stepWith? fresh fuel params images code = some exit)
    (ok : ReturnsWith fresh p (encoding.image b) exit)
    (layout : EndToEnd.InitialLayout program (images.map Image.tree) state args)
    (bound : bindParams (model p) params args (Model.enter state) = some entry) :
    ∃ r t, Exec (model p) .empty entry code (.returned r t) ∧
      (Represent.image encoding).holds (Model.leave state t) b r := by
  have reads : Reads fresh entry (fun x => do images[← parameterSlot x params]?) := by
    intro x i found
    obtain ⟨k, slot, field⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨v, localRead, read⟩ := ready_bound (fresh := fresh) fit slot field layout bound
    exact ⟨v, _, localRead, read⟩
  obtain ⟨r, t, n, run, held⟩ := walk_exec reads step ok
  exact ⟨r, t, run, n, (congrFun
    (Image.read?_heap_eq (s := t) (t := Model.leave state t) rfl n) r).trans held⟩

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
      (Represent.image encoding).holds (Model.leave state t) b r :=
  exec_stepWith (fresh := false) fit step ok layout bound

/-- Read one argument of a recursive invocation at its bound slot. -/
private theorem slot_read {vs : List Value} {is : List Image} {k : Nat}
    (all : List.Forall₂ (fun v j => ∃ n, Ready fresh n s v j) vs is)
    (hit : is[k]? = some i) : ∃ v n, vs[k]? = some v ∧ Ready fresh n s v i := by
  induction all generalizing k with
  | nil => simp at hit
  | cons head _ ih =>
    cases k with
    | zero => cases hit; obtain ⟨n, read⟩ := head; exact ⟨_, n, rfl, read⟩
    | succ k => exact ih (k := k) hit

/-- Recursive calls may change any number of arguments. A single step must
return the specified image or preserve it while decreasing the source rank. -/
theorem recursiveWith (fresh : Bool) {A : Type} {members : List (Decl .impure)}
    {d : Decl .impure} {code : Code .impure} (member : d ∈ members)
    (body : d.value = .code code) (fuel : Nat) (input : A → List Image) (output : A → Image)
    (rank : A → Nat) (arity : ∀ a, d.params.toList.length = (input a).length)
    (step : ∀ a, stepWith? fresh fuel d.params.toList (input a) code = some (.done (output a)) ∨
      ∃ b, rank b < rank a ∧ output b = output a ∧
        stepWith? fresh fuel d.params.toList (input a) code = some (.invoke d.name (input b))) (a : A) :
    ReturnsWith fresh (p.closeCalls members) (output a) (.invoke d.name (input a)) := by
  induction a using (measure rank).wf.induction with
  | h a ih =>
    have finish : ∃ e, stepWith? fresh fuel d.params.toList (input a) code = some e ∧
        ReturnsWith fresh (p.closeCalls members) (output a) e := by
      rcases step a with done | ⟨b, smaller, same, again⟩
      · exact ⟨_, done, rfl⟩
      · refine ⟨_, again, ?_⟩
        rw [← same]
        exact ih b smaller
    obtain ⟨e, computed, ok⟩ := finish
    rw [returnsWith_invoke]
    intro state vs held
    obtain ⟨entry, bound⟩ := CompCert.V318.Concrete.Runtime.bindParams_exists_of_length_eq
      (rt := model (p.withPartialApply (GlobalInfo.ofDecls members)))
      (sourceState := Model.enter state)
      ((arity a).trans held.length_eq.symm)
    have reads : Reads fresh entry (fun x => do (input a)[← parameterSlot x d.params.toList]?) := by
      intro x i found
      obtain ⟨k, slot, selected⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨v, n, hit, read⟩ := slot_read held selected
      obtain ⟨heap, localRead⟩ := binding bound x
      rw [slot] at localRead
      have front : entry.next = state.next :=
        (State.heap_next_of_bindParams (state := Model.enter state) bound).2
      exact ⟨v, n, localRead.trans hit, read.locals heap front⟩
    obtain ⟨r, t, m, run, result⟩ := walk_exec reads computed ok
    refine ⟨Model.leave state t, r, m, ?_,
      (congrFun (Image.read?_heap_eq (s := t) (t := Model.leave state t) rfl m) r).trans result⟩
    refine Source.closedCall_body (rt := model (p.withPartialApply (GlobalInfo.ofDecls members)))
      (prim := p.call) (enter := Model.enter) (leave := Model.leave) member body ?_ run
    exact bound

/-- Recursive calls may change any number of arguments. A single step must
return the specified image or preserve it while decreasing the source rank. -/
theorem recursiveArgs {A : Type} {members : List (Decl .impure)}
    {d : Decl .impure} {code : Code .impure} (member : d ∈ members)
    (body : d.value = .code code) (fuel : Nat) (input : A → List Image) (output : A → Image)
    (rank : A → Nat) (arity : ∀ a, d.params.toList.length = (input a).length)
    (step : ∀ a, step? fuel d.params.toList (input a) code = some (.done (output a)) ∨
      ∃ b, rank b < rank a ∧ output b = output a ∧
        step? fuel d.params.toList (input a) code = some (.invoke d.name (input b))) (a : A) :
    Returns (p.closeCalls members) (output a) (.invoke d.name (input a)) :=
  recursiveWith false member body fuel input output rank arity step a

/-- A checked nonrecursive worker is a one-step instance of the recursive
call rule. The arguments can include projections and erased positions.
A wrapper proof must separately verify its actual full application. -/
theorem worker {members : List (Decl .impure)} {d : Decl .impure} {code : Code .impure}
    (member : d ∈ members) (body : d.value = .code code)
    (fuel : Nat) (images : List Image) (result : Image)
    (arity : d.params.toList.length = images.length)
    (step : stepWith? true fuel d.params.toList images code = some (.done result)) :
    ReturnsWith true (p.closeCalls members) result (.invoke d.name images) :=
  recursiveWith true member body fuel (fun _ : Unit => images)
    (fun _ => result) (fun _ => 0) (fun _ => arity) (fun _ => .inl step) ()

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
