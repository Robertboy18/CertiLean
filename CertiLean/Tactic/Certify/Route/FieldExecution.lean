/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.FieldLayout
import all CertiLean.EndToEnd.Claim.Retained.Traversal
import all CertiLean.EndToEnd.Claim.Retained.Binding
import all CertiLean.EndToEnd.Claim.Constructor
import CertiLean.Simulation.Concrete.SelfTail.Let

/-! # Execute the field projections before constructing a result

The prefix may test tags and project stored objects even when other
fields are unboxed. Before any allocation or retain we restrict the
locals to full object images. This prevents the traversal from returning
a partial record or projecting any of its scalar slots as an object.
-/

@[expose] public section
namespace CertiLean.Source.Claim.FieldLayout
open Lean Lean.Compiler.LCNF CertiLean.Runtime

attribute [local instance high] EmitC.Utf8.Name.bytesDecEq

private def View.image? : View → Option Image
  | .full i => some i
  | _ => none

private def View.tag? : View → Option Nat
  | .full i => some (Traversal.tag i)
  | .record c _ => some c.cidx
  | .hidden => none

private def View.field? (j : Nat) : View → Option Image
  | .full (.ctor _ fields) | .record _ fields => fields[j]?
  | _ => none

variable {p : Primitives} {s : State} {v : Value} {x : View} {i : Image}

private theorem Ready.tag {n : Nat} (ready : Ready s v x) (found : x.tag? = some n)
    (small : n < 2 ^ 32) : (model p).tag v s = some n := by
  cases x with
  | hidden => contradiction
  | full i =>
    cases found
    obtain ⟨_, read⟩ := ready
    exact Traversal.read_tag read.read small
  | record c fields =>
    cases found
    obtain ⟨a, vs, rfl, cell, _⟩ := ready
    refine Value.readTag?_of_caseTag? ?_ (fun _ => small)
    exact congrArg (Option.map (·.header.tag)) cell

private theorem Ready.field {j : Nat} (ready : Ready s v x) (slot : x.field? j = some i) :
    ∃ w, ObjectProjection j v s s w ∧ Ready s w (.full i) := by
  cases x with
  | hidden => contradiction
  | full a =>
    cases a with
    | tagged => contradiction
    | ctor tag fields =>
      obtain ⟨n, read⟩ := ready
      cases n with
      | zero => cases read.read
      | succ n =>
        obtain ⟨w, step, held⟩ := read.field slot
        exact ⟨w, step, n, held⟩
  | record c fields =>
    obtain ⟨a, vs, rfl, cell, _, reads⟩ := ready
    obtain ⟨w, n, hit, held⟩ := reads j i slot
    exact ⟨w, .constructor cell rfl hit, n, held⟩

private abbrev Locals := FVarId → Option View

private def Reads (s : State) (locals : Locals) : Prop :=
  ∀ x i, locals x = some i → ∃ v, s.read x = some v ∧ Ready s v i

private def put (locals : Locals) (x : FVarId) (i : Image) (y : FVarId) :=
  if y.name = x.name then some (.full i) else locals y

variable {locals : FVarId → Option View}

private theorem Reads.write {id : FVarId} (reads : Reads s locals) (ready : Ready s v (.full i)) :
    Reads (s.write id v) (put locals id i) := by
  intro y j h
  unfold put at h
  split at h
  · rename_i eq
    cases h
    exact ⟨v, by simp [State.read, State.write, eq], ready.locals rfl rfl⟩
  · rename_i ne
    obtain ⟨w, bound, held⟩ := reads y j h
    exact ⟨w, by simpa [State.read, State.write, ne] using bound, held.locals rfl rfl⟩

private def complete (locals : Locals) (x : FVarId) := (locals x).bind View.image?

private theorem Reads.complete (reads : Reads s locals) :
    Traversal.Reads true s (FieldLayout.complete locals) := by
  intro x i hit
  obtain ⟨v, found, eq⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨w, bound, ready⟩ := reads x v found
  cases v <;> try contradiction
  cases eq
  obtain ⟨n, held⟩ := ready
  exact ⟨w, n, bound, held⟩

private def finish (locals : Locals) (fuel : Nat) (code : Code .impure) : Option Image := do
  let .done i ← Traversal.walk true (complete locals) fuel code | none
  return i

private theorem finish_exec {fuel : Nat} {code : Code .impure} (reads : Reads s locals)
    (computed : finish locals fuel code = some i) :
    ∃ r t n, Exec (model p) .empty s code (.returned r t) ∧ Image.read? n t r = some i := by
  obtain ⟨exit, step, out⟩ := Option.bind_eq_some_iff.mp computed
  cases exit <;> try contradiction
  cases out
  exact Traversal.walk_exec reads.complete step rfl

private def select (locals : Locals) : Nat → Code .impure → Option Image
  | 0, _ => none
  | fuel + 1, .cases c => do
    let tag ← (← locals c.discr).tag?
    if tag < 2 ^ 32 then
      select locals fuel (← selectAlt? tag c.alts.toList)
    else none
  | fuel + 1, .let d next =>
    match d.value with
    | .oproj j x => do
      let i ← (← locals x).field? j
      select (put locals d.fvarId i) fuel next
    | _ => finish locals (fuel + 1) (.let d next)
  | fuel + 1, code => finish locals (fuel + 1) code

private theorem select_exec {fuel : Nat} {code : Code .impure} (reads : Reads s locals)
    (computed : select locals fuel code = some i) :
    ∃ r t n, Exec (model p) .empty s code (.returned r t) ∧ Image.read? n t r = some i := by
  induction fuel generalizing s locals code with
  | zero => cases computed
  | succ fuel ih =>
    rw [select.eq_def] at computed
    split at computed <;> try contradiction
    all_goals try exact finish_exec reads computed
    all_goals rename_i fuelEq; cases fuelEq
    · rename_i c
      obtain ⟨x, found, step⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨n, tag, branch⟩ := Option.bind_eq_some_iff.mp step
      split at branch <;> try contradiction
      rename_i small
      obtain ⟨body, selected, rest⟩ := Option.bind_eq_some_iff.mp branch
      obtain ⟨v, bound, held⟩ := reads c.discr x found
      obtain ⟨r, t, m, run, seen⟩ := ih reads rest
      exact ⟨r, t, m, .cases bound (held.tag tag small) selected run, seen⟩
    · rename_i d next
      split at computed
      · rename_i j x projection
        obtain ⟨a, found, more⟩ := Option.bind_eq_some_iff.mp computed
        obtain ⟨child, slot, rest⟩ := Option.bind_eq_some_iff.mp more
        obtain ⟨v, bound, held⟩ := reads x a found
        obtain ⟨w, step, read⟩ := held.field slot
        have load : EvalLet (model p) s d.type d.value s w := by
          rw [projection]
          exact .objectProjection bound step
        obtain ⟨r, t, m, run, seen⟩ := ih (reads.write (id := d.fvarId) read) rest
        exact ⟨r, t, m, .letStep load run, seen⟩
      · exact finish_exec reads computed

private def parametersAt (ps : List (Param .impure)) (xs : List View) (id : FVarId) : Option View :=
  do xs[← parameterSlot id ps]?

private theorem slot_read {vs : List Value} {xs : List View} {k : Nat}
    (all : List.Forall₂ (Ready s) vs xs) (hit : xs[k]? = some x) :
    ∃ v, vs[k]? = some v ∧ Ready s v x := by
  induction all generalizing k with
  | nil => simp at hit
  | cons head _ ih =>
    cases k with
    | zero => cases hit; exact ⟨_, rfl, head⟩
    | succ k => exact ih (k := k) hit

private theorem reads_bound {ps : List (Param .impure)} {vs : List Value} {xs : List View}
    {entry : State}
    (read : ∀ (j : Nat) x, xs[j]? = some x → ∃ v, vs[j]? = some v ∧ Ready s v x)
    (bound : bindParams (model p) ps vs (Model.enter s) = some entry) :
    Reads entry (parametersAt ps xs) := by
  intro id x hit
  obtain ⟨j, pos, field⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨v, found, ready⟩ := read j x field
  obtain ⟨heap, localRead⟩ := binding bound id
  rw [pos] at localRead
  have front : entry.next = s.next :=
    (State.heap_next_of_bindParams (state := Model.enter s) bound).2
  exact ⟨v, localRead.trans found, ready.locals heap front⟩

/-- Check a worker's exact argument mapping, including erased arguments.
Such an argument receives no image and cannot be projected. -/
@[no_expose] def forwarded (fuel : Nat) (members : List (Decl .impure))
    (ps : List (Param .impure)) (xs : List View) : Code .impure → Option Image
  | .let d (.return x) => do
    let .fap f args := d.value | none
    if x.name = d.fvarId.name then
      let helper ← members.find? (fun h => h.name == f)
      let .code body := helper.value | none
      if helper.params.toList.length = args.toList.length then
        let passed ← operandValuesWith (some .hidden) ps xs args.toList
        select (parametersAt helper.params.toList passed) fuel body
      else none
    else none
  | _ => none

/-- Check the entry body directly. -/
@[no_expose] def direct (fuel : Nat) (ps : List (Param .impure)) (xs : List View) :=
  select (parametersAt ps xs) fuel

/-- Evidence for a direct entry or a closed worker reached at the entry. -/
inductive Checked : Primitives → List (Param .impure) → List View → Code .impure → Image → Prop
  | here {p ps xs code i} (fuel : Nat) (step : direct fuel ps xs code = some i) :
      Checked p ps xs code i
  | call {base members ps xs code i} (fuel : Nat)
      (step : forwarded fuel members ps xs code = some i) :
      Checked (Primitives.closeCalls members base) ps xs code i

private theorem forwarded_exec {base : Primitives} {members : List (Decl .impure)}
    {ps : List (Param .impure)} {vs : List Value} {xs : List View} {fuel : Nat}
    {code : Code .impure} {entry : State}
    (computed : forwarded fuel members ps xs code = some i)
    (all : List.Forall₂ (Ready s) vs xs)
    (bound : bindParams (model (base.closeCalls members)) ps vs (Model.enter s) = some entry) :
    ∃ r t n, Exec (model (base.closeCalls members)) .empty entry code (.returned r t) ∧
      Image.read? n t r = some i := by
  unfold forwarded at computed
  split at computed <;> try contradiction
  rename_i d x
  split at computed <;> try contradiction
  rename_i f args target
  split at computed <;> try contradiction
  rename_i same
  have eq : x = d.fvarId := congrArg FVarId.mk same
  subst x
  obtain ⟨helper, found, rest⟩ := Option.bind_eq_some_iff.mp computed
  have member := List.mem_of_find?_eq_some found
  have test := List.find?_some found
  have name : helper.name = f := eq_of_beq test
  rw [← name] at target
  split at rest <;> try contradiction
  rename_i body callee
  split at rest <;> try contradiction
  rename_i arity
  obtain ⟨passed, sent, last⟩ := Option.bind_eq_some_iff.mp rest
  let p := base.closeCalls members
  obtain ⟨ws, eval, _, read⟩ := operands_read (s := Model.enter s)
    (p := p) (R := fun x v => Ready s v x) bound (cur := entry) (fun _ => rfl)
    (fun _ _ hit => slot_read all hit) (by intro x eq; cases eq; trivial) sent
  obtain ⟨frame, bound'⟩ := CompCert.V318.Concrete.Runtime.bindParams_exists_of_length_eq
    (rt := model p) (sourceState := Model.enter entry) (arity.trans eval.length_eq.symm)
  have preserved : entry.heap = s.heap ∧ entry.next = s.next :=
    State.heap_next_of_bindParams (state := Model.enter s) bound
  have holds : Reads frame (parametersAt helper.params.toList passed) := by
    refine reads_bound ?_ bound'
    intro j x hit
    obtain ⟨w, h, ready⟩ := read j x hit
    exact ⟨w, h, ready.locals preserved.1 preserved.2⟩
  obtain ⟨r, t, n, run, seen⟩ := select_exec (p := p) holds last
  have step : EvalLet (model p) entry d.type d.value (Model.leave entry t) r := by
    rw [target]
    refine .fullApply eval ?_
    let rt := model (base.withPartialApply (GlobalInfo.ofDecls members))
    let c := closedCall (rt := rt) members base.call Model.enter Model.leave
    have lifted : bindParams (withCall rt c) helper.params.toList ws (Model.enter entry) =
        some frame := bound'
    exact closedCall_body (rt := model (base.withPartialApply (GlobalInfo.ofDecls members)))
      (prim := base.call) (enter := Model.enter) (leave := Model.leave) member callee
      ((bindParams_withCall c _ _ _).symm.trans lifted) run
  refine ⟨r, (Model.leave entry t).write d.fvarId r, n,
    .letStep step (.return (Model.read_write_same ..)), ?_⟩
  exact (congrFun (Image.read?_heap_eq (s := t)
    (t := (Model.leave entry t).write d.fvarId r) rfl n) r).trans seen

/-- Execute the checked entry in a frame containing the actual argument views. -/
theorem Checked.exec {ps : List (Param .impure)} {vs : List Value} {xs : List View}
    {code : Code .impure} {entry : State} (checked : Checked p ps xs code i)
    (all : List.Forall₂ (Ready s) vs xs)
    (bound : bindParams (model p) ps vs (Model.enter s) = some entry) :
    ∃ r t n, Exec (model p) .empty entry code (.returned r t) ∧ Image.read? n t r = some i := by
  cases checked with
  | here fuel step =>
    exact select_exec (reads_bound (fun _ _ hit => slot_read all hit) bound) step
  | call fuel step => exact forwarded_exec step all bound

end CertiLean.Source.Claim.FieldLayout
