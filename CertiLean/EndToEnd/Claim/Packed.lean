/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

import all CertiLean.EndToEnd.Claim.Constructor
import all CertiLean.EndToEnd.Claim.Focus
import all CertiLean.EndToEnd.Claim.Retained.Layout
import all CertiLean.EndToEnd.Claim.Retained.Binding
import all CertiLean.EndToEnd.Claim.Retained.Body
public import CertiLean.EndToEnd.Claim.Focus

/-! # Packing a projected field into a fresh constructor

A getter can read through a mixed object, retain the selected field and then
return it inside a result constructor. Only the leaf must have a complete
image. The leaf must still be readable after allocating the wrapper.
-/

@[expose] public section
namespace CertiLean.Source.Claim.Focus
open Lean Lean.Compiler.LCNF CertiLean.Runtime
attribute [local instance high] EmitC.Utf8.Name.bytesDecEq

/-- A path starting in an argument must survive all later allocations. -/
private def Stable (s : State) (i : Image) (ks : List Nat) (v : Value) : Prop :=
  ∀ t, Keeps s t → Observes t i ks v

/-- Read one field. Truncating the heap at its frontier shows the parent
already exists below that frontier, so all extensions select the same word. -/
private theorem step_stable {s : State} {i : Image} {k : Nat} {ks : List Nat} {v : Value}
    (see : Stable s i (k :: ks) v) :
    ∃ w, ObjectProjection k v s s w ∧ Stable s i ks w := by
  let cut : State := {s with heap := fun a => if a < s.next then s.heap a else none}
  obtain ⟨w, step, _⟩ := see cut ⟨Nat.le_refl _, fun a h => ite_eq_left h⟩
  cases step with
  | constructor found payload field =>
    rename_i o xs a us bs
    change (if a < s.next then s.heap a else none) = some o at found
    split at found <;> try contradiction
    rename_i lt
    refine ⟨w, .constructor found payload field, ?_⟩
    intro t keep
    obtain ⟨z, proj, rest⟩ := see t keep
    cases proj with
    | constructor loaded kind atSlot =>
      rw [keep.2 _ lt, found] at loaded
      cases loaded
      rw [payload] at kind
      cases kind
      rw [field] at atSlot
      cases atSlot
      exact rest

/-- Read along the path, then retain the leaf as needed and wrap it once. -/
@[no_expose] def pack (i : Image) (live : FVarId → Bool) (ks : List Nat) :
    Code .impure → Option Image
  | .inc x _ check persistent tail => do
    guard (ks.isEmpty && live x)
    let _ ← retain? check persistent i
    pack i live ks tail
  | .let d tail => do
    match ks with
    | k :: rest =>
      let .oproj n x := d.value | none
      guard (live x && n == k)
      pack i (fun y => y.name == d.fvarId.name) rest tail
    | [] =>
      let .return x := tail | none
      let .ctor c xs _ := d.value | none
      let [.fvar y] := xs.toList | none
      guard (x.name == d.fvarId.name && live y && !c.isScalar && c.usize == 0 && c.ssize == 0)
      return .ctor c.cidx [i]
  | _ => none

/-- Once we reach the leaf only its immediate read and its read after
one allocation matter. This weaker invariant survives reference updates. -/
private def Ready (s : State) (i : Image) (ks : List Nat) (v : Value) : Prop :=
  match ks with
  | [] => Observes s i [] v ∧ ∀ o, Observes (s.allocate o).1 i [] v
  | _ :: _ => Stable s i ks v

private theorem Stable.ready {s : State} {i : Image} {ks : List Nat} {v : Value}
    (h : Stable s i ks v) : Ready s i ks v := by
  cases ks with
  | nil => exact ⟨h s ⟨Nat.le_refl _, fun _ _ => rfl⟩, fun o => h _ (keeps_allocate s o)⟩
  | cons => exact h

/-- Every load selects a real field. Retains are executed under the
same reference checks as the compiled code before allocating the result. -/
private theorem pack_exec {p : Primitives} {state entry : State} {i : Image}
    {B : Type} {encoding : Encoding B} {b : B} {live : FVarId → Bool} {ks : List Nat}
    {code : Code .impure} {v : Value}
    (reads : ∀ x, live x = true → entry.read x = some v)
    (ready : Ready entry i ks v)
    (computed : pack i live ks code = some (encoding.image b)) :
    ∃ result bodyState,
      Exec (model p) .empty entry code (.returned result bodyState) ∧
      (Represent.image encoding).holds (Model.leave state bodyState) b result := by
  cases code with
  | inc x count check persistent tail =>
    cases ks <;> try contradiction
    unfold pack at computed
    by_cases h : live x = true
    · simp only [List.isEmpty_nil, Bool.true_and, h, guard, pure, bind, Option.bind] at computed
      obtain ⟨j, test, rest⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨rfl, guard⟩ := retain_ok test
      obtain ⟨⟨n, now⟩, fresh⟩ := ready
      obtain ⟨t, inc⟩ := Image.increment_exists now guard count
      obtain ⟨r, u, run, held⟩ := pack_exec (entry := t) (v := v) (state := state) (p := p)
        (fun y hit => (Increment.preserves_read _ _ _ _ _ _ inc y).trans (reads y hit))
        (by
          refine ⟨⟨n, ?_⟩, ?_⟩
          · rw [Image.read?_increment inc n, now]
          · intro o
            obtain ⟨k, after⟩ := fresh o
            exact ⟨k, (congrFun (read_after_alloc inc o k) v).trans after⟩) rest
      exact ⟨r, u, .increment (reads x h) inc run, held⟩
    · simp [h, guard] at computed; contradiction
  | «let» d tail =>
    cases ks with
    | cons k ks =>
      simp only [pack] at computed
      split at computed <;> try contradiction
      rename_i n x eq
      by_cases h : (live x && n == k) = true
      · obtain ⟨liveX, rfl⟩ := (Bool.and_eq_true_iff.mp h).imp_right eq_of_beq
        obtain ⟨w, step, obs⟩ := step_stable ready
        have load : EvalLet (model p) entry d.type d.value entry w := by
          rw [eq]
          exact .objectProjection (reads x liveX) step
        simp only [liveX, beq_self_eq_true, Bool.and_self, guard, pure, bind, Option.bind] at computed
        obtain ⟨out, last, run, rep⟩ := pack_exec (entry := entry.write d.fvarId w) (state := state)
          (p := p) (code := tail) (live := fun y => y.name == d.fvarId.name) (v := w) (by
            intro y hit
            have same : y = d.fvarId := congrArg FVarId.mk (eq_of_beq hit)
            subst y
            exact Model.read_write_same ..) (Stable.ready (fun t keep => obs t keep)) computed
        exact ⟨out, last, .letStep load run, rep⟩
      · simp [h, guard] at computed; contradiction
    | nil =>
      simp only [pack] at computed
      split at computed <;> try contradiction
      rename_i x
      split at computed <;> try contradiction
      rename_i c xs _ rhs
      split at computed <;> try contradiction
      rename_i y operands
      simp [guard] at computed
      split at computed <;> try contradiction
      rename_i good
      obtain ⟨⟨⟨⟨same, liveY⟩, ns⟩, u⟩, s⟩ := good
      have eq : x = d.fvarId := congrArg FVarId.mk same
      subst x
      have computed : Image.ctor c.cidx [i] = encoding.image b := Option.some.inj computed
      obtain ⟨depth, read⟩ := ready.2 (HeapObject.initialConstructor c [v])
      refine return_fields (vs := [v]) rhs ns u s computed ?_ depth ?_
      · rw [operands]
        exact .cons (.fvar (reads y liveY)) .nil
      · simp [Image.readAll, read]
  | _ => contradiction
termination_by structural code

/-- The argument layout establishes stability, including through parameter
binding. In particular there is no freshness assumption on the caller. -/
theorem exec_pack {program : CompCert.V318.Concrete.CheckedProgram} {p : Primitives}
    {params : List (Param .impure)} {state entry : State} {args : List Value}
    {B : Type} {encoding : Encoding B} {b : B} {code : Code .impure} {i : Image}
    (x : Focus i) (pre post : List RootImage)
    (computed : pack i (fun y => parameterSlot y params == some pre.length)
      x.path code = some (encoding.image b))
    (layout : EndToEnd.InitialLayout program (x.group pre post) state args)
    (bound : bindParams (model p) params args (Model.enter state) = some entry) :
    ∃ result bodyState,
      Exec (model p) .empty entry code (.returned result bodyState) ∧
      (Represent.image encoding).holds (Model.leave state bodyState) b result := by
  obtain ⟨_, _, alloc, objects, _, _, laid⟩ := layout
  have reads := x.group_read pre post
    (CompCert.V318.Concrete.Runtime.GroundStatics.initialSourceOf alloc.sourceNext objects)
  rw [laid] at reads
  obtain ⟨_, v, found, see⟩ := reads
  have he : entry.heap = state.heap ∧ entry.next = state.next :=
    State.heap_next_of_bindParams (state := Model.enter state) bound
  have keep : Keeps state entry := ⟨Nat.le_of_eq he.2.symm, fun a _ => congrFun he.1 a⟩
  refine pack_exec (v := v) ?_ (Stable.ready (fun t later => see t (keep.trans later))) computed
  intro y hit
  obtain ⟨_, localRead⟩ := binding bound y
  rw [eq_of_beq hit] at localRead
  exact localRead.trans found

end CertiLean.Source.Claim.Focus
