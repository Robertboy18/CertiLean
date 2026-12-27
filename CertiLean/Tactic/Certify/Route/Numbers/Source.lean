/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.RunCells

/-! # Signed words read from cached numbers

A closed term can read a persistent number and immediately convert it to a
signed word. This source rule covers a tagged argument and an MPZ argument
with the same result type. The returned word consists of the low bits.
-/

@[expose] public section

namespace CertiLean.EndToEnd.NumberInit

open Lean Lean.Compiler.LCNF CertiLean.Runtime CertiLean.Source
open CertiLean.CompCert.V318.Concrete.Runtime (CellUnit)

/-- A conversion from a cached natural or integer to a signed machine word. -/
structure Cast where
  cell : Name
  kind : ScalarKind
  integer : Bool

namespace Cast

/-- The extern called by the second let. -/
def name (q : Cast) : Name :=
  if q.integer then q.kind.ofIntName else q.kind.ofNatName true

/-- The representation required for the argument, including normalization. -/
def Reads (q : Cast) (s : State) (x : Value) (i : Int) : Prop :=
  if q.integer then Model.IntRep s i x else ∃ n, Model.NatRep s n x ∧ i = Int.ofNat n

/-- Conversion to the target width on the LP64 runtime. -/
def result (q : Cast) (i : Int) : Value :=
  .scalar (q.kind.scalar (q.kind.ofIntWord i))

/-- The source machine for this body has just the read and the conversion.
Both borrow their input and leave the heap untouched. -/
def prims (q : Cast) (stored : Name → Option Value) : Primitives :=
  ({ Model.prims with call := fun f args s t v =>
    f = q.name ∧ ∃ x i, args = [x] ∧ q.Reads s x i ∧ t = s ∧ v = q.result i } :
    Primitives).withWarmCells stored

/-- A checked two-let body returns the cast of the value it read. -/
def Body (q : Cast) (code : Code .impure) : Prop :=
  ∃ a b : LetDecl .impure, code = .let a (.let b (.return b.fvarId)) ∧
    a.value = .fap q.cell #[] ∧ b.value = .fap q.name #[.fvar a.fvarId]

/-- Read the same persistent cached value as the initializer, refusing a
shadowed conversion or an object with the wrong payload. -/
def eval (q : Cast) (stored : Name → Option Value) (s : State) : Option Value :=
  (stored q.cell).bind fun x =>
    if (stored q.name).isNone && CellReplay.persistent s x then
      (if q.integer then Model.intOf? s x else (Model.natOf? s x).map Int.ofNat).map q.result
    else none

/-- Replay supplies a returning execution of the actual body. Its local
assignments disappear on return, leaving the whole caller state unchanged. -/
theorem eval_sound {q : Cast} {stored : Name → Option Value} {s : State} {v : Value}
    {code : Code .impure} (body : q.Body code) (h : q.eval stored s = some v) :
    ∃ last, Exec (model (q.prims stored)) .empty (Model.enter s) code (.returned v last) ∧
      Model.leave s last = s := by
  obtain ⟨a, b, rfl, read, convert⟩ := body
  obtain ⟨x, cell, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i checked
  obtain ⟨absent, frozen⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨i, found, rfl⟩ := Option.map_eq_some_iff.mp h
  have represented : q.Reads ((Model.enter s).write a.fvarId x) x i := by
    unfold Reads
    split <;> rename_i k <;> simp only [k, ↓reduceIte] at found
    · exact Model.intOf?_iff.mp found
    · obtain ⟨n, looked, rfl⟩ := Option.map_eq_some_iff.mp found
      exact ⟨n, Model.natOf?_iff.mp looked, rfl⟩
  let t := (Model.enter s).write a.fvarId x
  refine ⟨t.write b.fvarId (q.result i), .letStep (state' := Model.enter s) (value := x) ?_
    (.letStep (state' := t) (value := q.result i) ?_ (.return (Model.read_write_same ..))), rfl⟩
  · rw [read]
    refine .fullApply .nil ?_
    change (q.prims stored).call _ _ _ _ _
    rw [prims, Primitives.withWarmCells_call_stored cell]
    exact .read cell (CellReplay.persistent_sound frozen)
  · rw [convert]
    refine .fullApply (.cons (.fvar (Model.read_write_same ..)) .nil) ?_
    change (q.prims stored).call _ _ _ _ _
    rw [prims, Primitives.withWarmCells_call_other (Option.isNone_iff_eq_none.mp absent)]
    exact ⟨rfl, x, i, rfl, represented, rfl, rfl⟩

/-- Neither primitive may write to the heap or to the caller's locals. -/
private theorem state_of_call {q : Cast} {stored : Name → Option Value} {f : Name}
    {args : List Value} {s t : State} {v : Value}
    (h : (q.prims stored).call f args s t v) : t = s := by
  cases e : stored f with
  | some x =>
    rw [prims, Primitives.withWarmCells_call_stored e] at h
    cases h
    rfl
  | none =>
    rw [prims, Primitives.withWarmCells_call_other e] at h
    obtain ⟨_, _, _, _, _, rfl, _⟩ := h
    rfl

/-- Every returning source execution leaves its caller unchanged. Since
the conversion takes an argument, a zero-argument cell cannot shadow it. -/
theorem returns {q : Cast} {stored : Name → Option Value} {s last : State} {v : Value}
    {code : Code .impure} (body : q.Body code)
    (exec : Exec (model (q.prims stored)) .empty (Model.enter s) code (.returned v last)) :
    Model.leave s last = s ∧ stored q.name = none := by
  obtain ⟨a, b, rfl, read, convert⟩ := body
  obtain ⟨_, _, first, tail⟩ := (Exec.let_iff ..).mp exec
  rw [read] at first
  obtain ⟨_, _, h⟩ := evalLet_fap_inv first
  obtain rfl := state_of_call (q := q) (stored := stored) h
  obtain ⟨_, _, second, ret⟩ := (Exec.let_iff ..).mp tail
  rw [convert] at second
  obtain ⟨args, actual, h⟩ := evalLet_fap_inv second
  change (q.prims stored).call q.name args _ _ _ at h
  obtain rfl := state_of_call h
  obtain ⟨_, _, returned⟩ := (Exec.return_iff ..).mp ret
  cases returned
  refine ⟨rfl, ?_⟩
  cases e : stored q.name with
  | none => rfl
  | some x =>
    rw [prims, Primitives.withWarmCells_call_stored e] at h
    cases h
    exact nomatch actual

end Cast

end CertiLean.EndToEnd.NumberInit
