/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.RuntimeTable

/-!
# Determinism of scalar array and number calls

A source argument list and heap fix the edit, destination and copied bytes.
The choice between an in-place write and allocation is forced by the count and capacity.
-/

@[expose] public section

open CertiLean.Runtime

namespace CertiLean.Source.Model

/-- A valid scalar array whose size fits the tagged representation has a size
step and a read at every in-bounds index, both in either representation. -/
theorem ScalarKind.steps {k : ScalarKind} {s : State} {a : Address} {o : HeapObject}
    {n c : Nat} {bytes : List UInt8} {limits : RuntimeLimits} (valid : State.WellFormed limits s)
    (found : s.heap a = some o) (payload : o.payload = .scalarArray k.width n c bytes)
    (small : n < bound) :
    (∀ form : ScalarIndex, k.Size form [.heap a] s s (form.source n)) ∧
    ∀ (idx : ScalarIndex) (i : Nat), i < n → ∀ p : Value,
      ∃ x, (k.elements bytes)[i]? = some x ∧
        k.Get idx [.heap a, idx.source i, p] s s (.scalar (k.scalar x)) := by
  have fits (idx : ScalarIndex) {i : Nat} (le : i ≤ n) : i < idx.limit :=
    Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt le small) (by cases idx <;> decide)
  refine ⟨fun form => ⟨a, o, n, c, bytes, rfl, found, payload, fits form (Nat.le_refl n), rfl, rfl⟩, ?_⟩
  intro idx i lt p
  have obj := valid.validObjects _ _ found
  rw [HeapObject.Valid, payload] at obj
  have len : (k.elements bytes).length = n := k.length obj.2.2.2.2.2
  have got := List.getElem?_eq_getElem (show i < (k.elements bytes).length by rwa [len])
  exact ⟨_, got, a, o, n, c, bytes, i, p, _, rfl, found, payload, fits idx (Nat.le_of_lt lt), got, rfl, rfl⟩

namespace ByteWriteOp

variable {e f : Edit Address} {s t u : State} {d a : Address} {x y : Value}

/-- A skipped edit, an exclusive write and a copy cannot compete. When a
copy is needed the decrement of a childless object has a unique final state. -/
theorem Apply.unique {o : HeapObject} {ys : List UInt8} {c : Nat}
    (found : s.heap d = some o) (payload : o.payload = .scalarArray 1 ys.length c ys)
    (left : Apply e s d o ys c t x) (right : Apply e s d o ys c u y) : t = u ∧ x = y := by
  have leaf : o.payload.synchronousChildren? = some [] := by rw [payload]; rfl
  have incompat (one : o.header.references = .singleThreaded 1) (room : (e.result ys).length ≤ c)
      (need : o.header.references.isExclusive = false ∨ c < (e.result ys).length) : False := by
    rw [one] at need
    exact need.elim (by decide) (Nat.not_lt_of_ge room)
  have conflict (past : e.skip = true) (active : e.skip = false) : False :=
    (by decide : true ≠ false) (past.symm.trans active)
  cases left <;> cases right
  all_goals first
    | exact ⟨rfl, rfl⟩
    | exact False.elim (conflict (by assumption) (by assumption))
    | exact False.elim (incompat (by assumption) (by assumption) (by assumption))
    | rename_i l _ _ _ _ _ r
      obtain rfl := (l.leaf_state found leaf).trans (r.leaf_state found leaf).symm
      exact ⟨rfl, rfl⟩

/-- A slice obtains its payload from the one object at its source address. -/
theorem Edit.unique (left : e.Reads (Source s)) (right : f.Reads (Source s))
    (args : e.arguments d = f.arguments a) : d = a ∧ e = f := by
  cases e <;> cases f <;> simp only [arguments, List.cons.injEq, Value.heap.injEq, Value.tagged.injEq,
    Value.scalar.injEq, Scalar.uint8.injEq, and_true, reduceCtorEq] at args
  · exact ⟨args.1, by rw [args.2]⟩
  · exact args.2.1.elim
  · exact args.2.1.elim
  · rcases args with ⟨rfl, rfl, rfl, rfl, rfl, eq⟩
    obtain ⟨o, c, a, b⟩ := left.1
    obtain ⟨z, k, a', b'⟩ := right.1
    cases Option.some.inj (a.symm.trans a')
    cases (Payload.scalarArray.inj (b.symm.trans b')).2.2.2
    have inj : ∀ p q : Bool, p.toUInt8 = q.toUInt8 → p = q := by decide
    cases inj _ _ eq
    exact ⟨rfl, rfl⟩

/-- The arguments identify the edit and the old buffer uniquely. -/
theorem WriteStep.unique {op : ByteWriteOp} {vs : List Value}
    (left : WriteStep op vs s t x) (right : WriteStep op vs s u y) : t = u ∧ x = y := by
  obtain ⟨e, d, o, ys, c, _, rfl, found, _, payload, read, run⟩ := left
  obtain ⟨f, a, o', zs, k, _, args, found', _, payload', read', run'⟩ := right
  obtain ⟨rfl, rfl⟩ := Edit.unique read read' args
  cases Option.some.inj (found.symm.trans found')
  obtain ⟨_, _, rfl, rfl⟩ := Payload.scalarArray.inj (payload.symm.trans payload')
  exact run.unique found payload run'

/-- Reads and writes determine the state and returned value. -/
theorem Step.unique {op : ByteWriteOp} {vs : List Value}
    (left : op.Step vs s t x) (right : op.Step vs s u y) : t = u ∧ x = y := by
  cases op with
  | read op => exact ByteArrayOp.Step.unique (op := op) left right
  | getBang =>
    obtain ⟨a, o, _, _, _, i, rfl, found, payload, -, rfl, rfl⟩ := left
    obtain ⟨a', _, _, _, _, i', same, found', payload', -, rfl, rfl⟩ := right
    obtain ⟨rfl, rfl⟩ : a = a' ∧ i = i' := by simpa using same
    obtain rfl := Option.some.inj (found.symm.trans found')
    rw [payload] at payload'
    cases payload'
    exact ⟨rfl, rfl⟩
  | push => exact WriteStep.unique (op := .push) left right
  | empty =>
    exact Allocate.unique (make := ScalarKind.byte.empty)
      (allowed := (· < ScalarKind.byte.capacityLimit)) left right
  | copySlice => exact WriteStep.unique (op := .copySlice) left right

end ByteWriteOp

/-- Determinism also holds across two different tables that contain the same extern. -/
theorem RuntimeTable.step_unique {a b : RuntimeTable} {p : a.Op} {q : b.Op}
    (name : a.table.name p = b.table.name q) {vs : List Value} {s t u : State} {x y : Value}
    (left : a.table.Step p vs s t x) (right : b.table.Step q vs s u y) : t = u ∧ x = y := by
  rw [← (same_step_of_name name).2.2] at right
  cases a with
  | bytes => exact ByteArrayOp.Step.unique (op := p) left right
  | floats => exact FloatOp.Step.unique (op := p) left right
  | writes => exact ByteWriteOp.Step.unique (op := p) left right
  | numbers => exact NumberOp.Step.unique (op := p) left right
  | ip => exact IPOp.Step.unique (op := p) left right
  | scalars => exact ScalarOp.Step.unique (op := p) left right
  | names => exact NameOp.Step.unique (op := p) left right
  | panics => exact PanicOp.Step.unique (op := p) left right
  | refs => exact RefOp.Step.unique (op := p) left right
  | stringWrites => exact StringWriteOp.Step.unique (op := p) left right
  | freshBytes => exact FreshBytesOp.Step.unique (op := p) left right
  | stringTests => exact StringTestOp.Step.unique (op := p) left right
  | arrayMarks => exact ArrayHeaderOp.Step.unique (op := p) left right
  | owners => exact OwnedOp.Step.unique (op := p) left right
  | allocations =>
    exact Allocate.unique (make := FreshCall.object p)
      (allowed := (· < FreshCall.limit p)) left right
  | promises => exact PromiseOp.Step.unique (op := p) left right
  | waits => exact WaitOp.Step.unique (op := p) left right

end CertiLean.Source.Model
