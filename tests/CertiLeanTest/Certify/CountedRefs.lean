/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Calls.Ref
import CertiLean.Tactic.Axioms

/-! # Domains of the single-threaded cell operations -/

namespace CertiLeanTest.Certify.CountedRefs

open CertiLean CertiLean.Runtime CertiLean.Source.Model

/-- Aliases do not change the branch of a single-threaded read. -/
theorem get_exists (σ α w : Value) {s : State} (valid : s.WellFormed RuntimeLimits.lean64)
    {a : Address} {o : HeapObject} {n : Nat} {v : Value} (found : s.heap a = some o)
    (single : o.header.references = .singleThreaded n) (payload : o.payload = .ref v)
    (present : ∀ b, v = .heap b → (s.heap b).isSome) :
    ∃ t, RefOp.Step .get [σ, α, .heap a, w] s t v := by
  have object := valid.validObjects a o found
  simp only [HeapObject.Valid, payload] at object
  obtain ⟨t, inc⟩ := ArrayOp.element_increment_exists object.2.2.2 present
  exact ⟨t, σ, α, w, a, o, n, rfl, found, single, payload, inc⟩

/-- Neither persistent nor multi-threaded references can use this read. -/
theorem no_atomic_read (σ α w : Value) {s t : State} {a : Address} {o : HeapObject}
    (found : s.heap a = some o) (atomic : o.header.references = .uncounted ∨
      ∃ n, o.header.references = .multiThreaded n) (r : Value) :
    ¬ RefOp.Step .get [σ, α, .heap a, w] s t r := by
  rintro ⟨_, _, _, _, _, _, eq, lookup, single, -⟩
  cases eq
  cases Option.some.inj (found.symm.trans lookup)
  rw [single] at atomic
  rcases atomic with bad | ⟨_, bad⟩ <;> cases bad

/-- A fresh delayed thunk cannot take the read step of a forced thunk. -/
example (s t : State) (α c v : Value) :
    ¬ ArrayOp.Step .thunkGet [α, .heap s.next]
      (s.allocate (CellKind.delayed.object c)).1 t v := by
  rintro ⟨_, _, _, _, eq, lookup, payload, -⟩
  cases eq
  cases Option.some.inj ((s.allocate_lookup _).symm.trans lookup)
  cases payload

open CertiLean.CompCert.V318.Concrete.Runtime.Contract.RefCell in
/-- A forced thunk has a value at the same offset as a reference, but a different tag. -/
theorem no_thunk_ref_read {m after out v r} (made : Made .forced v m after) :
    ¬ Get [.pointer m.nextBlock CompCert.V318.Concrete.Offset.zero] after r out := by
  rintro ⟨_, _, eq, _, _, tag, _⟩
  cases eq
  have clash := Option.some.inj (made.held.tagRead.symm.trans tag)
  exact absurd clash (by decide)

#assert_axioms CellKind.valid RefOp.Step.unique RefOp.Step.reads RefOp.make_step
  RefOp.generatedValueType CompCert.V318.Concrete.Runtime.Contract.RefCell.make_exists
  Tactic.Certify.RefCall.supports Tactic.Certify.RefCall.refines Tactic.Certify.RefCall.callsRefineAt
  get_exists no_atomic_read no_thunk_ref_read

end CertiLeanTest.Certify.CountedRefs
