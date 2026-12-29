/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Source.ClosureApplication.Under

/-! # Applying a closure to more arguments than it needs

In the direct calling convention, `apply_oversat` calls the function
while retaining the closure block, releases the closure after the call,
then applies the returned value to the remaining arguments.
-/

@[expose] public section
namespace CertiLean.Runtime

open Lean

/-- The two ownership cases around the first call. In the exclusive case
the original closure must still be present on return. In the shared case
its payload is preserved, but the callee may have changed its reference
count. The latter release must be nonfinal. -/
inductive HeldForCall (address : Address) (old : HeapObject) (saved : List Value)
    (initial : State) : State → State → State → Prop where
  | exclusive {returned : State}
      (one : old.header.references = .singleThreaded 1)
      (present : returned.heap address = some old) :
      HeldForCall address old saved initial initial returned (returned.eraseObject address)
  | shared {incremented returned released : State} {current : HeapObject}
      (many : old.header.references ≠ .singleThreaded 1)
      (retain : Increments saved initial incremented)
      (present : returned.heap address = some current)
      (unchanged : current.payload = old.payload)
      (nonfinal : ¬ current.header.references.Final)
      (drop : ReferenceDecrement (.heap address) 1 false false none returned released) :
      HeldForCall address old saved initial incremented returned released

/-- Split the supplied arguments at the closure's arity. Both parts
must be nonempty and both calls use the fixed-arity convention. -/
def overApplyClosure (call : Name → List Value → State → State → Value → Prop)
    (apply : Value → List Value → State → State → Value → Prop)
    (closure : Value) (args : List Value) (s t : State) (result : Value) : Prop :=
  ∃ address old f saved first rest entered returned released next,
    closure = .heap address ∧ s.heap address = some old ∧
    args = first ++ rest ∧
    old.payload = .closure f (saved.length + first.length) saved ∧
    0 < first.length ∧ 0 < rest.length ∧
    saved.length + first.length ≤ 16 ∧ args.length ≤ 16 ∧
    HeldForCall address old saved s entered returned released ∧
    call f (saved ++ first) entered returned next ∧
    apply next rest released t result

/-- Incrementing captured values changes neither a closure's payload nor
the presence of its block, even if a value aliases the closure. -/
theorem Increments.keepsPayload {xs : List Value} {s t : State} {a : Address}
    {o : HeapObject} (steps : Increments xs s t) (lookup : s.heap a = some o) :
    ∃ current, t.heap a = some current ∧ current.payload = o.payload := by
  induction steps generalizing o with
  | nil => exact ⟨o, lookup, rfl⟩
  | @cons v vs s middle t inc _ ih =>
    cases inc with
    | taggedChecked => exact ih lookup
    | @heap held address _ _ _ found =>
      by_cases eq : a = address
      · subst address
        rw [lookup] at found
        cases found
        exact ih (o := o.withReferences (o.header.references.increment 1)) (Heap.insert_self _ _ _)
      · exact ih (by simpa [State.replaceObject, Heap.insert, eq] using lookup)

/-- The release takes place after the return, and restores the caller's
locals whenever the call itself restores them. -/
theorem HeldForCall.read {a old saved initial entered returned released}
    (held : HeldForCall a old saved initial entered returned released)
    (id : FVarId) (same : returned.read id = entered.read id) :
    released.read id = initial.read id := by
  cases held with
  | exclusive => exact same
  | shared _ retain _ _ _ drop =>
    refine (drop.preserves_read id).trans (same.trans ?_)
    clear same
    induction retain with
    | nil => rfl
    | cons first _ ih => exact ih.trans (Increment.preserves_read _ _ _ _ _ _ first id)

end CertiLean.Runtime
