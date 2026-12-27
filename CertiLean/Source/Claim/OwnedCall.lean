/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Runtime.ReleaseOrder
public import CertiLean.Source.Claim.ArrayCopy
public import CertiLean.Source.Claim.OwnerCall

/-! # Ownership tests and the bounds-checked array store

The C store tests the index, then either writes the array in place or makes
an exclusive copy first. On this branch the only difference from `Array.set`
in impure LCNF is the missing proof argument. The counted store releases
the displaced value, including objects reachable only from that value.
The panic path has no step here.
-/

@[expose] public section

namespace CertiLean.Source.Model

open Lean CertiLean.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract (CopyRule)

variable {s t u : State} {a b d : Address} {i : Nat} {v r q : Value}

/-- Ordered increments of all elements of a shared array are deterministic. -/
theorem _root_.CertiLean.Runtime.Increments.unique {xs : List Value}
    (first : Increments xs s t) (second : Increments xs s u) : t = u := by
  induction first with
  | nil => cases second; rfl
  | cons inc _ ih =>
    cases second with
    | cons inc' rest =>
      cases ArrayOp.increment_unique inc inc'
      exact ih rest

/-- The old count and all slots determine the changes preceding the new allocation. -/
theorem TakesElements.unique {xs : List Value}
    (first : TakesElements a xs s t) (second : TakesElements a xs s u) : t = u := by
  cases first with
  | moved read one =>
    cases second with
    | moved => rfl
    | shared read' many =>
      cases Option.some.inj (read.symm.trans read')
      exact absurd one many
  | shared read many inc drop =>
    cases second with
    | moved read' one =>
      cases Option.some.inj (read.symm.trans read')
      exact absurd one many
    | shared _ _ inc' drop' =>
      cases inc.unique inc'
      cases drop with
      | heap held dec =>
        cases drop' with
        | heap held' dec' =>
          cases Option.some.inj (held.symm.trans held')
          cases Option.some.inj (dec.symm.trans dec')
          rfl

/-- Copying fixes both the successor heap and the address of the copy. -/
theorem CopiesArray.unique {rule : CopyRule}
    (first : CopiesArray rule a s t b) (second : CopiesArray rule a s u d) : t = u ∧ b = d := by
  obtain ⟨_, _, _, _, found, payload, -, -, take, make⟩ := first
  obtain ⟨_, _, _, _, found', payload', -, -, take', make'⟩ := second
  cases Option.some.inj (found.symm.trans found')
  obtain ⟨-, rfl, rfl⟩ := Payload.array.inj (payload.symm.trans payload')
  cases take.unique take'
  have h := Prod.mk.inj (make.trans make'.symm)
  exact ⟨h.1, Value.heap.inj h.2⟩

/-- A single array slot determines what to release, including its children. -/
theorem StoresElement.unique (first : StoresElement a i v s t) (second : StoresElement a i v s u) :
    t = u := by
  obtain ⟨_, _, _, _, _, _, found, -, payload, -, old, -, drop, -, rfl⟩ := first
  obtain ⟨_, _, _, _, _, _, found', -, payload', -, old', -, drop', -, rfl⟩ := second
  cases Option.some.inj (found.symm.trans found')
  cases payload.symm.trans payload'
  cases Option.some.inj (old.symm.trans old')
  cases drop.final_unique drop'
  rfl

/-- The runtime never copies an exclusive array just to replace a slot. -/
theorem StoresElement.not_copy (store : StoresElement a i v s t)
    (copy : CopiesArray .write a s u b) : False := by
  obtain ⟨_, _, _, _, _, _, found, one, -⟩ := store
  obtain ⟨_, _, _, _, found', -, disjoint, -⟩ := copy
  cases Option.some.inj (found.symm.trans found')
  exact disjoint one

/-- Both branches of a counted store, independently of the erased proof. -/
theorem ArrayOp.countedSet_iff {α proof : Value} :
    CountedStep .set [α, .heap a, .tagged i, v, proof] s t r ↔
      (StoresElement a i v s t ∧ r = .heap a) ∨
        ∃ middle copy, CopiesArray .write a s middle copy ∧ StoresElement copy i v middle t ∧
          r = .heap copy := by
  constructor
  · rintro (simple | direct | ⟨_, _, _, _, _, same, copy, written⟩)
    · obtain ⟨_, _, o, _, _, _, n, c, xs, k, same, found, one, payload, below, old, obj,
        rfl, rfl⟩ := simple
      cases same
      exact .inl ⟨⟨o, n, c, xs, .tagged k, s, found, one, payload, below, old, obj,
        .tail (.tagged _ _ _) (.refl _ _), found, rfl⟩, rfl⟩
    · obtain ⟨_, _, _, _, _, same, store, result⟩ := direct
      cases same
      exact .inl ⟨store, result⟩
    · cases same
      obtain ⟨_, _, _, _, _, eq, store, result⟩ := written
      cases eq
      exact .inr ⟨_, _, copy, store, result⟩
  · rintro (⟨store, rfl⟩ | ⟨_, _, copy, store, rfl⟩)
    · exact .inr (.inl ⟨_, _, _, _, _, rfl, store, rfl⟩)
    · exact .inr (.inr ⟨_, _, _, _, _, rfl, copy, _, _, _, _, _, rfl, store, rfl⟩)

/-- Determinism for arbitrary elements, including a shared input and a final release. -/
theorem ArrayOp.countedSet_unique {α proof : Value}
    (first : CountedStep .set [α, .heap a, .tagged i, v, proof] s t r)
    (second : CountedStep .set [α, .heap a, .tagged i, v, proof] s u q) :
    t = u ∧ r = q := by
  rcases countedSet_iff.mp first with ⟨store, rfl⟩ | ⟨_, _, copy, store, rfl⟩
  · rcases countedSet_iff.mp second with ⟨other, rfl⟩ | ⟨_, _, copy, -⟩
    · exact ⟨store.unique other, rfl⟩
    · exact (store.not_copy copy).elim
  · rcases countedSet_iff.mp second with ⟨other, -⟩ | ⟨_, _, copy', other, rfl⟩
    · exact (other.not_copy copy).elim
    · obtain ⟨rfl, rfl⟩ := copy.unique copy'
      exact ⟨store.unique other, rfl⟩

/-- Ownership-sensitive calls on the counted route. The original table of tests is unchanged. -/
inductive OwnedOp where
  | exclusive
  | setBang
  deriving DecidableEq

namespace OwnedOp

def all : List OwnedOp := [.exclusive, .setBang]

/-- The finite search includes both registered operations. -/
theorem mem_all (op : OwnedOp) : op ∈ all := by cases op <;> simp [all]

def name : OwnedOp → Name
  | .exclusive => OwnerOp.exclusive.name
  | .setBang => ``Array.set!

def symbol : OwnedOp → String
  | .exclusive => OwnerOp.exclusive.symbol
  | .setBang => "lean_array_set"

def dropped : OwnedOp → List Bool
  | .exclusive => OwnerOp.exclusive.dropped
  | .setBang => [true, false, false, false]

/-- Restore the erased proof argument of the counted store. The step already requires
an index below the size of the original array, even on the copy path (`SetBang.below`). -/
def SetBang (vs : List Value) (s t : State) (r : Value) : Prop :=
  ∃ α a i v, vs = [α, .heap a, .tagged i, v] ∧
    ArrayOp.CountedStep .set [α, .heap a, .tagged i, v, .tagged 0] s t r

/-- The checked branch reads the size of the original object before copying. -/
theorem SetBang.below {α : Value} (step : SetBang [α, .heap a, .tagged i, v] s t r) :
    ∃ o n c xs, s.heap a = some o ∧ o.payload = .array n c xs ∧ i < n := by
  obtain ⟨_, _, _, _, same, store⟩ := step
  cases same
  rcases ArrayOp.countedSet_iff.mp store with ⟨here, -⟩ | ⟨_, _, copy, there, -⟩
  · obtain ⟨_, _, _, _, _, _, found, -, payload, below, -⟩ := here
    exact ⟨_, _, _, _, found, payload, below⟩
  · obtain ⟨_, _, _, found, payload, new⟩ := copy.lookup
    obtain ⟨_, _, _, _, _, _, now, -, held, below, -⟩ := there
    cases Option.some.inj (now.symm.trans new)
    cases held
    exact ⟨_, _, _, _, found, payload, below⟩

def Step : OwnedOp → List Value → State → State → Value → Prop
  | .exclusive => OwnerOp.exclusive.Step
  | .setBang => SetBang

variable {op : OwnedOp} {vs : List Value}

/-- Neither the ownership test nor a checked store changes the local variables. -/
theorem Step.reads (step : op.Step vs s t r) (x : FVarId) : t.read x = s.read x := by
  cases op with
  | exclusive => rw [(OwnerOp.Step.result (op := .exclusive) step).1]
  | setBang =>
    obtain ⟨_, _, _, _, -, store⟩ := step
    exact store.reads x

/-- A call fixes the returned value and the whole successor state. -/
theorem Step.unique (left : op.Step vs s t r) (right : op.Step vs s u q) : t = u ∧ r = q := by
  cases op with
  | exclusive => exact OwnerOp.Step.unique (op := .exclusive) left right
  | setBang =>
    obtain ⟨_, _, _, _, rfl, first⟩ := left
    obtain ⟨_, _, _, _, same, second⟩ := right
    cases same
    exact ArrayOp.countedSet_unique first second

/-- The two operations have distinct Lean names. -/
theorem name_inj {a b : OwnedOp} (same : a.name = b.name) : a = b := by
  cases a <;> cases b <;> first | rfl | cases same

def table : CallTable OwnedOp := ⟨name, symbol, dropped, Step, name_inj⟩

/-- Erasure, symbol and step of every original entry are unchanged. -/
theorem preserves (old : OwnerOp) :
    table.name .exclusive = OwnerOp.table.name old ∧
    table.symbol .exclusive = OwnerOp.table.symbol old ∧
    table.dropped .exclusive = OwnerOp.table.dropped old ∧
    table.Step .exclusive = OwnerOp.table.Step old := by
  cases old
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The only new calls are bounds-checked stores. -/
theorem call_iff {f} :
    table.Call f vs s t r ↔ OwnerOp.table.Call f vs s t r ∨ f = ``Array.set! ∧ SetBang vs s t r := by
  constructor
  · rintro ⟨op, same, step⟩
    cases op with
    | exclusive => exact .inl ⟨.exclusive, same, step⟩
    | setBang => exact .inr ⟨same.symm, step⟩
  · rintro (⟨op, same, step⟩ | ⟨rfl, step⟩)
    · cases op
      exact ⟨.exclusive, same, step⟩
    · exact ⟨.setBang, rfl, step⟩

end OwnedOp
end CertiLean.Source.Model
