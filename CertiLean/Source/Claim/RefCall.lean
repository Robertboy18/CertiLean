/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Runtime.Ownership
public import CertiLean.Runtime.RefCount.Share
public import CertiLean.Source.Claim.ArrayCall

import all Init.Meta.Defs
import all Init.Prelude

/-!
# Allocation of runtime cells, and reads and writes of references

`ST.Prim.Ref.get`, `swap`, `take` and `put` read and write the value of a reference in place. Their
steps are exact: they name the reference, its value and the state after the call. In Lean 4.37
`ST.Ref.set` is a `swap` that drops the old value, and `ST.Ref.modify` is a `take`, the update and a
`put`. Between the last two the reference has no value.

The steps cover a reference with a count of one thread, which may have several aliases, and one with a
thread-shared count. A value that a shared reference takes gets thread-shared counts first, with all that it
reaches (`RefOp.Takes`), as in the C code (`mark_mt`, io.cpp:1573 and 1594). A step is what the calling thread
does at the moment when it reads or writes the value. The changes that other threads make before and after it
are added by the table of all calls (`CallFamily.Step`). So a `take` of a shared reference that is empty has no step
by itself, and it has one after a change that fills the reference: the C code waits for it. No step here
describes a persistent reference or one whose count is frozen.

`ST.Internal.Void.mk` consumes an argument to produce the initial state token.
A tagged argument needs no release of heap memory, including the unit passed by
`runST` and `runEST`. A heap argument has no step in this table.
-/

@[expose] public section

open Lean CertiLean.Runtime

namespace CertiLean.Source.Model

/-- A delayed computation, its evaluated form, a reference or a finished task. -/
inductive CellKind where
  | delayed | forced | ref | finished
  deriving DecidableEq

def CellKind.tag : CellKind → SpecialTag
  | .delayed | .forced => .thunk
  | .ref => .ref
  | .finished => .task

/-- Ownership of the argument transfers to the new object. -/
def CellKind.object (k : CellKind) (v : Value) : HeapObject :=
  ⟨⟨.singleThreaded 1, k.tag.encode, 0⟩, match k with
    | .delayed => .thunk none (some v)
    | .forced => .thunk (some v) none
    | .ref => .ref (some v)
    | .finished => .task (.finished v)⟩

theorem CellKind.valid (k : CellKind) {v : Value} (hv : v.IsObject) :
    (k.object v).Valid RuntimeLimits.lean64 := by
  cases k <;> simp [object, tag, HeapObject.Valid, RefCount.Live, optionalObjectValue,
    TaskState.Valid, hv]

/-- The allocation of a cell, and the operations on a reference. -/
inductive RefOp where
  | make (k : CellKind)
  | get
  | swap
  | take
  | put
  | token
  deriving DecidableEq

namespace RefOp

/-- The operation reads or writes the value of a reference. Another thread that has the reference can write it at
the same time. -/
def accesses : RefOp → Bool
  | .get | .swap | .take | .put => true
  | .make _ | .token => false

def all : List RefOp :=
  [.make .delayed, .make .forced, .make .ref, .make .finished, .get, .swap, .take, .put, .token]

theorem mem_all (op : RefOp) : op ∈ all := by
  cases op with
  | make k => cases k <;> decide
  | get | swap | take | put | token => decide

def name : RefOp → Name
  | .make .delayed => ``Thunk.mk
  | .make .forced => ``Thunk.pure
  | .make .ref => ``ST.Prim.mkRef
  | .make .finished => ``Task.pure
  | .get => ``ST.Prim.Ref.get
  | .swap => ``ST.Prim.Ref.swap
  | .take => ``ST.Prim.Ref.take
  | .put => ``ST.Prim.Ref.put
  | .token => ``ST.Internal.Void.mk

def symbol : RefOp → String
  | .make .delayed => "lean_mk_thunk"
  | .make .forced => "lean_thunk_pure"
  | .make .ref => "lean_st_mk_ref"
  | .make .finished => "lean_task_pure"
  | .get => "lean_st_ref_get"
  | .swap => "lean_st_ref_swap"
  | .take => "lean_st_ref_take"
  | .put => "lean_st_ref_put"
  | .token => "lean_void_mk"

/-- The type arguments and the state token have no C argument. -/
def dropped : RefOp → List Bool
  | .make .ref | .get | .take => [true, true, false, true]
  | .swap | .put => [true, true, false, false, true]
  | .make _ | .token => [true, false]

theorem name_inj {op op' : RefOp} (h : op.name = op'.name) : op = op' :=
  (by decide +kernel : ∀ p ∈ all, ∀ q ∈ all, p.name = q.name → p = q) op op.mem_all op' op'.mem_all h

/-- The state token and type arguments disappear at the C boundary. -/
def Args (k : CellKind) (vs : List Value) (v : Value) : Prop :=
  match k with
  | .ref => ∃ σ α w, vs = [σ, α, v, w]
  | _ => ∃ α, vs = [α, v]

/-- **A write of a reference in place**: the value of the reference at `a`, which has a count, was `old`
and is `new`. Its count stays, and every alias has the new value. -/
def Writes (a : Address) (old new : Option Value) (s t : State) : Prop :=
  ∃ o n, s.heap a = some o ∧ o.header.references.count? = some n ∧ o.payload = .ref old ∧
    t = s.replaceObject a { o with payload := .ref new }

/-- **What the reference at `a` does to a value before it takes it**: one of one thread takes it as it is, and
for a shared one all objects of one thread that the value reaches become shared. -/
def Takes (a : Address) (v : Value) (s t : State) : Prop :=
  ∃ o, s.heap a = some o ∧ ((∃ n, o.header.references = .singleThreaded n) ∧ t = s ∨
    (∃ n, o.header.references = .multiThreaded n) ∧ Shares v s t)

theorem Writes.unique {a : Address} {old old' new : Option Value} {s t u : State}
    (left : Writes a old new s t) (right : Writes a old' new s u) : t = u ∧ old = old' := by
  obtain ⟨_, _, found, -, payload, rfl⟩ := left
  obtain ⟨_, _, found', -, payload', rfl⟩ := right
  cases Option.some.inj (found.symm.trans found')
  cases payload.symm.trans payload'
  exact ⟨rfl, rfl⟩

theorem Takes.unique {a : Address} {v : Value} {s t u : State} (left : Takes a v s t)
    (right : Takes a v s u) : t = u := by
  obtain ⟨_, found, ⟨⟨_, one⟩, rfl⟩ | ⟨⟨_, many⟩, left⟩⟩ := left <;>
    obtain ⟨_, found', ⟨⟨_, one'⟩, rfl⟩ | ⟨⟨_, many'⟩, right⟩⟩ := right <;>
    cases Option.some.inj (found.symm.trans found')
  · rfl
  · cases one.symm.trans many'
  · cases many.symm.trans one'
  · exact ShareRun.unique left right

theorem Takes.reads {a : Address} {v : Value} {s t : State} (takes : Takes a v s t) (x : FVarId) :
    t.read x = s.read x := by
  obtain ⟨_, _, ⟨-, rfl⟩ | ⟨-, shares⟩⟩ := takes
  · rfl
  · exact shares.keeps.2.1 x

/-- The reference itself stays: it has a count of one thread and nothing changes, or its count is shared
already. -/
theorem Takes.found {a : Address} {v : Value} {s t : State} {o : HeapObject} (takes : Takes a v s t)
    (found : s.heap a = some o) : t.heap a = some o := by
  obtain ⟨_, found', ⟨-, rfl⟩ | ⟨⟨_, many⟩, shares⟩⟩ := takes
  · exact found
  · cases Option.some.inj (found.symm.trans found')
    rcases shares.keeps.2.2 a with kept | ⟨_, _, there, one, -⟩
    · exact kept.trans found
    · cases Option.some.inj (found.symm.trans there)
      exact nomatch many.symm.trans one

/-- The operations on a reference borrow it, and it may have several aliases. Persistent cells and those with a
frozen count do not step.

* `get` returns the value with one more reference.
* `swap` stores its argument and returns the old value. Both move, so no number of references changes.
* `take` returns the value and leaves the reference without one.
* `put` stores its argument into a reference without a value and returns `()`. For a reference that
  has a value the C code releases that value first: this call has no step here, and Lean's own code
  makes none, since every `put` follows a `take`.

A shared reference shares the value that it takes (`Takes`). -/
def Step : RefOp → List Value → State → State → Value → Prop
  | .make k, vs, s, t, r =>
    ∃ v, Args k vs v ∧ v.IsObject ∧ s.allocate (k.object v) = (t, r)
  | .get, vs, s, t, r =>
    ∃ σ α w a o n, vs = [σ, α, .heap a, w] ∧ s.heap a = some o ∧
      o.header.references.count? = some n ∧ o.payload = .ref (some r) ∧
      Increment r 1 true false s t
  | .swap, vs, s, t, r =>
    ∃ σ α w a v u, vs = [σ, α, .heap a, v, w] ∧ v.IsObject ∧ r.IsObject ∧ Takes a v s u ∧
      Writes a (some r) (some v) u t
  | .take, vs, s, t, r =>
    ∃ σ α w a, vs = [σ, α, .heap a, w] ∧ r.IsObject ∧ Writes a (some r) none s t
  | .put, vs, s, t, r =>
    ∃ σ α w a v u, vs = [σ, α, .heap a, v, w] ∧ v.IsObject ∧ r = .tagged 0 ∧ Takes a v s u ∧
      Writes a none (some v) u t
  | .token, vs, s, t, r =>
    ∃ α n, vs = [α, .tagged n] ∧ n < smallNatBound RuntimeLimits.lean64 ∧
      t = s ∧ r = .tagged 0

/-- Issuing a state token for any representable tagged value keeps every heap cell. -/
theorem token_step (α : Value) (s : State) {n : Nat}
    (small : n < smallNatBound RuntimeLimits.lean64) :
    Step .token [α, .tagged n] s s (.tagged 0) :=
  ⟨α, n, rfl, small, rfl, rfl⟩

theorem Step.reads {op : RefOp} {vs s t r} (step : op.Step vs s t r) (x : FVarId) :
    t.read x = s.read x := by
  cases op with
  | token =>
    obtain ⟨_, _, -, -, rfl, -⟩ := step
    rfl
  | make k =>
    obtain ⟨_, -, -, eq⟩ := step
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    rfl
  | get =>
    obtain ⟨_, _, _, _, _, _, -, -, -, -, inc⟩ := step
    exact inc.preserves_read _ _ _ _ _ _ x
  | swap | put =>
    obtain ⟨_, _, _, _, _, _, -, -, -, takes, _, _, -, -, -, rfl⟩ := step
    exact takes.reads x
  | take =>
    obtain ⟨_, _, _, _, -, -, _, _, -, -, -, rfl⟩ := step
    rfl

theorem Step.unique {op : RefOp} {vs s t u r q} (left : op.Step vs s t r)
    (right : op.Step vs s u q) : t = u ∧ r = q := by
  cases op with
  | token =>
    obtain ⟨_, _, -, -, rfl, rfl⟩ := left
    obtain ⟨_, _, -, -, rfl, rfl⟩ := right
    exact ⟨rfl, rfl⟩
  | make k =>
    obtain ⟨v, a, -, h⟩ := left
    obtain ⟨v', b, -, h'⟩ := right
    have : v = v' := by
      cases k <;> simp only [Args] at a b <;> grind
    subst v'
    exact Prod.mk.inj (h.symm.trans h')
  | get =>
    obtain ⟨_, _, _, _, _, _, rfl, ha, -, pa, ia⟩ := left
    obtain ⟨_, _, _, _, _, _, eq, hb, -, pb, ib⟩ := right
    cases eq
    cases Option.some.inj (ha.symm.trans hb)
    cases pa.symm.trans pb
    exact ⟨ArrayOp.increment_unique ia ib, rfl⟩
  | swap =>
    obtain ⟨_, _, _, _, _, _, rfl, -, -, takes, write⟩ := left
    obtain ⟨_, _, _, _, _, _, eq, -, -, takes', write'⟩ := right
    cases eq
    cases takes.unique takes'
    exact (write.unique write').imp_right Option.some.inj
  | take =>
    obtain ⟨_, _, _, _, rfl, -, write⟩ := left
    obtain ⟨_, _, _, _, eq, -, write'⟩ := right
    cases eq
    exact (write.unique write').imp_right Option.some.inj
  | put =>
    obtain ⟨_, _, _, _, _, _, rfl, -, rfl, takes, write⟩ := left
    obtain ⟨_, _, _, _, _, _, eq, -, rfl, takes', write'⟩ := right
    cases eq
    cases takes.unique takes'
    exact ⟨(write.unique write').1, rfl⟩

/-- Every allocation steps on every object argument. -/
theorem make_step (k : CellKind) {vs v} (args : Args k vs v) (hv : v.IsObject) (s : State) :
    Step (.make k) vs s (s.allocate (k.object v)).1 (.heap s.next) :=
  ⟨v, args, hv, rfl⟩

/-- A reference of one thread takes a value as it is. -/
theorem takes_self {s : State} {a : Address} {o : HeapObject} {n : Nat} (found : s.heap a = some o)
    (single : o.header.references = .singleThreaded n) (v : Value) : Takes a v s s :=
  ⟨o, found, .inl ⟨⟨n, single⟩, rfl⟩⟩

/-- Every single-threaded reference with an object value has its swap, on every object argument. -/
theorem swap_step (σ α w : Value) {s : State} {a : Address} {o : HeapObject} {n : Nat} {v r : Value}
    (found : s.heap a = some o) (single : o.header.references = .singleThreaded n)
    (payload : o.payload = .ref (some r)) (old : r.IsObject) (new : v.IsObject) :
    Step .swap [σ, α, .heap a, v, w] s
      (s.replaceObject a { o with payload := .ref (some v) }) r :=
  ⟨σ, α, w, a, v, s, rfl, new, old, takes_self found single v, o, n, found, by rw [single]; rfl, payload,
    rfl⟩

/-- **A take and a put are an update of the reference**: after the `take` the `put` of any object has
its step, and together they replace the value, as `ST.Ref.modify` does. -/
theorem take_put_step (σ α w w' : Value) {s : State} {a : Address} {o : HeapObject} {n : Nat}
    {v r : Value} (found : s.heap a = some o) (single : o.header.references = .singleThreaded n)
    (payload : o.payload = .ref (some r)) (old : r.IsObject) (new : v.IsObject) :
    ∃ empty, Step .take [σ, α, .heap a, w] s empty r ∧
      ∃ t, Step .put [σ, α, .heap a, v, w'] empty t (.tagged 0) ∧
        t.heap a = some { o with payload := .ref (some v) } := by
  have counted : o.header.references.count? = some n := by rw [single]; rfl
  exact ⟨_, ⟨σ, α, w, a, rfl, old, o, n, found, counted, payload, rfl⟩, _,
    ⟨σ, α, w', a, v, _, rfl, new, rfl,
      takes_self (o := { o with payload := .ref none }) (Heap.insert_self ..) single v, _, n,
      Heap.insert_self .., counted, rfl, rfl⟩,
    Heap.insert_self ..⟩

def table : CallTable RefOp := ⟨name, symbol, dropped, Step, name_inj⟩

end RefOp
end CertiLean.Source.Model
