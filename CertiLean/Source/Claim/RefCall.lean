/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Source.Claim.ArrayCall

/-!
# Allocation of runtime cells, and reads and writes of references

`ST.Prim.Ref.get`, `swap`, `take` and `put` read and write the value of a reference in place. Their
steps are exact: they name the reference, its value and the state after the call. In Lean 4.37
`ST.Ref.set` is a `swap` that drops the old value, and `ST.Ref.modify` is a `take`, the update and a
`put`. Between the last two the reference has no value.

The steps cover a reference with a single-threaded count, which may have several aliases. The C code
goes another way for a persistent or multi-threaded reference (an atomic exchange, and `mark_mt` of
the value that is stored), and no step here describes it.
-/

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
  deriving DecidableEq

namespace RefOp

/-- The operations that write a reference in place. -/
def writers : List RefOp := [.swap, .take, .put]

def all : List RefOp :=
  [.make .delayed, .make .forced, .make .ref, .make .finished, .get, .swap, .take, .put]

theorem mem_all (op : RefOp) : op ∈ all := by
  cases op with
  | make k => cases k <;> decide
  | get | swap | take | put => decide

def name : RefOp → Name
  | .make .delayed => ``Thunk.mk
  | .make .forced => ``Thunk.pure
  | .make .ref => ``ST.Prim.mkRef
  | .make .finished => ``Task.pure
  | .get => ``ST.Prim.Ref.get
  | .swap => ``ST.Prim.Ref.swap
  | .take => ``ST.Prim.Ref.take
  | .put => ``ST.Prim.Ref.put

def symbol : RefOp → String
  | .make .delayed => "lean_mk_thunk"
  | .make .forced => "lean_thunk_pure"
  | .make .ref => "lean_st_mk_ref"
  | .make .finished => "lean_task_pure"
  | .get => "lean_st_ref_get"
  | .swap => "lean_st_ref_swap"
  | .take => "lean_st_ref_take"
  | .put => "lean_st_ref_put"

/-- The type arguments and the state token have no C argument. -/
def dropped : RefOp → List Bool
  | .make .ref | .get | .take => [true, true, false, true]
  | .swap | .put => [true, true, false, false, true]
  | .make _ => [true, false]

theorem name_inj {op op' : RefOp} (h : op.name = op'.name) : op = op' :=
  (by decide +kernel : ∀ p ∈ all, ∀ q ∈ all, p.name = q.name → p = q) op op.mem_all op' op'.mem_all h

/-- The state token and type arguments disappear at the C boundary. -/
def Args (k : CellKind) (vs : List Value) (v : Value) : Prop :=
  match k with
  | .ref => ∃ σ α w, vs = [σ, α, v, w]
  | _ => ∃ α, vs = [α, v]

/-- **A write of a reference in place**: the value of the single-threaded reference at `a` was `old`
and is `new`. Its count stays, and every alias has the new value. -/
def Writes (a : Address) (old new : Option Value) (s t : State) : Prop :=
  ∃ o n, s.heap a = some o ∧ o.header.references = .singleThreaded n ∧ o.payload = .ref old ∧
    t = s.replaceObject a { o with payload := .ref new }

theorem Writes.unique {a : Address} {old old' new : Option Value} {s t u : State}
    (left : Writes a old new s t) (right : Writes a old' new s u) : t = u ∧ old = old' := by
  obtain ⟨_, _, found, -, payload, rfl⟩ := left
  obtain ⟨_, _, found', -, payload', rfl⟩ := right
  cases Option.some.inj (found.symm.trans found')
  cases payload.symm.trans payload'
  exact ⟨rfl, rfl⟩

/-- The operations on a reference borrow it, and it may have several aliases. Persistent and
multi-threaded cells do not step.

* `get` returns the value with one more reference.
* `swap` stores its argument and returns the old value. Both move, so no count changes.
* `take` returns the value and leaves the reference without one.
* `put` stores its argument into a reference without a value and returns `()`. For a reference that
  has a value the C code releases that value first: this call has no step here, and Lean's own code
  makes none, since every `put` follows a `take`. -/
def Step : RefOp → List Value → State → State → Value → Prop
  | .make k, vs, s, t, r =>
    ∃ v, Args k vs v ∧ v.IsObject ∧ s.allocate (k.object v) = (t, r)
  | .get, vs, s, t, r =>
    ∃ σ α w a o n, vs = [σ, α, .heap a, w] ∧ s.heap a = some o ∧
      o.header.references = .singleThreaded n ∧ o.payload = .ref (some r) ∧
      Increment r 1 true false s t
  | .swap, vs, s, t, r =>
    ∃ σ α w a v, vs = [σ, α, .heap a, v, w] ∧ v.IsObject ∧ r.IsObject ∧
      Writes a (some r) (some v) s t
  | .take, vs, s, t, r =>
    ∃ σ α w a, vs = [σ, α, .heap a, w] ∧ r.IsObject ∧ Writes a (some r) none s t
  | .put, vs, s, t, r =>
    ∃ σ α w a v, vs = [σ, α, .heap a, v, w] ∧ v.IsObject ∧ r = .tagged 0 ∧
      Writes a none (some v) s t

theorem Step.reads {op : RefOp} {vs s t r} (step : op.Step vs s t r) (x : FVarId) :
    t.read x = s.read x := by
  cases op with
  | make k =>
    obtain ⟨_, -, -, eq⟩ := step
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    rfl
  | get =>
    obtain ⟨_, _, _, _, _, _, -, -, -, -, inc⟩ := step
    exact inc.preserves_read _ _ _ _ _ _ x
  | swap | put =>
    obtain ⟨_, _, _, _, _, -, -, -, _, _, -, -, -, rfl⟩ := step
    rfl
  | take =>
    obtain ⟨_, _, _, _, -, -, _, _, -, -, -, rfl⟩ := step
    rfl

theorem Step.unique {op : RefOp} {vs s t u r q} (left : op.Step vs s t r)
    (right : op.Step vs s u q) : t = u ∧ r = q := by
  cases op with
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
    obtain ⟨_, _, _, _, _, rfl, -, -, write⟩ := left
    obtain ⟨_, _, _, _, _, eq, -, -, write'⟩ := right
    cases eq
    exact (write.unique write').imp_right Option.some.inj
  | take =>
    obtain ⟨_, _, _, _, rfl, -, write⟩ := left
    obtain ⟨_, _, _, _, eq, -, write'⟩ := right
    cases eq
    exact (write.unique write').imp_right Option.some.inj
  | put =>
    obtain ⟨_, _, _, _, _, rfl, -, rfl, write⟩ := left
    obtain ⟨_, _, _, _, _, eq, -, rfl, write'⟩ := right
    cases eq
    exact ⟨(write.unique write').1, rfl⟩

/-- Every allocation steps on every object argument. -/
theorem make_step (k : CellKind) {vs v} (args : Args k vs v) (hv : v.IsObject) (s : State) :
    Step (.make k) vs s (s.allocate (k.object v)).1 (.heap s.next) :=
  ⟨v, args, hv, rfl⟩

/-- Every single-threaded reference with an object value has its swap, on every object argument. -/
theorem swap_step (σ α w : Value) {s : State} {a : Address} {o : HeapObject} {n : Nat} {v r : Value}
    (found : s.heap a = some o) (single : o.header.references = .singleThreaded n)
    (payload : o.payload = .ref (some r)) (old : r.IsObject) (new : v.IsObject) :
    Step .swap [σ, α, .heap a, v, w] s
      (s.replaceObject a { o with payload := .ref (some v) }) r :=
  ⟨σ, α, w, a, v, rfl, new, old, o, n, found, single, payload, rfl⟩

/-- **A take and a put are an update of the reference**: after the `take` the `put` of any object has
its step, and together they replace the value, as `ST.Ref.modify` does. -/
theorem take_put_step (σ α w w' : Value) {s : State} {a : Address} {o : HeapObject} {n : Nat}
    {v r : Value} (found : s.heap a = some o) (single : o.header.references = .singleThreaded n)
    (payload : o.payload = .ref (some r)) (old : r.IsObject) (new : v.IsObject) :
    ∃ empty, Step .take [σ, α, .heap a, w] s empty r ∧
      ∃ t, Step .put [σ, α, .heap a, v, w'] empty t (.tagged 0) ∧
        t.heap a = some { o with payload := .ref (some v) } := by
  refine ⟨_, ⟨σ, α, w, a, rfl, old, o, n, found, single, payload, rfl⟩, _,
    ⟨σ, α, w', a, v, rfl, new, rfl, _, n, Heap.insert_self .., single, rfl, rfl⟩,
    Heap.insert_self ..⟩

def table : CallTable RefOp := ⟨name, symbol, dropped, Step, name_inj⟩

end RefOp
end CertiLean.Source.Model
