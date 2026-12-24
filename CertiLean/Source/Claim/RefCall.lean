/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Source.Claim.ArrayCall

/-! # Single-owner reference reads and allocation of runtime cells -/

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
    | .ref => .ref v
    | .finished => .task (.finished v)⟩

theorem CellKind.valid (k : CellKind) {v : Value} (hv : v.IsObject) :
    (k.object v).Valid RuntimeLimits.lean64 := by
  cases k <;> simp [object, tag, HeapObject.Valid, RefCount.Live, optionalObjectValue,
    TaskState.Valid, hv]

inductive RefOp where
  | make (k : CellKind)
  | get
  deriving DecidableEq

namespace RefOp

def all : List RefOp :=
  [.make .delayed, .make .forced, .make .ref, .make .finished, .get]

theorem mem_all (op : RefOp) : op ∈ all := by
  cases op with
  | make k => cases k <;> decide
  | get => decide

def name : RefOp → Name
  | .make .delayed => ``Thunk.mk
  | .make .forced => ``Thunk.pure
  | .make .ref => ``ST.Prim.mkRef
  | .make .finished => ``Task.pure
  | .get => ``ST.Prim.Ref.get

def symbol : RefOp → String
  | .make .delayed => "lean_mk_thunk"
  | .make .forced => "lean_thunk_pure"
  | .make .ref => "lean_st_mk_ref"
  | .make .finished => "lean_task_pure"
  | .get => "lean_st_ref_get"

def dropped : RefOp → List Bool
  | .make .ref | .get => [true, true, false, true]
  | _ => [true, false]

theorem name_inj {op op' : RefOp} (h : op.name = op'.name) : op = op' := by
  cases op with
  | make k =>
    cases op' with
    | make l => cases k <;> cases l <;> first | rfl | contradiction
    | get => cases k <;> contradiction
  | get =>
    cases op' with
    | make l => cases l <;> contradiction
    | get => rfl

/-- The state token and type arguments disappear at the C boundary. -/
def Args (k : CellKind) (vs : List Value) (v : Value) : Prop :=
  match k with
  | .ref => ∃ σ α w, vs = [σ, α, v, w]
  | _ => ∃ α, vs = [α, v]

/-- A read borrows a single-threaded reference, which may have several aliases.
Persistent and multi-threaded cells do not step. -/
def Step : RefOp → List Value → State → State → Value → Prop
  | .make k, vs, s, t, r =>
    ∃ v, Args k vs v ∧ v.IsObject ∧ s.allocate (k.object v) = (t, r)
  | .get, vs, s, t, r =>
    ∃ σ α w a o n, vs = [σ, α, .heap a, w] ∧ s.heap a = some o ∧
      o.header.references = .singleThreaded n ∧ o.payload = .ref r ∧
      Increment r 1 true false s t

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

/-- Every allocation steps on every object argument. -/
theorem make_step (k : CellKind) {vs v} (args : Args k vs v) (hv : v.IsObject) (s : State) :
    Step (.make k) vs s (s.allocate (k.object v)).1 (.heap s.next) :=
  ⟨v, args, hv, rfl⟩

def table : CallTable RefOp := ⟨name, symbol, dropped, Step, name_inj⟩

end RefOp
end CertiLean.Source.Model
