/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.ForeignOp
public import CertiLean.Source.Claim.RuntimeTable

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-! # Call relations for counted bodies -/

@[expose] public section

namespace CertiLean.Source.Model

open Lean CertiLean.Runtime

/-- Counted calls include all the deterministic tables and the foreign calls, whose steps are relations:
the system chooses the answer. Determinism of the tables is independent of these relations. Each
foreign call is a family of its own. The names of a family, its C functions and the arguments that
its calls drop do not depend on the answers that the runtime can give or on the other threads. Only its steps do
(`CallFamily.table`). -/
inductive CallFamily where
  | fixed (kind : RuntimeTable)
  | foreign (op : ForeignOp)
  deriving DecidableEq

namespace CallFamily

def kinds : List CallFamily := RuntimeTable.kinds.map fixed ++ ForeignOp.all.map foreign

theorem mem_kinds (kind : CallFamily) : kind ∈ kinds := by
  cases kind with
  | fixed k => exact List.mem_append_left _ (List.mem_map_of_mem k.mem_kinds)
  | foreign op => exact List.mem_append_right _ (List.mem_map_of_mem op.mem_all)

def Op : CallFamily → Type
  | .fixed k => k.Op
  | .foreign _ => Unit

/-- The Lean constant of an operation. -/
def name : (kind : CallFamily) → kind.Op → Name
  | .fixed k => k.table.name
  | .foreign op => fun _ => op.1.name

/-- The C function of an operation. -/
def symbol : (kind : CallFamily) → kind.Op → String
  | .fixed k => k.table.symbol
  | .foreign op => fun _ => op.1.symbol

/-- The parameters that the C call of an operation drops. -/
def dropped : (kind : CallFamily) → kind.Op → List Bool
  | .fixed k => k.table.dropped
  | .foreign op => fun _ => op.1.dropped

/-- The step of the calling thread alone, where the foreign calls have the answers `gives`. -/
def OwnStep (gives : ForeignAnswers) :
    (kind : CallFamily) → kind.Op → List Value → State → State → Value → Prop
  | .fixed k => k.table.Step
  | .foreign op => fun _ => op.1.Step gives

/-- **The calls at which other threads act**: the calls on a promise, those that wait for a task, the reads and
writes of a reference, and the foreign calls that read the state of a task, start one or return a promise. These
are the calls that read or write a word which another thread can change (`Change`), or that give work to another
thread.

Between two such calls the calling thread reads no word that a change writes, except the count of an object. So a
change that happens there has the same effect at the next such call. docs/TRUST.md says why this is so for the
counts. -/
def concurrent : (kind : CallFamily) → kind.Op → Bool
  | .fixed .promises => fun _ => true
  | .fixed .waits => WaitOp.waits
  | .fixed .refs => RefOp.accesses
  | .fixed _ => fun _ => false
  | .foreign op => fun _ => op.1.concurrent

/-- **The source step of an operation**, where the foreign calls have the answers `gives`. A call at which other
threads act is one of the interleavings `gives.others`: the step of the calling thread with their changes before and
after it. -/
def Step (gives : ForeignAnswers) (kind : CallFamily) (op : kind.Op) (values : List Value) (s t : State)
    (result : Value) : Prop :=
  match kind.concurrent op with
  | true => Beside (gives.others (kind.symbol op)) (kind.OwnStep gives op) values s t result
  | false => kind.OwnStep gives op values s t result

/-- The step of the calling thread is one of the call, when this thread can be alone there. -/
theorem Step.of_own {gives : ForeignAnswers} {kind : CallFamily} {op : kind.Op} {values : List Value}
    {s t : State} {result : Value} (alone : ∀ x : Interleaving, x.Alone → gives.others (kind.symbol op) x)
    (own : kind.OwnStep gives op values s t result) : kind.Step gives op values s t result := by
  unfold Step
  split
  · exact .of_own alone own
  · exact own

/-- **Every step of a call is an interleaving**: one without a change, or one of `gives.others`. -/
theorem Step.beside {gives : ForeignAnswers} {kind : CallFamily} {op : kind.Op} {values : List Value}
    {s t : State} {result : Value} (step : kind.Step gives op values s t result) :
    Beside (fun x => x.Alone ∨ gives.others (kind.symbol op) x) (kind.OwnStep gives op) values s t result := by
  unfold Step at step
  split at step
  · obtain ⟨x, given, rest⟩ := step
    exact ⟨x, .inr given, rest⟩
  · exact .of_own (fun _ => .inl) step

/-- A step of a call at which other threads act is one of `gives.others`. -/
theorem Step.of_concurrent {gives : ForeignAnswers} {kind : CallFamily} {op : kind.Op} {values : List Value}
    {s t : State} {result : Value} (acts : kind.concurrent op = true) (step : kind.Step gives op values s t result) :
    Beside (gives.others (kind.symbol op)) (kind.OwnStep gives op) values s t result := by
  unfold Step at step
  rwa [acts] at step

/-- At a call where no other thread acts there is the step of the calling thread alone. -/
theorem Step.own {gives : ForeignAnswers} {kind : CallFamily} {op : kind.Op} {values : List Value}
    {s t : State} {result : Value} (alone : kind.concurrent op = false)
    (step : kind.Step gives op values s t result) : kind.OwnStep gives op values s t result := by
  unfold Step at step
  rwa [alone] at step

/-- The table of a family, where the foreign calls have the answers `gives` and the interleavings with other threads are
those of `gives.others`. -/
def table (kind : CallFamily) (gives : ForeignAnswers) : CallTable kind.Op where
  name := kind.name
  symbol := kind.symbol
  dropped := kind.dropped
  Step := kind.Step gives
  name_inj := by
    cases kind with
    | fixed k => exact k.table.name_inj
    | foreign => exact fun _ => rfl

def all : (kind : CallFamily) → List kind.Op
  | .fixed k => k.all
  | .foreign _ => [()]

theorem mem_all (kind : CallFamily) (op : kind.Op) : op ∈ kind.all := by
  cases kind with
  | fixed k => exact k.mem_all op
  | foreign => exact List.mem_singleton.mpr rfl

section
attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq

/-- No foreign call has a name of an earlier layer. -/
private theorem foreign_outside (op : ForeignOp) : op.1.name ∉ primNames ++ (ArrayOp.all.map ArrayOp.name ++
    (NatCallOp.all.map NatCallOp.name ++ ([ExactOp.nat.name, ExactOp.int.name] ++ [``ByteArray.mk]))) :=
  of_decide_eq_true (ForeignOp.check (p := fun c => decide (c.name ∉ _)) (by decide +kernel) op)

theorem name_outside (kind : CallFamily) (op : kind.Op) :
    kind.name op ∉ primNames ∧ kind.name op ∉ ArrayOp.all.map ArrayOp.name ∧
    kind.name op ∉ NatCallOp.all.map NatCallOp.name ∧
    kind.name op ∉ [ExactOp.nat.name, ExactOp.int.name] ∧
    kind.name op ≠ ``ByteArray.mk := by
  cases kind with
  | fixed k => exact k.name_outside op
  | foreign row =>
    have h := foreign_outside row
    simp only [List.mem_append, not_or] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun same => h.2.2.2.2 (List.mem_singleton.mpr same)⟩

private theorem distinct (k : RuntimeTable) (x : k.Op) (y : ForeignOp) :
    k.table.name x ≠ y.1.name := by
  have h : ∀ f ∈ k.all.map k.table.name, f ∉ foreignCalls.map (·.name) := by
    cases k <;> decide +kernel
  intro eq
  exact h _ (List.mem_map_of_mem (k.mem_all x)) (eq.symm ▸ List.mem_map_of_mem y.2)

theorem same_step_of_name {gives : ForeignAnswers} {a b : CallFamily} {x : a.Op} {y : b.Op}
    (same : a.name x = b.name y) :
    a.symbol x = b.symbol y ∧ a.dropped x = b.dropped y ∧ a.Step gives x = b.Step gives y := by
  rcases a with a | a <;> rcases b with b | b
  · rcases RuntimeTable.same_table_of_name same with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases a.table.name_inj same
      exact ⟨rfl, rfl, rfl⟩
    · obtain rfl : ByteWriteOp.read x = y := ByteWriteOp.name_inj same
      exact ⟨rfl, rfl, rfl⟩
    · obtain rfl : ByteWriteOp.read y = x := ByteWriteOp.name_inj same.symm
      exact ⟨rfl, rfl, rfl⟩
  · exact absurd same (distinct _ x _)
  · exact absurd same.symm (distinct _ y _)
  · cases ForeignOp.row_eq same
    exact ⟨rfl, rfl, rfl⟩

/-- A call at this name in the earlier layers must already come from the primitive calls. -/
theorem call_of_withExacts (kind : CallFamily) {p : Primitives} {op : kind.Op} {f : Name}
    (named : f = kind.name op) {vs : List Value} {s s' : State} {r : Value}
    (call : (p.withArrayCalls.withNatCalls.withTable ExactOp.table).call f vs s s' r) :
    p.call f vs s s' r := by
  subst f
  have out := kind.name_outside op
  exact RuntimeTable.call_of_outside out.2.1 out.2.2.1 out.2.2.2.1 call

end

/-- The operation of a name. The names of a family are the same for all answers. -/
def ofName? (kind : CallFamily) (name : Name) : Option kind.Op :=
  RuntimeTable.lookup? (kind.table .none) kind.all name

theorem name_of_ofName? {kind : CallFamily} {name : Name} {op : kind.Op}
    (found : kind.ofName? name = some op) : kind.name op = name :=
  RuntimeTable.lookup_name (t := kind.table .none) found

end CallFamily

/-- One operation in a checked call, including foreign calls. -/
structure FamilyOp where
  kind : CallFamily
  op : kind.Op

end CertiLean.Source.Model
