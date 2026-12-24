/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Source.Claim.RuntimeTable
import CertiLean.Source.Claim.FreshAnswer

/-! # Call relations for counted bodies -/

namespace CertiLean.Source.Model

open Lean CertiLean.Runtime

/-- Counted calls include all the deterministic tables and a separate relation for
system answers. Determinism of the original tables is independent of that relation. -/
inductive CallFamily where
  | fixed (kind : RuntimeTable)
  | answers
  deriving DecidableEq

namespace CallFamily

def kinds : List CallFamily := RuntimeTable.kinds.map fixed ++ [.answers]

theorem mem_kinds (kind : CallFamily) : kind ∈ kinds := by
  cases kind with
  | fixed k => exact List.mem_append_left _ (List.mem_map_of_mem k.mem_kinds)
  | answers => simp [kinds]

def Op : CallFamily → Type
  | .fixed k => k.Op
  | .answers => AnswerOp

def table : (kind : CallFamily) → CallTable kind.Op
  | .fixed k => k.table
  | .answers => AnswerOp.table

def all : (kind : CallFamily) → List kind.Op
  | .fixed k => k.all
  | .answers => AnswerOp.all

theorem mem_all (kind : CallFamily) (op : kind.Op) : op ∈ kind.all := by
  cases kind with
  | fixed k => exact k.mem_all op
  | answers => exact AnswerOp.mem_all op

section
attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq

theorem name_outside (kind : CallFamily) (op : kind.Op) :
    kind.table.name op ∉ primNames ∧ kind.table.name op ∉ ArrayOp.all.map ArrayOp.name ∧
    kind.table.name op ∉ NatCallOp.all.map NatCallOp.name ∧
    kind.table.name op ∉ [ExactOp.nat.name, ExactOp.int.name] ∧
    kind.table.name op ≠ ``ByteArray.mk := by
  cases kind with
  | fixed k => exact k.name_outside op
  | answers => change AnswerOp at op; cases op <;> decide +kernel

private theorem distinct (k : RuntimeTable) (x : k.Op) (y : AnswerOp) :
    k.table.name x ≠ AnswerOp.name y := by
  have h : ∀ f ∈ k.all.map k.table.name, f ∉ AnswerOp.all.map AnswerOp.name := by
    cases k <;> decide +kernel
  intro eq
  exact h _ (List.mem_map_of_mem (k.mem_all x)) (eq.symm ▸ List.mem_map_of_mem (AnswerOp.mem_all y))

theorem same_step_of_name {a b : CallFamily} {x : a.Op} {y : b.Op}
    (same : a.table.name x = b.table.name y) :
    a.table.symbol x = b.table.symbol y ∧ a.table.dropped x = b.table.dropped y ∧
      a.table.Step x = b.table.Step y := by
  cases a <;> cases b
  · exact RuntimeTable.same_step_of_name same
  · exact absurd same (distinct _ x y)
  · exact absurd same.symm (distinct _ y x)
  · cases AnswerOp.table.name_inj same
    exact ⟨rfl, rfl, rfl⟩

/-- A call at this name in the earlier layers must already come from the primitive calls. -/
theorem call_of_withExacts (kind : CallFamily) {p : Primitives} {op : kind.Op} {f : Name}
    (named : f = kind.table.name op) {vs : List Value} {s s' : State} {r : Value}
    (call : (p.withArrayCalls.withNatCalls.withTable ExactOp.table).call f vs s s' r) :
    p.call f vs s s' r := by
  subst f
  have out := kind.name_outside op
  exact RuntimeTable.call_of_outside out.2.1 out.2.2.1 out.2.2.2.1 call

def ofName? (kind : CallFamily) (name : Name) : Option kind.Op :=
  RuntimeTable.lookup? kind.table kind.all name

end

theorem name_of_ofName? {kind : CallFamily} {name : Name} {op : kind.Op}
    (found : kind.ofName? name = some op) : kind.table.name op = name := by
  exact RuntimeTable.lookup_name (t := kind.table) found

end CallFamily

/-- One operation in a checked call, including calls with a system answer. -/
structure FamilyOp where
  kind : CallFamily
  op : kind.Op

end CertiLean.Source.Model
