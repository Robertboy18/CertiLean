/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.OpenCalls.Interface

/-!
# Supplying some of the imports of a checked caller

The declaration at each index fixes the prototype. A `Provider` pairs an
implementation with its proof for that declaration. An `Assignment` can
supply any subset of the indices. Only the remaining indices need an
implementation and proof from the client.

Use `assignment.install rest` and `assignment.agreement rest ok` as the
implementation and agreement arguments of a generated `refines` theorem.
Its runtime must still include every contract, including those of the
provided operations. The source uses the very same implementations.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls

/-- A provider for an exact declaration, at the caller's origin. -/
structure Provider (origin : BlockAllocation) (item : Import) where
  implementation : Implementation
  agrees : Agrees origin item implementation

/-- Package any agreement proof, including those for address reads
and scalar operations, for use at its declared index. -/
def Agrees.provider {origin : BlockAllocation} {item : Import} {impl : Implementation}
    (proof : Agrees origin item impl) : Provider origin item :=
  ⟨impl, proof⟩

/-- A partial assignment of proved providers to a checked interface. -/
structure Assignment (i : Imports) (origin : BlockAllocation) where
  get : ∀ op : i.Index, Option (Provider origin (i.get op))

namespace Assignment

variable {i : Imports} {origin : BlockAllocation}

/-- Start with every slot open. -/
def empty (i : Imports) (origin : BlockAllocation) : Assignment i origin :=
  ⟨fun _ => none⟩

variable (assignment : Assignment i origin)

/-- Supply one index without changing any other operation. -/
def insert (op : i.Index) (provider : Provider origin (i.get op)) : Assignment i origin :=
  ⟨fun j => if h : j = op then some (h.symm ▸ provider) else assignment.get j⟩

@[simp] theorem get_insert (op : i.Index) (p : Provider origin (i.get op)) :
    (assignment.insert op p).get op = some p := by
  simp [insert]

theorem get_insert_of_ne {j op : i.Index} (different : j ≠ op) (p : Provider origin (i.get op)) :
    (assignment.insert op p).get j = assignment.get j := by
  simp [insert, different]

/-- A slot the client has left open. Only external slots use the supplied implementation. -/
abbrev Missing := {op : i.Index // assignment.get op = none}

variable (rest : assignment.Missing → Implementation)

/-- Use the supplied implementation at each filled slot. The client
cannot replace it when providing the remaining operations. -/
def install (op : i.Index) : Implementation :=
  match h : assignment.get op with
  | some p => p.implementation
  | none => rest ⟨op, h⟩

theorem install_provided {op : i.Index} {p : Provider origin (i.get op)}
    (given : assignment.get op = some p) :
    assignment.install rest op = p.implementation := by
  unfold install
  split
  · rename_i q h
    cases Option.some.inj (h.symm.trans given)
    rfl
  · rename_i h
    cases given.symm.trans h

@[simp] theorem install_missing (op : assignment.Missing) :
    assignment.install rest op.1 = rest op := by
  unfold install
  split
  · rename_i _ h
    cases op.2.symm.trans h
  · rfl

/-- The provider proofs discharge their slots for every checked caller.
No agreement hypothesis is needed for an index filled by `insert`. -/
theorem agreement (ok : ∀ op : assignment.Missing, (i.get op.1).header? = none →
    Agrees origin (i.get op.1) (rest op)) :
    i.Agreement origin (assignment.install rest) := by
  intro op ext
  cases h : assignment.get op with
  | some p =>
    rw [assignment.install_provided rest h]
    exact p.agrees
  | none =>
    rw [assignment.install_missing rest ⟨op, h⟩]
    exact ok ⟨op, h⟩ ext

end Assignment

end CertiLean.CompCert.V318.Concrete.Runtime.OpenCalls
