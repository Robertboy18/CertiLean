/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.ExprCache.Body

/-!
# Reading a computed field from a represented expression

The heap invariant is the existing byte-for-byte scalar representation
of a constructor. The source representation of an expression includes
the computed field stored by its constructor. This is a projection
theorem. Computing the cache from the children is a separate obligation.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ExprCache

open CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC

/-- The source and target scalar areas of every constructor agree.
No relation is needed on the scalar areas of non-constructors. -/
def scalarArea (o : CertiLean.Runtime.HeapObject) (m : Memory.State) (block : Block) : Prop :=
  ∀ fields words area, o.payload = .constructor fields words area →
    ConstructorScalarRelation fields words area m block

def tie : Tie := fun _ _ => ObjectsTie scalarArea

theorem stable : ObjectsTie.Stable scalarArea :=
  fun _ _ _ _ held same fs ws bs shape => (held fs ws bs shape).ofAgreesAt same

theorem keeps : KeepsPreserveTarget (ObjectsTie scalarArea) :=
  fun relation extension preserved tied =>
    ObjectsTie.preserveTarget stable relation tied preserved extension

/-- This is precisely the existing scalar heap relation, with the binders
in the order used by the header rows. -/
theorem scalar_iff {w : BlockAllocation} {s : CertiLean.Runtime.State} {m : Memory.State} :
    ObjectsTie scalarArea w s m ↔ EmbeddedConstructorScalarHeapRelation w.embedding s.heap m :=
  ⟨fun held a o fs ws bs found => held a o found fs ws bs,
    fun held a o found fs ws bs => held a o fs ws bs found⟩

/-- All represented expressions, keeping the source heap unchanged. -/
def step : Step :=
  fun args s t result => ∃ e : Lean.Expr, ∃ v, args = [v] ∧ Represents.Is s e v ∧
    t = s ∧ result = .scalar (.uint64 e.data)

theorem within : step.Within (.calls Lean.Expr.data) := by
  rintro _ _ _ _ _ ⟨e, v, rfl, represented, rfl, rfl⟩
  exact ⟨e, v, [], rfl, represented, rfl, rfl⟩

variable {p : CheckedProgram} {rt : Runtime.Interface} {m : Memory.State}
  {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop} {w : BlockAllocation}
  {s : CertiLean.Runtime.State}

/-- The first eight scalar bytes, starting at the end of the variable
number of object slots, restore the cached word. Extra bytes do not
affect the load. -/
theorem load {a : CertiLean.Runtime.Address} {obj : CertiLean.Runtime.HeapObject}
    {fields : List SourceValue} {rest : List UInt8} {d : Lean.Expr.Data}
    (held : ObjectsTie scalarArea w s m)
    (found : s.heap a = some obj)
    (payload : obj.payload = .constructor fields [] (bytes d ++ rest)) :
    m.load .int64 (w.embedding a) (Int.ofNat (8 + 8 * fields.length)) = some (.long d) := by
  have stored : (CertiLean.Runtime.Scalar.uint64 d).storedBytes? .little = some (bytes d) := rfl
  have slice : (bytes d ++ rest).take (bytes d).length = bytes d := List.take_left
  exact (scalar_iff.mp held).scalarProjectionLoad (wordIndex := fields.length) (offset := 0)
    (blocks := w.embedding) (fieldType := .uint64)
    (.constructor found payload rfl rfl stored (by simp) slice) rfl (.uint64 d) (by decide)

/-- The count used in the multiplication is recovered from `m_other`
in the concrete header. It is not supplied by the caller. -/
theorem project {arg : CertiLean.Runtime.Value} {e : Lean.Expr} {value : Value}
    (program : code.In p) (relation : AllocationStateRelation ids reserved w s m)
    (held : ObjectsTie scalarArea w s m) (represented : Represents.Is s e arg)
    (related : w.ValueRelation arg value) :
    Reads p rt m code.function [value] (.long e.data) := by
  obtain ⟨a, obj, fields, rest, rfl, found, _, _, payload⟩ := represented
  obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
  have shape := relation.constructors _ _ _ _ _ found payload
  have good := relation.sourceWellFormed.validObjects _ _ found
  rw [CertiLean.Runtime.HeapObject.Valid, payload] at good
  obtain ⟨_, _, count, _, _, _⟩ := good
  have header := shape.headerRead.headerWordRead
  rw [count] at header
  exact reads program shape.layout.validBlock
    (objectFields_length_lt_of_wellFormed relation.sourceWellFormed _ _ _ _ _ found payload)
    header (load held found payload)

end CertiLean.Tactic.Header.Inline.ExprCache
