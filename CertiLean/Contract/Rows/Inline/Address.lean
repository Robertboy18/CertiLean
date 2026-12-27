/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Objects
public import CertiLean.Runtime.Header.Inline.UInt

import all Init.Util

/-!
# The LP64 address cast

`lean_ptr_addr` in Lean 4.37.0 (`lean.h`, line 3366) casts an object pointer to
`size_t`. In Clight a cast to a word of pointer width preserves the value. A
tagged immediate stays a word, and a heap address stays a block and offset.
In particular this rule never picks a numeric address for a block. Its result
only describes a run of the cast, with no assertion about pointer equality,
future allocations, or the value of an opaque Lean function.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Address

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.Runtime.Header.Inline
open ObjectBody (straight object size var)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-- The erased type argument has no parameter in the C body. -/
def code : Code where
  symbol := "lean_ptr_addr"
  function := straight size [(cName "a", object)] [] (.cast (var "a" object) size)
  dropped := [true, false]

/-- An address token is the immediate or the abstract heap address being
observed. The cast neither consumes the object nor changes the source state. -/
def observe : Step := fun arguments state finalState result =>
  ∃ type, arguments = [type, result] ∧ result.IsObject ∧ finalState = state

/-- The LP64 cast leaves a block and offset intact. In an integer
comparison Clight requires two numeric operands, even for equality.
This applies to every memory and to both positions of the heap pointer. -/
theorem wordComparison {M : Type} (ctx : Scalar.Context M) (m : M)
    (cmp : Scalar.Comparison) (b : Block) (ofs : Offset) (x : Value) :
    let size := UIntHeaderClight.Width.usize.type
    Scalar.compare ctx cmp (.pointer b ofs) size x size m = none ∧
    Scalar.compare ctx cmp x size (.pointer b ofs) size m = none := by
  cases cmp <;> cases x <;> exact ⟨rfl, rfl⟩

/-- The cast of `lean_ptr_addr` succeeds, but the comparison of
`lean_usize_dec_eq` has no result on the token it produces. This holds
even if the other word is the very same pointer. -/
theorem heapEquality (p : CheckedProgram) (rt : Runtime.Interface)
    (m : Memory.State) (b : Block) (ofs : Offset) (x : Value) :
    let ptr := Value.pointer b ofs
    let model := clightModel p rt
    model.cast ptr ObjectBody.object ObjectBody.size m = some ptr ∧
    model.binary .equal ptr ObjectBody.size x ObjectBody.size m = none ∧
    model.binary .equal x ObjectBody.size ptr ObjectBody.size m = none :=
  ⟨rfl, wordComparison (Memory.scalarContext p.composites) m .equal b ofs x⟩

/-- At every continuation the LP64 cast preserves the representation, even
for symbolic addresses. It cannot produce the bits of an abstract block. -/
private theorem reads {program : CheckedProgram} {runtime : Runtime.Interface} {memory : Memory.State}
    {v : Value} (objectArg : ∀ m, (clightModel program runtime).cast v object object m = some v)
    (toSize : ∀ m, (clightModel program runtime).cast v object size m = some v)
    (word : ∀ m, (clightModel program runtime).cast v size size m = some v) :
    Reads program runtime memory code.function [v] v :=
  .of_body (show [cName "a"].Nodup from by decide +kernel) rfl rfl ⟨objectArg, trivial⟩ fun _ =>
    .sequence <| .next <| .return (.cast (.first ObjectBody.object_same) toSize) word

/-- Every LP64 representation of an object casts to itself. This applies
to any address translation and does not need an injectivity hypothesis. -/
theorem read_address {program : CheckedProgram} {runtime : Runtime.Interface}
    {memory : Memory.State} {blocks : SourceAddress → Block} {a : SourceValue}
    {v : Value} (arg : a.IsObject) (rep : ValueRelation blocks a v) :
    Reads program runtime memory code.function [v] v := by
  cases rep <;> first | exact reads (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) | cases arg

/-- The Clight body returns the observed address at every allocation and
every represented argument, including both heap objects and immediates. -/
@[inline_row ptrAddrUnsafe]
theorem refines : Refines (.given ``ptrAddrUnsafe observe) Untied code :=
  refines_of_reads untied_keeps (fun ⟨_, _, _, same⟩ => same)
    (by
      rintro program runtime ids ghost _ _ _ _ state _ result ⟨_, rfl, objectArg, rfl⟩
        reserved allocation memory values relation _ related
      cases related with
      | cons head rest =>
        cases rest
        exact ⟨_, read_address objectArg head.1, head⟩)
    (by simp [code])
    (Sample.covers (by decide +kernel) (by decide +kernel) Sample.untied
      ⟨[.tagged 0, .tagged 0], _, _, ⟨_, rfl, trivial, rfl⟩, by passes⟩)

end CertiLean.Tactic.Header.Inline.Address
