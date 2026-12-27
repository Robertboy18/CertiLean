/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Objects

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
