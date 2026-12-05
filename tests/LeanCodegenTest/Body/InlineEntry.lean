/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Main.Inline

/-!
# Entry of the one-parameter inline helpers from `Entry.unary_nonempty`

The per-helper entry theorems `Entry.unbox_nonempty`, `Entry.pointerTag_nonempty`,
`Entry.toCtor_nonempty`, `Entry.objectPointerData_nonempty`, `Entry.unboxUInt32_nonempty`,
`Entry.resultIsOk_nonempty` and `Entry.resultGetValue_nonempty` are retired. Each `example` below
is the statement of one of them, copied with its binders (the identifiers `ids` are an implicit
argument) and its conclusion, proved by the general theorem `Entry.unary_nonempty` at the helper,
with `rfl` for its parameter and variable lists and the by-value proof of its object-pointer
parameter type: the term that the callers of the helper use.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Entry

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain

/-- The statement of the retired `Entry.unbox_nonempty`: entry exists for the exact
`lean_unbox` helper. -/
example {ids : InlineHeaderClight.Identifiers}
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (value : Value)
    (initialMemory : Memory.State) :
    ∃ locals temps bodyMemory,
      Clight1FunctionEntry program runtime
        (Clight1Header.unboxFunction ids) [value]
        initialMemory locals temps bodyMemory :=
  unary_nonempty program runtime _ _ _ value initialMemory rfl rfl (.pointer _ _)

/-- The statement of the retired `Entry.pointerTag_nonempty`: entry exists for the exact
`lean_ptr_tag` helper. -/
example {ids : InlineHeaderClight.Identifiers}
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (value : Value)
    (initialMemory : Memory.State) :
    ∃ locals temps bodyMemory,
      Clight1FunctionEntry program runtime
        (Clight1Header.pointerTagFunction ids) [value]
        initialMemory locals temps bodyMemory :=
  unary_nonempty program runtime _ _ _ value initialMemory rfl rfl (.pointer _ _)

/-- The statement of the retired `Entry.toCtor_nonempty`: entry exists for the exact
`lean_to_ctor` helper. -/
example {ids : InlineHeaderClight.Identifiers}
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (value : Value)
    (initialMemory : Memory.State) :
    ∃ locals temps bodyMemory,
      Clight1FunctionEntry program runtime
        (Clight1Header.toCtorFunction ids) [value]
        initialMemory locals temps bodyMemory :=
  unary_nonempty program runtime _ _ _ value initialMemory rfl rfl (.pointer _ _)

/-- The statement of the retired `Entry.objectPointerData_nonempty`: entry exists for the exact
`lean_ctor_obj_cptr` helper. -/
example {ids : InlineHeaderClight.Identifiers}
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (value : Value)
    (initialMemory : Memory.State) :
    ∃ locals temps bodyMemory,
      Clight1FunctionEntry program runtime
        (Clight1Header.objectPointerDataFunction ids) [value]
        initialMemory locals temps bodyMemory :=
  unary_nonempty program runtime _ _ _ value initialMemory rfl rfl (.pointer _ _)

/-- The statement of the retired `Entry.unboxUInt32_nonempty`: entry exists for the exact
LP64 `lean_unbox_uint32` helper. -/
example {ids : InlineHeaderClight.Identifiers}
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (value : Value)
    (initialMemory : Memory.State) :
    ∃ locals temps bodyMemory,
      Clight1FunctionEntry program runtime
        (Clight1Header.unboxUInt32Function ids) [value]
        initialMemory locals temps bodyMemory :=
  unary_nonempty program runtime _ _ _ value initialMemory rfl rfl (.pointer _ _)

/-- The statement of the retired `Entry.resultIsOk_nonempty`: entry exists for the exact
`lean_io_result_is_ok` helper. -/
example {ids : InlineHeaderClight.Identifiers}
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (value : Value)
    (initialMemory : Memory.State) :
    ∃ locals temps bodyMemory,
      Clight1FunctionEntry program runtime
        (Clight1Header.resultIsOkFunction ids) [value]
        initialMemory locals temps bodyMemory :=
  unary_nonempty program runtime _ _ _ value initialMemory rfl rfl (.pointer _ _)

/-- The statement of the retired `Entry.resultGetValue_nonempty`: entry exists for the exact
`lean_io_result_get_value` helper. -/
example {ids : InlineHeaderClight.Identifiers}
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (value : Value)
    (initialMemory : Memory.State) :
    ∃ locals temps bodyMemory,
      Clight1FunctionEntry program runtime
        (Clight1Header.resultGetValueFunction ids) [value]
        initialMemory locals temps bodyMemory :=
  unary_nonempty program runtime _ _ _ value initialMemory rfl rfl (.pointer _ _)

end LeanCodegen.CompCert.V318.Concrete.Laws.GeneratedMain.Clight1Execution.Entry
