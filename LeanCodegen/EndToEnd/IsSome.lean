/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.IsSome.Source
import LeanCodegen.Tactic.Codegen.Certificate

/-!
# End to end: `isSome'` on `Option UInt32`

`isSome' : Option UInt32 → UInt32` returns `1` on `some _` and `0` on
`none`. Lean 4.35 compiles it to the impure LCNF body `code`,
`cases x.1 | none => let _x.2 := 0; return _x.2 | some => let _x.3 := 1;
return _x.3` on a borrowed `tobj` parameter, and Lean's C emitter turns it
into a function that branches on `lean_obj_tag(x_1) == 0`.
`certify_codegen isSome'` in `EndToEnd.IsSome.Source` certifies that C code:
`checked` is the CompCert program `isSome'.codegen.program` assembled from
the C file, and `lowered.function` the Clight function
`isSome'.codegen.function` it defines for `isSome'`.

`execution` is the closed theorem: for every base runtime interface `base`,
every primitive set each of whose literal steps is a step of the concrete
literal relation, every `o : Option UInt32` and initial memory, and every
source execution of the body from the entry state binding the parameter to the
source representation `(objectSource o).2` of `o`, the Clight function, called
on the C representation `(objectArgument initialMemory o).2` from the memory
`(objectArgument initialMemory o).1` in the concrete model with the runtime
`IsScalarRuntimeLayer.extend base`, runs to a state related to the same
source result by `ResultRelation`. It is
`isSome'.codegen.refines` with the generated body and parameter replaced by
the transcribed ones (`code_eq`, `parameter_eq`). `Source.IsSome.isSome_clight`
composes it with the source run of the definition of `isSome'`: the call
returns `isSome' o`. For `some n` the argument memory is the image of
`lean_alloc_ctor(1, 1, 0)` on the `LEAN_MIMALLOC` runtime followed by the
store of the field: a fresh 16-byte block holding the reference count 1 at
offset 0, the header word `0x01010010` (`m_tag = 1`, `m_other = 1`,
`m_cs_sz = 16`) at offset 4, and `lean_box(n)` at offset 8
(`exists_objectArgument_allocation`).

This module is not a hand simulation: it restates the certificate that
`lake exe certify` generates (`isSome'.codegen.refines`,
`isSome'.codegen.returns`, fragment `objectTag`), which exists only in
certify's environment, as a library constant, and adds the source run.
-/

namespace LeanCodegen.EndToEnd.IsSome

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/-- The internalized declaration of `isSome'` has the body `code`. -/
codegen_certificate value_eq

/-- The CompCert program assembled from the C file Lean emits for `isSome'`:
`isSome'.codegen.program`. -/
noncomputable abbrev checked : CheckedProgram := isSome'.codegen.program

/-- The lowered C definition of `isSome'` in the C file, whose Clight function
`lowered.function` is `isSome'.codegen.function`. -/
noncomputable abbrev lowered : ToClight.LoweredFunction := isSome'.codegen.input.lowered

/-- The source state binding the parameter of `isSome'` to the source
representation `(objectSource o).2` of `o`. -/
def entryState (o : Option UInt32) : LeanCodegen.Runtime.State :=
  (objectSource o).1.write parameter.fvarId (objectSource o).2

/-- The generated body is the transcribed one. -/
theorem code_eq : isSome'.codegen.code = code := by kernel_rfl

/-- The generated parameter is the transcribed one. -/
theorem parameter_eq : isSome'.codegen.parameter = parameter := by kernel_rfl

/--
**The generated C function of `isSome'` refines its impure LCNF body.**

`lowered.function` is the Clight function that the complete program
`checked`, assembled from the C file Lean emits for `isSome'`, defines for
it. `ObjectRefines` with the contract `ObjectTagContract`: for every base
runtime interface `base`, every primitive set each of whose literal steps is a
step of the concrete literal relation (`LiteralRefinement`), every choice of
the projection-helper identifiers, every `o : Option UInt32`, initial memory
and continuation, and every source execution of the body from the entry state
`entryState o` binding the parameter to the source representation
`(objectSource o).2` of `o`, the call of that function on the C
representation `(objectArgument initialMemory o).2` of `o`, from the memory
`(objectArgument initialMemory o).1` (for `some n`, a fresh 16-byte block with
reference count 1, header word `0x01010010` and field `lean_box(n)`), in the
concrete Clight model
`clightModel checked (IsScalarRuntimeLayer.extend base)` takes Clight steps
to a state related to the same source result by
`ResultRelation`: the returned C value represents the returned
source value, and the final memory is related to the final source state. It is
`isSome'.codegen.refines` at the transcribed body and parameter.
-/
theorem execution : ObjectRefines checked lowered.function parameter code ObjectTagContract := by
  rw [← code_eq, ← parameter_eq]
  exact isSome'.codegen.refines

end LeanCodegen.EndToEnd.IsSome
