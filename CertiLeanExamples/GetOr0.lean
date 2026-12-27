/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all CertiLeanExamples.GetOr0.Source
public import CertiLeanExamples.GetOr0.Source
public import CertiLean.Tactic.Certify.Certificate

/-!
# End to end: `getOr0` on a borrowed `Option UInt32`

`getOr0 : Option UInt32 → UInt32` returns the field of `some x` and `0` on
`none`. Lean 4.37 compiles it to the impure LCNF body `code`,
`cases o.1 | none => let _x.2 := 0; return _x.2 | some => let val.3 :=
oproj[0] o.1; let _x.4 := unbox val.3; return _x.4` on a borrowed `tobj`
parameter, and Lean's C emitter turns it into a function that branches on
`lean_obj_tag(v_o_1_) == 0` and in the `else` branch calls
`lean_ctor_get(v_o_1_, 0)` and `lean_unbox_uint32`.
`certilean getOr0` in `CertiLeanExamples.GetOr0.Source` certifies that C code:
`checked` is the CompCert program `getOr0.certified.program` assembled from the
C file, and `lowered.function` the Clight function `getOr0.certified.function`
it defines for `getOr0`.

`execution` is the closed theorem: for every base runtime interface `base`,
every primitive set each of whose literal steps is a step of the concrete
literal relation and whose box and unbox steps are steps of the concrete
boxing relations, every `o : Option UInt32` and initial memory, and every
source execution of the body from the entry state binding the parameter to
the source representation `(objectSource o).2` of `o`, the Clight function,
called on the C representation `(objectArgument initialMemory o).2` from the
memory `(objectArgument initialMemory o).1` in the concrete model with the
runtime `IsScalarRuntimeLayer.extend base`, runs to a state related to the
same source result by `ResultRelation` at the generated-main
projection identifiers. It is `getOr0.certified.refines` (contract
`ObjectFieldContract`) with the generated body and parameter replaced by the
transcribed ones (`code_eq`, `parameter_eq`).
`Source.GetOr0.getOr0_clight` composes it with the source run of the
definition of `getOr0`: the call returns `getOr0 o`, and discharges both
contracts for one primitive set.

This module is not a hand simulation: it restates the certificate that
`lake exe certify` generates (`getOr0.certified.refines`,
`getOr0.certified.returns`, fragment `objectField`), which exists only in
certify's environment, as a library constant, and adds the source run.
-/

@[expose] public section

namespace CertiLean.EndToEnd.GetOr0

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The internalized declaration of `getOr0` has the body `code`. -/
certilean_certificate value_eq

/-- The CompCert program assembled from the C file Lean emits for `getOr0`:
`getOr0.certified.program`. -/
noncomputable abbrev checked : CheckedProgram := getOr0.certified.program

/-- The lowered C definition of `getOr0` in the C file, whose Clight function
`lowered.function` is `getOr0.certified.function`. -/
noncomputable abbrev lowered : ToClight.LoweredFunction := getOr0.certified.input.lowered

/-- The source state binding the parameter of `getOr0` to the source
representation `(objectSource o).2` of `o`. -/
certilean_certificate entryState

/-- The generated body is the transcribed one. -/
theorem code_eq : getOr0.certified.code = code := by kernel_rfl

/-- The generated parameter is the transcribed one. -/
theorem parameter_eq : getOr0.certified.parameter = parameter := by kernel_rfl

/--
**The generated C function of `getOr0` refines its impure LCNF body.**

`lowered.function` is the Clight function that the complete program
`checked`, assembled from the C file Lean emits for `getOr0`, defines for
it. `ObjectRefines` with the contract `ObjectFieldContract`: for every base
runtime interface `base`, every primitive set each of whose literal steps is a
step of the concrete literal relation (`LiteralRefinement`) and each of whose
box and unbox steps is a step of the concrete boxing relations
(`BoxingRefinement`), at the generated-main projection identifiers, every
`o : Option UInt32`, initial memory and continuation, and every source
execution of the body from the entry state `entryState o` binding the
parameter to the source representation `(objectSource o).2` of `o`, the call
of that function on the C representation `(objectArgument initialMemory o).2`
of `o`, from the memory `(objectArgument initialMemory o).1` (for `some n`, a
fresh 16-byte block with reference count 1, header word `0x01010010` and field
`lean_box(n)`), in the concrete Clight model
`clightModel checked (IsScalarRuntimeLayer.extend base)` takes Clight steps
to a state related to the same source result by
`ResultRelation` at the generated-main projection identifiers:
the returned C value represents the returned source value, and the final
memory is related to the final source state. It is `getOr0.certified.refines`
at the transcribed body and parameter.
-/
theorem execution : ObjectRefines checked lowered.function parameter code ObjectFieldContract := by
  rw [← code_eq, ← parameter_eq]
  exact getOr0.certified.refines

end CertiLean.EndToEnd.GetOr0
