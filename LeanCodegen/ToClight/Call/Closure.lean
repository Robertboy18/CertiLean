/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.ToClight.Call.Ctor

/-!
# Prototypes of closure calls

The `lean.h` prototype of the many-argument closure application `lean_apply_m`, with
the proof that elaborating against it leaves the emitted call text unchanged, and the
Clight parameter lists of the partial-application helpers `lean_alloc_closure` and
`lean_closure_set`.
-/

/-!
## Generated many-argument closure applications

The emitter renders a call to `lean_apply_m` without repeating the
prototype from `lean/lean.h`. This module makes that ordinary C elaboration
step explicit: the header supplies the object-pointer, `uint32_t`, and
object-pointer-array parameter types. Replacing the emitter-inferred function
type by that declared prototype leaves the generated C text unchanged and
produces the exact Clight external retained by the reconstructed header.
-/

namespace LeanCodegen.EmitC.ClosureApplication

open LeanCodegen.CompCert.V318

/-- Surface-C parameter types declared for `lean_apply_m`. -/
def manySurfaceParameters : List Surface.CType :=
  Direct.closureApplicationManyParameterTypes

/--
The call expression obtained by elaborating against `lean/lean.h`. Its
parameter types affect Clight argument conversion but are not rendered.
-/
def manyCallWithHeaderPrototype
    (result : Surface.CType)
    (function argumentCount argumentArray : Surface.Expr) :
    Surface.Expr :=
  Direct.runtimeCallWithPrototype
    "lean_apply_m" result manySurfaceParameters
    [function, argumentCount, argumentArray]

/--
Header elaboration preserves the exact call text emitted by Lean.
-/
theorem manyCallWithHeaderPrototype_render_eq_emitted
    (result : Surface.CType)
    (function argumentCount argumentArray : Surface.Expr) :
    (manyCallWithHeaderPrototype
        result function argumentCount argumentArray).render =
      (Direct.runtimeCall "lean_apply_m" result
        [function, argumentCount, argumentArray]).render := by
  simp [manyCallWithHeaderPrototype]

end LeanCodegen.EmitC.ClosureApplication

/-!
## Partial-application parameter lists

The checked Clight parameter lists of `lean_alloc_closure` and `lean_closure_set`
from the pinned `lean.h`.
-/

namespace LeanCodegen.EmitC.PartialApplication

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge

/-- Checked Clight allocation parameters from pinned `lean.h`. -/
def allocationClightParameters : List Clight.CType :=
  PartialApplicationHeaderClight.allocationParameters

end LeanCodegen.EmitC.PartialApplication
