/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Recording
public import CertiLean.EndToEnd.Target
public import CertiLean.Simulation.Concrete.RootEntry

/-!
# The `Option UInt32` object argument of the end-to-end examples

`getOr0`, `isSome` and `keepOpt` take one `Option UInt32` parameter of impure
type `tobj`. `objectSource` binds its source value and `objectArgument` places
its Clight value in memory (both in `Simulation.Concrete.RootEntry`). This
module proves once for these examples that `tobj` is an object type that emits
as `lean_object *`, that the source value has impure type `tobj`, and that the
Clight value is canonical for `lean_object *`.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The impure type `tobj` emits as `lean_object *`. -/
theorem tobj_emission :
    Direct.ofImpureType tobj = .ok Surface.CType.leanObjectPointer := by
  kernel_rfl

/-- The source value of an `Option UInt32` argument has impure type `tobj`. -/
theorem objectSource_typed (o : Option UInt32) :
    GeneratedValueType (objectSource o).2 tobj := by
  cases o with
  | none => exact .tagged 0 tobj tobj_emission
  | some n => exact .heap _ tobj tobj_emission

/-- The Clight value of an `Option UInt32` argument is canonical for
`lean_object *`. -/
theorem objectArgument_canonical (initialMemory : Memory.State)
    (o : Option UInt32) :
    Scalar.CanonicalFor objectType (objectArgument initialMemory o).2 := by
  cases o <;> trivial

end CertiLean.EndToEnd
