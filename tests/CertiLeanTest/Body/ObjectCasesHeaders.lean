/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Body.ObjectCasesHeaders

/-!
# The check of an object `cases` at any heap object shape

`claimsObject` accepts a local that the shape context claims as a constructor, a tree or a value
with known fields, and rejects a local claimed `live` or not claimed. The last example states
`checkObjectCasesHeaders_sound` at every emitter context, shape context and discriminant.
-/

namespace CertiLeanTest.Body.ObjectCasesHeaders

open Lean
open Lean.Compiler.LCNF
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap (ObjectShape ShapeContext ShapeImplies)
open CertiLean.CompCert.V318.Concrete.Runtime (claimsObject checkObjectCasesHeaders
  checkObjectCasesHeaders_sound)

/-- The local `x`. -/
def x : FVarId := ⟨`x⟩

example : claimsObject (fun _ => some (.constructor [])) x = true := rfl
example : claimsObject (fun _ => some (.tree [] [0])) x = true := rfl
example : claimsObject (fun _ => some (.fields [])) x = true := rfl
example : claimsObject (fun _ => some .live) x = false := rfl
example : claimsObject (fun _ => none) x = false := rfl

example {directContext : Direct.Context} {shapes : ShapeContext} {discriminant : FVarId}
    (checked : checkObjectCasesHeaders directContext shapes discriminant = true) :
    ∃ (discriminantType : Expr) (claimed : ObjectShape),
      directContext.localType discriminant = some discriminantType ∧
        Direct.isObjectType discriminantType = true ∧ claimed ≠ .live ∧
        ShapeImplies (shapes discriminant) (some claimed) = true :=
  checkObjectCasesHeaders_sound checked

end CertiLeanTest.Body.ObjectCasesHeaders
