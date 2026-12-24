/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Jump.Data
import CertiLean.EndToEnd.Body.Profile

/-!
# Projection and unbox `let`s of the join route at the header profile

At the profile `BodyProfile.header` of every LP64 program checked against the replacement
runtime header, `JoinDataStep.check` accepts a `let` of an object field at an object type and the
`let`s of an unbox at `UInt8`, `UInt16` and `UInt32` (`ScalarUnbox.check`), so
`JoinDataStep.check_sound` gives their `JoinDataStep` at the generated-main projection
identifiers. It rejects a field `let` at a scalar type, an unbox at `UInt64`, and both `let`s at
the profile `BodyProfile.dispatcher`, which has no projection header.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

namespace CertiLeanTest.Body.JoinData

/-- The `let` of the first field of the object `x` at the type `type`. -/
def fieldLet (type : Expr) : LetDecl .impure :=
  { fvarId := { name := `y }, binderName := `y, type, value := .oproj 0 { name := `x } }

/-- The `let` of the unbox of `x` at the type `type`. -/
def unboxLet (type : Expr) : LetDecl .impure :=
  { fvarId := { name := `y }, binderName := `y, type, value := .unbox { name := `x } }

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {header : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context header main}
  {imports : List String}
  {headerBuilt :
    GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports = .ok header}
  {globals : GlobalInfo}

/-- A field `let` at the object type `tobj` is a `JoinDataStep` at the header profile. -/
example :
    JoinDataStep (certified.lp64_headerCheckedProgram imports headerBuilt)
      Program.GeneratedMainInlineHeader.identifiers.projection (fieldLet EndToEnd.tobj) :=
  JoinDataStep.check_sound (profile := BodyProfile.header certified imports headerBuilt globals)
    rfl

/-- The unbox `let`s at `UInt8`, `UInt16` and `UInt32` are `JoinDataStep`s at the header
profile. -/
example :
    ∀ type ∈ [EndToEnd.uint8, .const ``UInt16 [], EndToEnd.uint32],
      JoinDataStep (certified.lp64_headerCheckedProgram imports headerBuilt)
        Program.GeneratedMainInlineHeader.identifiers.projection (unboxLet type) := by
  intro type member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;>
    exact JoinDataStep.check_sound
      (profile := BodyProfile.header certified imports headerBuilt globals) rfl

/-- The check rejects a field `let` at `UInt32` and an unbox at `UInt64` at the header profile. -/
example :
    JoinDataStep.check (BodyProfile.header certified imports headerBuilt globals)
        (fieldLet EndToEnd.uint32) = false ∧
      JoinDataStep.check (BodyProfile.header certified imports headerBuilt globals)
        (unboxLet (.const ``UInt64 [])) = false :=
  ⟨rfl, rfl⟩

/-- The check rejects both `let`s at the dispatcher profile, which has no projection header. -/
example {program : CheckedProgram} :
    JoinDataStep.check (BodyProfile.dispatcher program globals) (fieldLet EndToEnd.tobj) = false ∧
      JoinDataStep.check (BodyProfile.dispatcher program globals)
        (unboxLet EndToEnd.uint32) = false :=
  ⟨rfl, rfl⟩

end CertiLeanTest.Body.JoinData
