/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Program.Ground.Layout

/-!
# Instances that `lake exe certify` synthesizes only at run time

`lake exe certify --ground` synthesizes a `GroundLayout` instance for the type of each ground
constant it checks (`groundLayoutEquation?` in `LeanCodegen/Tactic/Codegen/Ground.lean`), and the
kernel unfolds the `GroundScalar` instances that a `GroundLayout` instance uses. No declaration
of the library names these instances, and type-class synthesis leaves no trace in a compiled term
or in an `.ilean` file: the examples of the section Ground name each one and check that synthesis
finds it, so that a deletion fails here.
-/

namespace LeanCodegenTest.EndToEnd.RunTimeInstances

section Ground

open LeanCodegen.EmitC.ToClight

-- The scalar fields: `GroundScalar` instances.
example : (inferInstance : GroundScalar UInt8) = instGroundScalarUInt8 := rfl
example : (inferInstance : GroundScalar UInt16) = instGroundScalarUInt16 := rfl
example : (inferInstance : GroundScalar UInt32) = instGroundScalarUInt32 := rfl
example : (inferInstance : GroundScalar UInt64) = instGroundScalarUInt64 := rfl
example : (inferInstance : GroundScalar Bool) = instGroundScalarBool := rfl
example : (inferInstance : GroundScalar Char) = instGroundScalarChar := rfl

-- The object layouts: `GroundLayout` instances.
example : (inferInstance : GroundLayout Nat) = instGroundLayoutNat := rfl
example : (inferInstance : GroundLayout String) = instGroundLayoutString := rfl
example : (inferInstance : GroundLayout Bool) = instGroundLayoutBool := rfl
example : (inferInstance : GroundLayout Unit) = instGroundLayoutUnit := rfl
example : (inferInstance : GroundLayout UInt8) = instGroundLayoutUInt8 := rfl
example : (inferInstance : GroundLayout UInt16) = instGroundLayoutUInt16 := rfl
example : (inferInstance : GroundLayout UInt64) = instGroundLayoutUInt64 := rfl
example : (inferInstance : GroundLayout (Fin 3)) = instGroundLayoutFin := rfl
example : (inferInstance : GroundLayout (Nat × String)) = instGroundLayoutProd := rfl
example : (inferInstance : GroundLayout (Option Nat)) = instGroundLayoutOption := rfl
example : (inferInstance : GroundLayout (List Bool)) = instGroundLayoutList := rfl

end Ground

end LeanCodegenTest.EndToEnd.RunTimeInstances
