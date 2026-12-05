/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.EndToEnd.EntryCheck
import LeanCodegen.EndToEnd.Evaluation.Certificates
import LeanCodegen.Program.Ground.Layout

/-!
# Instances that `lake exe certify` synthesizes only at run time

`lake exe certify --compcert` quotes the exported program through `ToExpr Clight.ProgramInput`
(`addValueReusing` in `LeanCodegenCertify/CompCert.lean`), in an environment that imports
`LeanCodegen.EndToEnd.Evaluation.Certificates`. No module of the library uses that instance, so
neither an unused-declaration check nor a build of the library notices its deletion. The examples
below fail to elaborate without it.

`lake exe certify --ground` synthesizes a `GroundLayout` instance for the type of each ground
constant it checks (`groundLayoutEquation?` in `LeanCodegen/Tactic/Codegen/Ground.lean`), and the
kernel unfolds the `GroundScalar` instances that a `GroundLayout` instance uses. No declaration
of the library names these instances, and type-class synthesis leaves no trace in a compiled term
or in an `.ilean` file: the examples of the section Ground name each one and check that synthesis
finds it, so that a deletion fails here.

A certificate gives a fragment constant where `EntryCheck.check` takes a route: the certificate
text of `lake exe certify --emit-certificate` (`entryFormText` in
`LeanCodegenCertify/Certificate.lean`) and the pinned certificate files of the row set t4q1
(`audit/bridge/certify/t4/t4q1`) elaborate through the coercion of a fragment to a route, which no
declaration of the library or the tests needs. The example of the section Route names it.
-/

namespace LeanCodegenTest.EndToEnd.RunTimeInstances

open LeanCodegen.CompCert.V318

-- `lake exe certify --compcert` synthesizes this instance at run time.
example : Lean.ToExpr Clight.ProgramInput := inferInstance

/-- The quotation of the program with no definitions and the identifier 1 as `main`. -/
example : Lean.Expr :=
  Lean.toExpr ({ compositeTypes := [], definitions := [], publicNames := [], main := .one } :
    Clight.ProgramInput)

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

section Route

open LeanCodegen.EndToEnd

-- A certificate text gives a fragment constant as the route of `EntryCheck.check`.
example : (inferInstance : Coe Fragment EntryCheck.Route) = EntryCheck.instCoeFragmentRoute := rfl

end Route

end LeanCodegenTest.EndToEnd.RunTimeInstances
