/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.DataSetters
public import CertiLean.Simulation.Concrete.Data.Setter

/-!
# The setters of the LP64 setter header

`ConstructorSetter.setterBoundaryCertificate` is the
`DataSetterRuntimeHeaderClight.SetterBoundaryCertificate` of
`DataSetterRuntimeHeaderClight.lp64Header` at the inline identifiers
`Program.GeneratedMainInlineHeader.identifiers` and the setter identifiers
`ConstructorSetter.identifiers`, the identifiers of the Clight1 bodies that
`scalarSetter_steps` and `usizeSetter_steps` execute.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.ConstructorSetter

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

/--
On `LP64ClightContext.context`, `DataSetterRuntimeHeaderClight.identifiers`
resolves the getter identifiers of `Program.GeneratedMainInlineHeader` to
`identifiers`.
-/
theorem identifiers_eq :
    DataSetterRuntimeHeaderClight.identifiers LP64ClightContext.context
        Program.GeneratedMainInlineHeader.identifiers.projection =
      .ok identifiers := by
  rfl

/--
`DataSetterRuntimeHeaderClight.lp64Header` contains the five Clight1 setters at
`identifiers`, whose getter identifiers are those of
`Program.GeneratedMainInlineHeader.identifiers`.
-/
theorem setterBoundaryCertificate :
    DataSetterRuntimeHeaderClight.SetterBoundaryCertificate
      LP64ClightContext.context DataSetterRuntimeHeaderClight.lp64Header
      Program.GeneratedMainInlineHeader.identifiers identifiers :=
  DataSetterRuntimeHeaderClight.setterBoundaryCertificate_of_build _ _ _ _ _
    Program.GeneratedMainInlineHeader.identifiers_eq identifiers_eq
    DataSetterRuntimeHeaderClight.lp64Header_eq

end CertiLean.CompCert.V318.Concrete.Runtime.ConstructorSetter
