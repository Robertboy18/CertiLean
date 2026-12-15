/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.MkPair32.Certificate
import CertiLean.Simulation.Concrete.Body.Exclusive

/-!
# The exclusivity chain of the `mkPair32` program

The checked program `checked` of `mkPair32` has the header `header` of
`DataSetterRuntimeHeaderClight.build`, which contains the Clight1 bodies of `lean_is_st` and
`lean_is_exclusive`. Its facts for the `isShared` node of the body validator (the field
`BodyProfile.exclusive`) are instances of the general statements of
`Simulation.Concrete.Body.Exclusive`:

* `exclusive_exists`: the chain `ExclusiveChain` of `checked` at `header`
  (`ExclusiveChain.of_dataSetterBuild`);
* `exclusiveProfile runtime primitives`: the body profile with only that field
  (`BodyProfile.ofExclusive`);
* `exclusiveProfile_checkIsShared`: its check accepts `let c : UInt8 := isShared x`
  (`BodyProfile.ofExclusive_checkIsShared`).
-/

namespace CertiLean.EndToEnd.MkPair32

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- `checked` satisfies the premises of `BodyProfile.exclusive` at the generated-main projection
identifiers and `header` (`ExclusiveChain.of_dataSetterBuild` at `header_eq`). -/
theorem exclusive_exists :
    ∃ ids : GeneratedMain.DataRuntimeHeaderClight.Identifiers,
      Program.GeneratedMainInlineHeader.identifiers.projection = ids.release.projection ∧
        GeneratedMain.DataRuntimeHeaderClight.ExclusiveBoundaryCertificate
          LP64ClightContext.context header
          (GeneratedMain.DataRuntimeHeaderClight.exclusiveIdentifiers ids) ∧
        checked.composites ids.release.projection.objectComposite =
          some (ConcreteTypeLayout.Projection.objectLayout ids.release.projection) ∧
        (checked.input.definitions.map Prod.fst).Nodup :=
  ExclusiveChain.of_dataSetterBuild header_eq rfl programCertificate.definitionNamesNodup

/-- The body profile of `checked` at `header` whose only fact is the exclusivity chain
(`exclusive_exists`), for every runtime interface and primitive set. -/
noncomputable def exclusiveProfile (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives) :
    BodyProfile checked runtime Program.GeneratedMainInlineHeader.identifiers.projection header
      primitives :=
  BodyProfile.ofExclusive exclusive_exists

/-- The check of `exclusiveProfile` accepts a `let c : UInt8 := isShared x`. -/
theorem exclusiveProfile_checkIsShared (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives) (target value : FVarId) (name : Name) :
    (exclusiveProfile runtime primitives).checkIsShared
        { fvarId := target, binderName := name, type := ImpureType.uint8,
          value := .isShared value } = true :=
  BodyProfile.ofExclusive_checkIsShared exclusive_exists target value name

end CertiLean.EndToEnd.MkPair32
