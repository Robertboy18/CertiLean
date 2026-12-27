/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.ObjectTagNatPresented
public import CertiLean.Contract.Rows.EnumTag
public import CertiLean.Contract.Rows.Nat.ArithDropsHeader

/-!
# The checked object-tag primitive in a counted drops profile

The inline header supplies the object-tag and box bodies. The input must separately check the
exact lowered wrapper. The resulting profile preserves the ordinary module function map and
supplies the defined primitive only to the checked erased-extern node.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.Tactic.Header

/-- The inline-header slice together with the actual lowered object-tag wrapper. -/
theorem objectTagDropsSlice (input : EndToEnd.Closing.Input)
    (inline : input.inlineClosure = true)
    (names : (input.program.input.definitions.map Prod.fst).Nodup)
    (wrapper : input.evaluation.lowered.definitions.lookup
      (LP64ClightContext.sourceIdentifier "lean_obj_tag_nat") =
        some (.function (.internal
          (ObjectTagNatClight.objectTagNatFunction LP64ClightContext.sourceIdentifier)))) :
    Contract.ObjectTagNat.LinkedSlice input.program Program.GeneratedMainInlineHeader.identifiers
      EnumTag.boxIds LP64ClightContext.sourceIdentifier :=
  { EnumTag.input_slice input inline names with
    wrapperMember := input.lowered_function_mem wrapper rfl }

/-- The existing counted-drops profile, extended by the exact object-tag primitive target.
Its source inclusion is definitional: partial application does not change primitive calls. -/
noncomputable def BodyProfile.headerObjectTagDrops (input : EndToEnd.Closing.Input)
    (inline : input.inlineClosure = true) (globals : GlobalInfo) (ghost : MpzGhost)
    (names : (input.program.input.definitions.map Prod.fst).Nodup)
    (wrapper : input.evaluation.lowered.definitions.lookup
      (LP64ClightContext.sourceIdentifier "lean_obj_tag_nat") =
        some (.function (.internal
          (ObjectTagNatClight.objectTagNatFunction LP64ClightContext.sourceIdentifier)))) :
    BodyProfile input.program
      (ContractLayer.extend
        (DataRuntime EndToEnd.dispatcherBase input.program
          Program.GeneratedMainInlineHeader.identifiers.projection) ghost)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply globals) :=
  { BodyProfile.headerDrops input inline globals ghost with
    presentedPrimitive := some (Contract.ObjectTagNat.target
      (objectTagDropsSlice input inline names wrapper)
      (((DataRuntimeIncludes.dataRuntime EndToEnd.dispatcherBase input.program
        Program.GeneratedMainInlineHeader.identifiers.projection).lift
          (ContractLayer.Call Contract.layerRegistry ghost
            (DataRuntime EndToEnd.dispatcherBase input.program
              Program.GeneratedMainInlineHeader.identifiers.projection))).isScalar)
      LP64ClightContext.sourceIdentifier_injective rfl rfl rfl rfl names
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply globals)
      (fun _ _ _ _ step => step)) }

end CertiLean.CompCert.V318.Concrete.Runtime
