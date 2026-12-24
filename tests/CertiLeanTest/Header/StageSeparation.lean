/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.Clight1
import CertiLean.CompCert.V318.Concrete.Model

/-! # Separating header stages with different bodies -/

namespace CertiLean.EmitC.LiteralHeaderClight

open CertiLean.CompCert.V318

private def comparesMemoryParameter : Clight.GlobDef → Bool
  | .function (.internal { body := .ifThenElse (.binary .lessEqual (.variable ..) ..) .., .. }) => true
  | _ => false

/-- The two literal witnesses require different bodies at one identifier in the containing program. -/
theorem not_both_stages_of_inclusion {context : ToClight.Context} {header : Program.HeaderBoundary}
    {definitions : List (Clight.Ident × Clight.GlobDef)} (included : header.definitions ⊆ definitions)
    (names : (definitions.map Prod.fst).Nodup)
    (source : Clight1.LiteralRuntimeHeader.BoundaryCertificate context header)
    (lifted : BoundaryCertificate context header) : False := by
  have same := Option.some.inj (source.inline.literalIdentifiers.usizeToNatIdentifier_eq.symm.trans
    lifted.inline.usizeToNatIdentifier_eq)
  obtain ⟨leftBlock, leftName, leftBody⟩ := Concrete.Global.ofDefinitions_member_resolution [] _ names _ _
    (included source.inline.usizeToNatMember)
  obtain ⟨rightBlock, rightName, rightBody⟩ := Concrete.Global.ofDefinitions_member_resolution [] _ names _ _
    (included lifted.inline.usizeToNatMember)
  rw [same] at leftName
  obtain rfl := Option.some.inj (leftName.symm.trans rightName)
  have shapes := congrArg comparesMemoryParameter (Option.some.inj (leftBody.symm.trans rightBody))
  have memoryRead : comparesMemoryParameter (.function (.internal (Clight1.LiteralHeader.usizeToNatFunction
      context source.inline.initializationIds source.inline.literalIds))) = true := by
    simp [comparesMemoryParameter, Clight1.LiteralHeader.usizeToNatFunction, Clight1.RestoreLiftedBindings.function,
      Clight1.RestoreLiftedBindings.statement, Clight1.RestoreLiftedBindings.expression,
      Clight1.RestoreLiftedBindings.bindingType?, LiteralInlineClight.usizeToNatFunction,
      LiteralInlineClight.smallNatCondition]
  rw [memoryRead] at shapes
  exact Bool.noConfusion (show true = false from shapes)

/-- A successful program assembly rules out the two literal certificates for the same header. -/
theorem not_both_stages_of_assemble {context : ToClight.Context} {header : Program.HeaderBoundary}
    {unit : ToClight.LoweredTranslationUnit} {strings : Program.StringGlobalOrder unit.stringGlobals}
    {main : Clight.Ident} {program : Clight.ProgramInput}
    (assembled : Program.assemble context header unit strings main = .ok program) :
    Clight1.LiteralRuntimeHeader.BoundaryCertificate context header → BoundaryCertificate context header → False :=
  not_both_stages_of_inclusion (fun _ member => Program.assemble_headerDefinition_mem _ _ _ _ _ _ member assembled)
    (Program.assemble_definitionNamesNodup _ _ _ _ _ _ assembled)

end CertiLean.EmitC.LiteralHeaderClight
