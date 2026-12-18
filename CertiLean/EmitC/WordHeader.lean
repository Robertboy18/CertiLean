/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Program.Assemble

namespace CertiLean.EmitC

open CertiLean.CompCert.V318

private theorem image_of_mem_mapM {α β : Type} {f : α → ToClight.Result β} {input : α} :
    ∀ {inputs : List α} {outputs : List β}, inputs.mapM f = .ok outputs → input ∈ inputs →
      ∃ output ∈ outputs, f input = .ok output
  | [], _, _, member => nomatch member
  | _ :: _, _, built, member => by
      lowering_cases built with headValue tailValues
      subst built
      rcases List.mem_cons.mp member with rfl | inTail
      · exact ⟨_, List.mem_cons_self, hheadValue⟩
      · obtain ⟨value, inValues, found⟩ := image_of_mem_mapM htailValues inTail
        exact ⟨value, List.mem_cons_of_mem _ inValues, found⟩

namespace UIntHeaderClight

theorem identifier_eq_of_identifierIn {context : ToClight.Context} {name : String}
    {identifier : Clight.Ident} (built : identifierIn context name = .ok identifier) :
    context.identifier name = some identifier := by
  unfold identifierIn at built
  split at built <;> cases built
  assumption

theorem resolved_of_headerDefinition {context : ToClight.Context} {row : Definition}
    {entry : Clight.Ident × Clight.GlobDef} (built : headerDefinition context row = .ok entry) :
    context.identifier row.symbol = some entry.1 ∧
      entry.2 = .function (.internal (row.function (identifierOf context))) ∧
      ∀ name ∈ row.names, context.identifier name = some (identifierOf context name) := by
  lowering_cases built [headerDefinition] with symbol names
  subst built
  refine ⟨identifier_eq_of_identifierIn hsymbol, rfl, ?_⟩
  intro name needed
  obtain ⟨id, -, resolved⟩ := image_of_mem_mapM hnames needed
  simp [identifierOf, identifier_eq_of_identifierIn resolved]

end UIntHeaderClight

theorem ToClight.headerDefinition_mem_of_selected {context : ToClight.Context}
    {unit : Surface.TranslationUnit} {lowered : ToClight.LoweredTranslationUnit}
    {row : UIntHeaderClight.Definition} (selected : row ∈ ToClight.headerBodies unit.items)
    (lowering : ToClight.lowerTranslationUnit context unit = .ok lowered) :
    ∃ entry ∈ lowered.definitions, UIntHeaderClight.headerDefinition context row = .ok entry := by
  obtain ⟨items, headers, -, built, -, rfl⟩ := ToClight.lowerTranslationUnit_eq_ok lowering
  lowering_cases built [ToClight.headerDefinitions] with bodies natBodies ofNatBodies onceBodies
    ofBitVecBodies intArithBodies signedBodies natArithBodies natAbsBodies divExactBodies
  subst built
  obtain ⟨entry, member, resolved⟩ := image_of_mem_mapM hbodies (List.mem_append_left _ selected)
  exact ⟨entry, by simp [member], resolved⟩

theorem Program.internal_mem_of_selected_header {context : ToClight.Context}
    {header : Program.HeaderBoundary} {unit : Surface.TranslationUnit}
    {lowered : ToClight.LoweredTranslationUnit} {strings : Program.StringGlobalOrder lowered.stringGlobals}
    {main : Clight.Ident} {program : Clight.ProgramInput} {row : UIntHeaderClight.Definition}
    (selected : row ∈ ToClight.headerBodies unit.items)
    (lowering : ToClight.lowerTranslationUnit context unit = .ok lowered)
    (assembled : Program.assemble context header lowered strings main = .ok program) :
    ∃ id, context.identifier row.symbol = some id ∧
      (id, .function (.internal (row.function (UIntHeaderClight.identifierOf context)))) ∈
        program.definitions := by
  obtain ⟨⟨id, definition⟩, member, built⟩ := ToClight.headerDefinition_mem_of_selected selected lowering
  obtain ⟨symbol, body, -⟩ := UIntHeaderClight.resolved_of_headerDefinition built
  change definition = _ at body
  subst definition
  exact ⟨id, symbol, Program.assemble_loweredDefinition_mem _ _ _ _ _ _ member assembled⟩

theorem ToClight.wordHeader_selected {items : List Surface.ExternalItem}
    (declared : "lean_uint64_to_nat" ∈ ToClight.functionDeclarationNames items)
    (notDefined : "lean_uint64_to_nat" ∉ ToClight.functionDefinitionNames items) :
    UIntHeaderClight.uint64ToNatDefinition ∈ ToClight.headerBodies items := by
  rw [ToClight.headerBodies_eq, List.mem_filter]
  constructor
  · exact List.mem_append_right _ (List.mem_singleton_self _)
  · simp [UIntHeaderClight.uint64ToNatDefinition, ToClight.headerFunctionNames, declared, notDefined]

end CertiLean.EmitC
