/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.ToClight.Strings

/-!
# Resolved names of generated strings

The string relation `StringNamesCovered context` (an instance of `StringRelation` and of
`RegisterClosed` at `context`, see `ToClight.Strings`) relates two states when every string table
entry of the second is inherited from the first or has the resolved name `__stringlit_N` of some
index `N`. Translation-unit lowering starts from the empty table, so every entry of the final
string table of a lowered translation unit has such a name (`lowerTranslationUnit_stringNames`).
-/

namespace CertiLean.EmitC.ToClight

open CertiLean.CompCert.V318

/-- `StringNamesCovered context initialState finalState`: every entry of the string table of
`finalState` is an entry of `initialState` or has the resolved name `__stringlit_N` of some index
`N` at `context`. -/
def StringNamesCovered (context : Context) (initialState finalState : State) : Prop :=
  ∀ entry, entry ∈ finalState.stringTable.entries →
    entry ∈ initialState.stringTable.entries ∨
      ∃ index : Nat,
        context.identifier ("__stringlit_" ++ toString index) = some entry.2

/-- `StringNamesCovered context` is a string relation: it is transitive, and it relates two states whose string tables
have the same entries. -/
instance StringNamesCovered.stringRelation (context : Context) :
    StringRelation (StringNamesCovered context) where
  trans head tail entry member := by
    rcases tail entry member with middle | named
    · exact head entry middle
    · exact Or.inr named
  ofProjections entries _ entry member := Or.inl (entries ▸ member)

/-- `StringNamesCovered context` is closed under string registration at `context`: the new entry has the resolved name
`__stringlit_N` of the next string index `N`, and the other entries are inherited. -/
instance StringNamesCovered.registerClosed (context : Context) :
    RegisterClosed context (StringNamesCovered context) where
  register _ _ _ resolved entry member := by
    rcases List.mem_cons.mp member with rfl | inherited
    · exact Or.inr ⟨_, resolved⟩
    · exact Or.inl inherited

/-- Every entry of the string table of a lowered function is an entry of its input table or has
the resolved name `__stringlit_N` of some index `N`. -/
theorem FunctionRegistryCertificate.stringNamesCovered
    {context : Context}
    {definition : Surface.FunctionDefinition}
    {inputStringTable : StringTable}
    {lowered : LoweredFunction}
    (certificate :
      FunctionRegistryCertificate context definition inputStringTable lowered) :
    ∀ entry, entry ∈ lowered.stringTable.entries →
      entry ∈ inputStringTable.entries ∨
        ∃ index : Nat,
          context.identifier ("__stringlit_" ++ toString index) = some entry.2 := by
  rw [certificate.stringTable]
  exact
    functionComputation_preservesRelation (relation := StringNamesCovered context) context
      definition { stringTable := inputStringTable } (certificate.parameters, certificate.body)
      certificate.finalState certificate.computation

/-- Every entry of the string table of lowered items is an entry of the input table or has the
resolved name `__stringlit_N` of some index `N`. -/
theorem lowerItems_stringNamesCovered
    (context : Context)
    (definedFunctions : List String)
    {items : List Surface.ExternalItem}
    {inputStringTable : StringTable}
    {lowered : LoweredTranslationUnit}
    (lowering :
      lowerItems context definedFunctions items inputStringTable = .ok lowered) :
    ∀ entry, entry ∈ lowered.stringTable.entries →
      entry ∈ inputStringTable.entries ∨
        ∃ index : Nat,
          context.identifier ("__stringlit_" ++ toString index) = some entry.2 := by
  refine lowerItems_induction
    (motive := fun _ inputStringTable lowered =>
      ∀ entry, entry ∈ lowered.stringTable.entries →
        entry ∈ inputStringTable.entries ∨
          ∃ index : Nat,
            context.identifier ("__stringlit_" ++ toString index) = some entry.2)
    (fun _ _ member => Or.inl member) ?_ lowering
  intro _ _ _ _ _ _ _ tailCovered step
  rw [step.stringTable_eq]
  cases step with
  | function _ functionLowering =>
      obtain ⟨functionCertificate⟩ := FunctionRegistryCertificate.ofLowering functionLowering
      intro entry member
      rcases tailCovered entry member with intermediate | named
      · exact functionCertificate.stringNamesCovered entry intermediate
      · exact Or.inr named
  | _ => exact tailCovered

/-- Every entry of the final string table of a lowered translation unit has the resolved name
`__stringlit_N` of some index `N`: lowering starts from the empty table. -/
theorem lowerTranslationUnit_stringNames
    {context : Context}
    {unit : Surface.TranslationUnit}
    {lowered : LoweredTranslationUnit}
    (lowering : lowerTranslationUnit context unit = .ok lowered)
    {value : String}
    {identifier : Clight.Ident}
    (member : (value, identifier) ∈ lowered.stringTable.entries) :
    ∃ index : Nat,
      context.identifier ("__stringlit_" ++ toString index) = some identifier := by
  obtain ⟨items, _bodies, itemsLowering, _bodiesLowering, _resolved, loweredEq⟩ :=
    lowerTranslationUnit_eq_ok lowering
  rw [loweredEq] at member
  rcases lowerItems_stringNamesCovered context _ itemsLowering _ member with
    inherited | named
  · simp at inherited
  · exact named

end CertiLean.EmitC.ToClight
