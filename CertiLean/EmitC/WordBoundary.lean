/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EmitC.CallSearch
import CertiLean.EmitC.WordHeader
import CertiLean.Runtime.Header.Basic

namespace CertiLean.EmitC.WordBoundary

open CertiLean.CompCert.V318

def wrapper := UIntHeaderClight.uint64ToNatDefinition

def bigSpec (context : ToClight.Context) : RuntimeHeaderClight.ExternalSpec where
  name := "lean_big_uint64_to_nat"
  arguments := [ScalarClight.uint64Type]
  result := RuntimeHeaderClight.objectPointerType context

def abi (context : ToClight.Context) : Clight.CType :=
  .function [ScalarClight.uint64Type] (RuntimeHeaderClight.objectPointerType context)
    Clight.defaultCallingConvention

def wrapperEntry (context : ToClight.Context) : Clight.Ident × Clight.GlobDef :=
  let ident := UIntHeaderClight.identifierOf context
  (ident wrapper.symbol, .function (.internal (wrapper.function ident)))

def bigEntry (context : ToClight.Context) : Clight.Ident × Clight.GlobDef :=
  let spec := bigSpec context
  (UIntHeaderClight.identifierOf context spec.name, .function (RuntimeHeaderClight.externalFundef context spec))

theorem bigEntry_eq (context : ToClight.Context) :
    bigEntry context = (UIntHeaderClight.identifierOf context "lean_big_uint64_to_nat", .function (.external
      (.external "lean_big_uint64_to_nat" (ToClight.externalSignature [ScalarClight.uint64Type]
        (RuntimeHeaderClight.objectPointerType context) Clight.defaultCallingConvention))
      [ScalarClight.uint64Type] (RuntimeHeaderClight.objectPointerType context) Clight.defaultCallingConvention)) := by
  rfl

def demanded (unit : Surface.TranslationUnit) : Bool :=
  (ToClight.functionDeclarationNames unit.items).contains wrapper.symbol || unit.callsAny (· == wrapper.symbol)

private def fileProvides (unit : Surface.TranslationUnit) : Bool :=
  (ToClight.functionDeclarationNames unit.items).contains wrapper.symbol &&
    !(ToClight.functionDefinitionNames unit.items).contains wrapper.symbol

private def reserved (name : String) : Bool :=
  name == wrapper.symbol || name == "lean_big_uint64_to_nat"

private def compatible (context : ToClight.Context) (declaration : Surface.FunctionDeclaration) : Bool :=
  let linkage := match declaration.linkage with
    | .plain | .external => true
    | .internal => declaration.name == wrapper.symbol
    | .exported => declaration.name == "lean_big_uint64_to_nat"
    | .fromHeader _ => false
  linkage && match ToClight.lowerFunctionDeclaration context declaration with
    | .ok (_, .function function) => Source.Claim.typeBeq (ClightSemantics.fundefType function) (abi context)
    | .ok (_, .variable _) | .error _ => false

def sourceError? (context : ToClight.Context) : Surface.ExternalItem → Option ToClight.Error
  | .functionDeclaration declaration =>
      if reserved declaration.name && !compatible context declaration then
        some (.conflictingHeaderDeclaration declaration.name) else none
  | .functionDefinition definition =>
      if reserved definition.name then some (.conflictingHeaderDeclaration definition.name) else none
  | .globalDefinition definition =>
      if reserved definition.name then some (.conflictingHeaderDeclaration definition.name) else none
  | .conditional .. | .include _ | .pragma _ => some .unsupportedExternalItem

private def validate (context : ToClight.Context) (unit : Surface.TranslationUnit) : ToClight.Result Unit := do
  let _ ← UIntHeaderClight.headerDefinition context wrapper
  if Source.Claim.typeBeq (ClightSemantics.functionType (wrapper.function (UIntHeaderClight.identifierOf context)))
      (abi context) then
    match unit.items.findSome? (sourceError? context) with
    | some conflict => throw conflict
    | none => pure ()
  else throw (.conflictingHeaderDeclaration wrapper.symbol)

private def extend (context : ToClight.Context) (base : Program.HeaderBoundary)
    (unit : Surface.TranslationUnit) : Program.HeaderBoundary :=
  let big := bigEntry context
  { base with
    definitions := base.definitions ++ big :: (if fileProvides unit then [] else [wrapperEntry context])
    publicInDefinitionOrder := base.publicInDefinitionOrder ++
      (if (ToClight.functionDeclarationNames unit.items).contains (bigSpec context).name then [] else [big.1]) }

/-- Supply the LP64 word conversion from the header of the recorded translation unit. The large
callee is a declaration, not an implementation of the allocator. -/
def build (context : ToClight.Context) (_ : context.target = .lp64) (base : Program.HeaderBoundary)
    (unit : Surface.TranslationUnit) : ToClight.Result Program.HeaderBoundary := do
  if demanded unit then
    validate context unit
    return extend context base unit
  else return base

theorem build_of_not_demanded {context : ToClight.Context} {lp64 : context.target = .lp64}
    {base : Program.HeaderBoundary} {unit : Surface.TranslationUnit} (unused : demanded unit = false) :
    build context lp64 base unit = .ok base := by simp [build, unused, pure, Except.pure]

private theorem validated_of_build {context : ToClight.Context} {lp64 : context.target = .lp64}
    {base header : Program.HeaderBoundary} {unit : Surface.TranslationUnit} (needed : demanded unit = true)
    (built : build context lp64 base unit = .ok header) :
    validate context unit = .ok () ∧ header = extend context base unit := by
  cases checked : validate context unit with
  | error error => simp [build, needed, checked, Bind.bind, Except.bind] at built
  | ok value =>
    cases value
    simp [build, needed, checked, Bind.bind, Except.bind, Pure.pure, Except.pure] at built
    exact ⟨rfl, built.symm⟩

theorem base_subset_of_build {context : ToClight.Context} {lp64 : context.target = .lp64}
    {base header : Program.HeaderBoundary} {unit : Surface.TranslationUnit}
    (built : build context lp64 base unit = .ok header) : base.definitions ⊆ header.definitions := by
  cases needed : demanded unit with
  | false =>
    cases Except.ok.inj ((build_of_not_demanded needed).symm.trans built)
    exact List.Subset.refl _
  | true =>
    rw [(validated_of_build needed built).2]
    exact List.subset_append_left ..

theorem checked_of_build {context : ToClight.Context} {lp64 : context.target = .lp64}
    {base header : Program.HeaderBoundary} {unit : Surface.TranslationUnit} (needed : demanded unit = true)
    (built : build context lp64 base unit = .ok header) :
    (∃ entry, UIntHeaderClight.headerDefinition context wrapper = .ok entry) ∧
      ClightSemantics.functionType (wrapper.function (UIntHeaderClight.identifierOf context)) = abi context ∧
      ∀ item ∈ unit.items, sourceError? context item = none := by
  have checked := (validated_of_build needed built).1
  unfold validate at checked
  obtain ⟨entry, found, rest⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp checked
  split at rest <;> rename_i shape
  · split at rest
    · contradiction
    · exact ⟨⟨entry, found⟩, Source.Claim.eq_of_typeBeq shape, List.findSome?_eq_none_iff.mp ‹_ = none›⟩
  · contradiction

theorem required_mem_of_assemble {context : ToClight.Context} {lp64 : context.target = .lp64}
    {base header : Program.HeaderBoundary} {unit : Surface.TranslationUnit}
    {lowered : ToClight.LoweredTranslationUnit} {strings : Program.StringGlobalOrder lowered.stringGlobals}
    {main : Clight.Ident} {program : Clight.ProgramInput} (needed : demanded unit = true)
    (built : build context lp64 base unit = .ok header)
    (lowering : ToClight.lowerTranslationUnit context unit = .ok lowered)
    (assembled : Program.assemble context header lowered strings main = .ok program) :
    wrapperEntry context ∈ program.definitions ∧ bigEntry context ∈ program.definitions := by
  obtain ⟨-, rfl⟩ := validated_of_build needed built
  constructor
  · cases supplied : fileProvides unit with
    | false =>
      apply Program.assemble_headerDefinition_mem _ _ _ _ _ _ _ assembled
      simp [extend, supplied]
    | true =>
      have facts : wrapper.symbol ∈ ToClight.functionDeclarationNames unit.items ∧
          wrapper.symbol ∉ ToClight.functionDefinitionNames unit.items := by simpa [fileProvides] using supplied
      obtain ⟨id, lookup, present⟩ := Program.internal_mem_of_selected_header
        (ToClight.wordHeader_selected facts.1 facts.2) lowering assembled
      simpa [wrapperEntry, wrapper, UIntHeaderClight.identifierOf, lookup] using present
  · apply Program.assemble_headerDefinition_mem _ _ _ _ _ _ _ assembled
    simp [extend]

theorem prototype_of_build {context : ToClight.Context} {lp64 : context.target = .lp64}
    {base header : Program.HeaderBoundary} {unit : Surface.TranslationUnit} {declaration : Surface.FunctionDeclaration}
    (needed : demanded unit = true) (built : build context lp64 base unit = .ok header)
    (member : .functionDeclaration declaration ∈ unit.items)
    (named : declaration.name = wrapper.symbol ∨ declaration.name = (bigSpec context).name) :
    ∃ id function, ToClight.lowerFunctionDeclaration context declaration = .ok (id, .function function) ∧
      ClightSemantics.fundefType function = abi context := by
  have selected : reserved declaration.name = true := by
    rcases named with same | same <;> simp [reserved, same, bigSpec]
  have accepted := (checked_of_build needed built).2.2 _ member
  simp [sourceError?, selected] at accepted
  simp only [compatible, Bool.and_eq_true] at accepted
  have shape := accepted.2
  cases found : ToClight.lowerFunctionDeclaration context declaration with
  | error error => simp [found] at shape
  | ok entry =>
    obtain ⟨id, definition⟩ := entry
    cases definition with
    | «variable» global => simp [found] at shape
    | function function =>
      simp only [found] at shape
      exact ⟨id, function, rfl, Source.Claim.eq_of_typeBeq shape⟩

end CertiLean.EmitC.WordBoundary
