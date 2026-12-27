/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.CallSearch
public import CertiLean.Program.WordHeader
public import CertiLean.Runtime.Header.Basic

/-!
# The `lean_uint64_to_nat` boundary of the LP64 header

`build` extends the header of a translation unit that uses `lean_uint64_to_nat` (`demanded`: the
unit declares or calls it). It first checks three things.

* The inline body `wrapper` resolves in the context.
* Its function type is `abi`.
* No item of the unit has a `sourceError?`. A prototype of `lean_uint64_to_nat` or
  `lean_big_uint64_to_nat` must have a compatible linkage and the type `abi`, and a definition of
  either name is rejected. Conditional, include and pragma items are rejected.

It then adds the external declaration `lean_big_uint64_to_nat` (`bigEntry`), which is not an
implementation. Unless the unit declares `lean_uint64_to_nat` without defining it, it also adds the
inline body `wrapperEntry`. In that case lowering adds the body itself (`ToClight.headerBodies`).

The theorems about `build` are as follows. The last three assume that the unit uses the function
and that `build` succeeds.

* `build_of_not_demanded`: the header is unchanged for a unit that does not use the function.
* `base_subset_of_build`: the base definitions are kept.
* `checked_of_build`: the checks above hold.
* `required_mem_of_assemble`: when the unit lowers and is assembled with the header, both entries
  are in the assembled program.
* `prototype_of_build`: a prototype of either name lowers to a function of type `abi`.
-/

@[expose] public section

namespace CertiLean.EmitC.WordBoundary

open CertiLean.CompCert.V318

/-- The inline body of `lean_uint64_to_nat` (`UIntHeaderClight.uint64ToNatDefinition`). -/
def wrapper := UIntHeaderClight.uint64ToNatDefinition

/-- The external `lean_big_uint64_to_nat`, from `uint64_t` to an object pointer. In `lean.h`,
`lean_uint64_to_nat` calls it for an argument above `LEAN_MAX_SMALL_NAT`. -/
def bigSpec (context : ToClight.Context) : RuntimeHeaderClight.ExternalSpec where
  name := "lean_big_uint64_to_nat"
  arguments := [ScalarClight.uint64Type]
  result := RuntimeHeaderClight.objectPointerType context

/-- The C type of both functions: one `uint64_t` argument, an object pointer result, the default
calling convention. -/
def abi (context : ToClight.Context) : Clight.CType :=
  .function [ScalarClight.uint64Type] (RuntimeHeaderClight.objectPointerType context)
    Clight.defaultCallingConvention

/-- The definition of `lean_uint64_to_nat` in `context`: its identifier with the internal function
of `wrapper`, named by `UIntHeaderClight.identifierOf context`. -/
def wrapperEntry (context : ToClight.Context) : Clight.Ident × Clight.GlobDef :=
  let ident := UIntHeaderClight.identifierOf context
  (ident wrapper.symbol, .function (.internal (wrapper.function ident)))

/-- The declaration of `lean_big_uint64_to_nat` in `context`: its identifier with the external
function of signature `bigSpec`. -/
def bigEntry (context : ToClight.Context) : Clight.Ident × Clight.GlobDef :=
  let spec := bigSpec context
  (UIntHeaderClight.identifierOf context spec.name, .function (RuntimeHeaderClight.externalFundef context spec))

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

/-- The error, if any, for an item that conflicts with the two functions of the boundary. That is a
prototype of `lean_uint64_to_nat` or `lean_big_uint64_to_nat` whose linkage or lowered type
`compatible` rejects, or a function or global definition of either name. Conditional, include and
pragma items give `unsupportedExternalItem`. -/
@[no_expose] def sourceError? (context : ToClight.Context) : Surface.ExternalItem → Option ToClight.Error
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
@[no_expose] def build (context : ToClight.Context) (_ : context.target = .lp64) (base : Program.HeaderBoundary)
    (unit : Surface.TranslationUnit) : ToClight.Result Program.HeaderBoundary := do
  if demanded unit then
    validate context unit
    return extend context base unit
  else return base

/-- For a unit that does not use `lean_uint64_to_nat`, `build` returns the base header. -/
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

/-- The header that `build` returns keeps the definitions of the base header. -/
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

end CertiLean.EmitC.WordBoundary
