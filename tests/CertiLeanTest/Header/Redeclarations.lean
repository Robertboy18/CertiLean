/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.ToClight.Declaration
import CertiLean.EmitC.Surface
import CertiLean.EmitC.Upstream

section

/-! # Lowering a repeated function prototype -/

namespace CertiLeanTest.Header.RedeclarationLowering

open CertiLean.CompCert.V318 CertiLean.EmitC

private def names := Surface.HeaderFunction.objectTagNat.symbol :: "other" :: ObjectTagNatClight.names

private def identifier (name : String) : Option Clight.Ident :=
  (names.findIdx? (fun candidate => Utf8.bytes candidate == Utf8.bytes name)).map
    (FrontendHelpers.positiveAdvance .one)

private def context : ToClight.Context where
  target := .lp64
  targetValid := by simp [Surface.TargetModel.Valid, Surface.TargetModel.lp64,
    Surface.IntegerModel.Valid, Surface.IntegerModel.lp64]
  identifier := identifier
  freshIdentifier := fun _ => none
  namedType := fun _ => none
  leanObjectType := .struct ((identifier "lean_object").getD .one) Clight.noAttr

private def prototype : Surface.FunctionDeclaration where
  linkage := .fromHeader .objectTagNat
  result := .leanObjectPointer
  name := Surface.HeaderFunction.objectTagNat.symbol
  parameters := [⟨.leanObjectPointer, none⟩]

example : ToClight.lowerFunctionDeclaration context prototype = .ok (.one, .function (.internal
    (ObjectTagNatClight.objectTagNatFunction (UIntHeaderClight.identifierOf context)))) := by
  with_unfolding_all rfl

private def checked (items : List Surface.ExternalItem) : Bool :=
  (ToClight.checkHeaderRedeclarations context items).isOk

example : checked [.functionDeclaration prototype, .functionDeclaration prototype] = true := by decide +kernel

example : checked [.functionDeclaration { prototype with result := .uint32 },
    .functionDeclaration prototype] = false := by decide +kernel

example : checked [.functionDeclaration prototype,
    .functionDeclaration { prototype with parameters := [⟨.uint64, none⟩] }] = false := by decide +kernel

example : checked [.functionDeclaration { prototype with parameters := [], emptyParameterStyle := .unspecified }] =
    false := by decide +kernel

example : checked [.functionDeclaration { prototype with linkage := .plain }] = false := by rfl

example : checked [.functionDeclaration { prototype with name := "other" }] = false := by rfl

example : checked [.functionDeclaration { prototype with name := "other", linkage := .plain }] = true := by rfl

example : checked [.functionDeclaration prototype, .globalDefinition
    ⟨.internal, false, .uint32, prototype.name, none⟩] = false := by decide +kernel

example : checked [.functionDefinition ⟨.internal, .leanObjectPointer, prototype.name,
    prototype.parameters, .void, []⟩, .functionDeclaration prototype] = false := by rfl

private def missingHelper : ToClight.Context :=
  { context with identifier := fun name =>
      if Utf8.bytes name == Utf8.bytes "lean_box" then none else identifier name }

example : (ToClight.lowerFunctionDeclaration missingHelper prototype).isOk = false := by decide +kernel

end CertiLeanTest.Header.RedeclarationLowering

end

section

/-! # Spelling of names supplied by the header -/

namespace CertiLeanTest.Header.RedeclarationSpelling

open CertiLean.EmitC

example : Surface.Linkage.afterHeader "lean_obj_tag_nat" = .fromHeader .objectTagNat := by
  decide +kernel

example : Surface.Linkage.afterHeader "lean_obj_tag_nat_probe" = .plain := by decide +kernel

example (name : String) : (Surface.Linkage.afterHeader name).render = "" :=
  Surface.Linkage.afterHeader_render name

example (moduleName : Lean.Name) (imports : Array Lean.Import) (body : String) :
    ∃ before after, Envelope.fileHeaderText moduleName imports ++ body =
      before ++ "#include <lean/lean.h>\n" ++ after ++ body := by
  obtain ⟨before, after, equal⟩ := Envelope.fileHeaderText_runtimeInclude moduleName imports
  exact ⟨before, after, by rw [equal]⟩

end CertiLeanTest.Header.RedeclarationSpelling

end
