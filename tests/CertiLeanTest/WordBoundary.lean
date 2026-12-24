/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Program.WordBoundary
import CertiLean.Simulation.Let.Word
import CertiLean.Base.Kernel

/-! # Word boundaries in generated code -/

namespace CertiLeanTest.WordBoundary

open CertiLean.EmitC CertiLean.CompCert.V318

set_option maxRecDepth 8192

private abbrev context := LP64ClightContext.context
private def base : Program.HeaderBoundary := ⟨[], [], []⟩

private def caller : Surface.FunctionDefinition where
  linkage := .internal
  result := .leanObjectPointer
  name := "caller"
  parameters := []
  body := [.return (some (Simulation.WordNatural.surfaceValue (2 ^ 63)))]

private def decl (name : String) : Surface.FunctionDeclaration where
  linkage := .plain
  name
  parameters := [⟨.uint64, none⟩]
  result := .leanObjectPointer

private def build (items : List Surface.ExternalItem) :=
  CertiLean.EmitC.WordBoundary.build context rfl base ⟨items⟩

example : build [] = .ok base := rfl

example : (build [.functionDefinition caller]).map Program.HeaderBoundary.definitions =
    .ok [WordBoundary.bigEntry context, WordBoundary.wrapperEntry context] := rfl

example : (build [.functionDeclaration (decl "lean_uint64_to_nat")]).map Program.HeaderBoundary.definitions =
    .ok [WordBoundary.bigEntry context] := by kernel_rfl

example : (build [.functionDefinition caller]).map Program.HeaderBoundary.publicInDefinitionOrder =
    .ok [(WordBoundary.bigEntry context).1] := rfl

example : (build [.functionDefinition caller, .functionDeclaration (decl "lean_big_uint64_to_nat")]).map
    Program.HeaderBoundary.publicInDefinitionOrder = .ok [] := by kernel_rfl

example : build [.functionDefinition caller, .functionDeclaration
    { decl "lean_uint64_to_nat" with result := .uint64 }] =
    .error (.conflictingHeaderDeclaration "lean_uint64_to_nat") := by kernel_rfl

example : build [.functionDefinition caller, .functionDeclaration
    { decl "lean_big_uint64_to_nat" with parameters := [] }] =
    .error (.conflictingHeaderDeclaration "lean_big_uint64_to_nat") := by kernel_rfl

example : build [.functionDefinition caller, .functionDeclaration
    { decl "lean_big_uint64_to_nat" with linkage := .internal }] =
    .error (.conflictingHeaderDeclaration "lean_big_uint64_to_nat") := rfl

example : build [.functionDefinition { caller with name := "lean_uint64_to_nat" }] =
    .error (.conflictingHeaderDeclaration "lean_uint64_to_nat") := rfl

example : build [.functionDefinition caller, .globalDefinition
    ⟨.plain, false, .uint64, "lean_big_uint64_to_nat", none⟩] =
    .error (.conflictingHeaderDeclaration "lean_big_uint64_to_nat") := rfl

example : build [.functionDefinition caller, .conditional "FEATURE" [] []] = .error .unsupportedExternalItem := rfl

end CertiLeanTest.WordBoundary
