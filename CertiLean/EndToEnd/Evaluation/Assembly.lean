/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.EntryCheck.Render
import CertiLean.EmitC.WordBoundary
import CertiLean.Runtime.Header.Extension

/-! Link a lowered file against its configured header and retain the checked layout together
with the equations needed for a complete-program certificate. -/

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318 CertiLean.EmitC

/-- A checked program obtained from this unit, header configuration and string order. -/
structure Config.Linked (cfg : Config) (unit : ToClight.LoweredTranslationUnit) where
  header : Program.HeaderBoundary
  header_eq : cfg.header = .ok header
  strings : Program.StringGlobalOrder unit.stringGlobals
  program : Concrete.CheckedProgram
  assemble_eq : Program.assemble cfg.context header unit strings cfg.main = .ok program.input

/-- The first failed construction, retaining its original diagnostic. -/
inductive Config.LinkError where
  | header (reason : ToClight.Error)
  | assembly (reason : ToClight.Error)
  | layout (reason : Concrete.LayoutError)

/-- Compare the injective numeric keys of long binary source identifiers. -/
private def distinctKeys : List Nat → Bool
  | [] => true
  | k :: ks => !ks.contains k && distinctKeys ks

/-- A successful numeric test proves the original no-duplicates obligation. -/
private theorem distinctKeys_sound : ∀ keys, distinctKeys keys = true → keys.Nodup
  | [] => by simp
  | k :: ks => by
    simp only [distinctKeys, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons]
    exact fun h => ⟨fun hm => Bool.false_ne_true (h.1.symm.trans (List.contains_iff_mem.mpr hm)),
      distinctKeys_sound ks h.2⟩

/-- Retain the input equation on ordinary assembly and propagate the original error. -/
private def verifiedInput (x : Except ToClight.Error Clight.ProgramInput) :
    Except ToClight.Error {input : Clight.ProgramInput // x = .ok input} :=
  match x with
  | .ok input => .ok ⟨input, rfl⟩
  | .error reason => .error reason

/-- Check the assembled input on numeric names during link evaluation. A failed
fast check falls back to ordinary assembly, preserving its diagnostics. -/
private def Config.assemblyInput (cfg : Config) (header : Program.HeaderBoundary)
    (unit : ToClight.LoweredTranslationUnit) (strings : Program.StringGlobalOrder unit.stringGlobals) :
    Except ToClight.Error { input : Clight.ProgramInput //
      Program.assemble cfg.context header unit strings cfg.main = .ok input } := do
  let fallback := fun _ : Unit => verifiedInput (Program.assemble cfg.context header unit strings cfg.main)
  match built : Program.helperDefinitions cfg.context with
  | .error _ => fallback ()
  | .ok helpers =>
    let input := Program.assembled helpers header unit strings cfg.main
    if nodup : distinctKeys ((input.definitions.map Prod.fst).map Clight.Positive.toNat) then
      if resolved : Program.unresolvedHeaderCallees cfg.context unit.definitions
          (helpers ++ strings.ordered ++ header.definitions ++ unit.definitions) = [] then
        return ⟨input, Program.assemble_eq_ok built
          (Clight.Positive.nodup_of_map_toNat (distinctKeys_sound _ nodup)) resolved⟩
      else fallback ()
    else fallback ()

private def Config.assembleChecked (cfg : Config) (header : Program.HeaderBoundary)
    (unit : ToClight.LoweredTranslationUnit) (strings : Program.StringGlobalOrder unit.stringGlobals) :
    Except Config.LinkError { program : Concrete.CheckedProgram //
      Program.assemble cfg.context header unit strings cfg.main = .ok program.input } :=
  match cfg.assemblyInput header unit strings with
  | .error reason => .error (.assembly reason)
  | .ok ⟨input, assembled⟩ =>
    match checked : Concrete.checkProgram input with
    | .error reason => .error (.layout reason)
    | .ok program => .ok ⟨program, assembled.trans (congrArg Except.ok (Concrete.checkProgram_input checked).symm)⟩

/-- Construct the header, assemble the unit and check its composite environment. Unless a
different order is given, string globals keep their order in the lowered file. -/
def Config.link (cfg : Config) (unit : ToClight.LoweredTranslationUnit)
    (strings : Program.StringGlobalOrder unit.stringGlobals := ⟨_, .refl _⟩) :
    Except Config.LinkError (cfg.Linked unit) :=
  match built : cfg.header with
  | .error reason => .error (.header reason)
  | .ok header =>
    (cfg.assembleChecked header unit strings).map fun checked =>
      ⟨header, built, strings, checked.val, checked.property⟩

private def Evaluation.Valid.certificateOfAssembly {cfg : Config} {r : Recording} {e : Evaluation}
    (valid : e.Valid cfg r) (header : Program.HeaderBoundary)
    (strings : Program.StringGlobalOrder e.lowered.stringGlobals) (program : Concrete.CheckedProgram)
    (assembled : Program.assemble cfg.context header e.lowered strings cfg.main = .ok program.input) :
    Program.Certificate r.moduleName r.declarationNames (e.output r) valid.section r.runtime
      cfg.context header cfg.main where
  clight := valid.clightFile (EntryCheck.Render.render_eq_of_valid valid)
  strings := strings
  program := program.input
  assemble_eq := assembled

/-- A valid evaluation certifies the exact checked input retained by the linker. -/
def Config.Linked.certificate {cfg : Config} {r : Recording} {e : Evaluation}
    (linked : cfg.Linked e.lowered) (valid : e.Valid cfg r) :
    Program.Certificate r.moduleName r.declarationNames (e.output r) valid.section r.runtime
      cfg.context linked.header cfg.main :=
  valid.certificateOfAssembly linked.header linked.strings linked.program linked.assemble_eq

/-- A checked layout and assembly of the evaluated file with its demanded word-conversion header. -/
structure Config.WordLinked (cfg : Config) (e : Evaluation) where
  base : Program.HeaderBoundary
  base_eq : cfg.header = .ok base
  header : Program.HeaderBoundary
  header_eq : WordBoundary.build cfg.context cfg.target_eq base (e.fileUnit cfg) = .ok header
  strings : Program.StringGlobalOrder e.lowered.stringGlobals
  program : Concrete.CheckedProgram
  assemble_eq : Program.assemble cfg.context header e.lowered strings cfg.main = .ok program.input

/-- Derive the supplement from the source file of the same evaluation that provides the lowered unit. -/
def Config.linkWord (cfg : Config) (e : Evaluation)
    (strings : Program.StringGlobalOrder e.lowered.stringGlobals := ⟨_, .refl _⟩) :
    Except Config.LinkError (cfg.WordLinked e) :=
  match built : cfg.header with
  | .error reason => .error (.header reason)
  | .ok base =>
    match supplied : WordBoundary.build cfg.context cfg.target_eq base (e.fileUnit cfg) with
    | .error reason => .error (.header reason)
    | .ok header =>
      (cfg.assembleChecked header e.lowered strings).map fun checked =>
        ⟨base, built, header, supplied, strings, checked.val, checked.property⟩

/-- Without a matching call or prototype both linkers return the same layout-checked program
or the same diagnostic. -/
theorem Config.linkWord_unused (cfg : Config) (e : Evaluation)
    (strings : Program.StringGlobalOrder e.lowered.stringGlobals)
    (unused : WordBoundary.demanded (e.fileUnit cfg) = false) :
    (cfg.linkWord e strings).map (·.program) = (cfg.link e.lowered strings).map (·.program) := by
  unfold linkWord link
  split
  · rfl
  · rename_i base _
    have supplied := WordBoundary.build_of_not_demanded (base := base) (lp64 := cfg.target_eq) unused
    split
    · rename_i _ found
      cases found.symm.trans supplied
    rename_i extended found
    have equal : extended = base := Except.ok.inj (found.symm.trans supplied)
    subst extended
    cases cfg.assembleChecked base e.lowered strings <;> rfl

/-- The supplemented header and checked input certify the recorded file, not a separately lowered fixture. -/
def Config.WordLinked.certificate {cfg : Config} {r : Recording} {e : Evaluation}
    (linked : cfg.WordLinked e) (valid : e.Valid cfg r) :
    Program.Certificate r.moduleName r.declarationNames (e.output r) valid.section r.runtime
      cfg.context linked.header cfg.main :=
  valid.certificateOfAssembly linked.header linked.strings linked.program linked.assemble_eq

/-- The checked Clight1 base supplies the literal boundary of the supplemented header. -/
theorem Config.WordLinked.literalBoundary {cfg : Config} {e : Evaluation}
    (linked : cfg.WordLinked e) (stage : cfg.stage = .clight1) :
    Nonempty (Clight1.LiteralRuntimeHeader.BoundaryCertificate cfg.context linked.header) := by
  obtain ⟨base⟩ := Clight1.LiteralRuntimeHeader.certificate_of_build cfg.context cfg.importedInitializers linked.base
    (by simpa only [Config.header, stage, HeaderStage.build] using linked.base_eq)
  exact ⟨base.mono (WordBoundary.base_subset_of_build linked.header_eq)⟩

/-- The word caller can resolve both definitions in this certificate's program. This asserts
membership, not a transition of the external allocator. -/
theorem Config.WordLinked.required_mem {cfg : Config} {r : Recording} {e : Evaluation}
    (linked : cfg.WordLinked e) (valid : e.Valid cfg r) (needed : WordBoundary.demanded (e.fileUnit cfg) = true) :
    WordBoundary.wrapperEntry cfg.context ∈ (linked.certificate valid).program.definitions ∧
      WordBoundary.bigEntry cfg.context ∈ (linked.certificate valid).program.definitions :=
  WordBoundary.required_mem_of_assemble needed linked.header_eq valid.stages.lower_eq linked.assemble_eq

end CertiLean.EndToEnd
