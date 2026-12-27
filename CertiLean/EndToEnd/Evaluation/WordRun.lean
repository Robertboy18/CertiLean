/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Evaluation.Assembly
public import CertiLean.Simulation.Concrete.WordProgram

import all CertiLean.EndToEnd.Evaluation.Assembly

/-! # The linked word-to-natural wrapper on small words

`wrapperResolution` shows, for any configuration, that the assembled program resolves the wrapper
symbol to its internal body when the file demands the word boundary (`WordBoundary.demanded`). The
other results fix the 64-bit `clight1` configuration: `programBoundary` builds a
`WordProgramBoundary` for the linked program, and for a word below `2 ^ 63`, `smallWordReturns`
shows that the `lean_uint64_to_nat` body returns the tagged word internally at any runtime and
memory, and `smallWordCall` shows that a call through the `lean_uint64_to_nat` symbol returns to
the caller with the tagged word in the result temporary, with empty traces and existing blocks
preserved.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Config.WordLinked

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.EmitC

/-- Assembly's distinct names turn demanded membership into lookup of the exact internal body. -/
theorem wrapperResolution {cfg : Config} {r : Recording} {e : Evaluation} (linked : cfg.WordLinked e)
    (valid : e.Valid cfg r) (needed : WordBoundary.demanded (e.fileUnit cfg) = true) :
    ∃ block, (Global.ofProgram linked.program.input).findSymbol
          (UIntHeaderClight.identifierOf cfg.context WordBoundary.wrapper.symbol) = some block ∧
      (Global.ofProgram linked.program.input).findFunction (.pointer block Offset.zero) =
        some (.internal (WordBoundary.wrapper.function (UIntHeaderClight.identifierOf cfg.context))) := by
  obtain ⟨block, symbol, found⟩ := Global.ofDefinitions_member_resolution linked.program.input.publicNames _
    (Program.assemble_definitionNamesNodup _ _ _ _ _ _ linked.assemble_eq) _ _ (linked.required_mem valid needed).1
  change (Global.ofProgram linked.program.input).findDefinition block = some (.function (.internal _)) at found
  exact ⟨block, symbol, by simp [Global.Environment.findFunction, Global.Environment.findFunctionPointer, found]⟩

section

open Concrete.Laws Concrete.Runtime.Clight1Literal

variable {initializers : List String} {main : Clight.Ident} {e : Evaluation} {r : Recording}

local notation "literalCfg" => Config.mk LP64ClightContext.context rfl HeaderStage.clight1 initializers main
local notation "wordBody" => UIntHeaderClight.uint64ToNatFunction LP64ClightContext.sourceIdentifier

/-- Successful configured assembly supplies the general checked-program boundary. -/
theorem programBoundary (linked : WordLinked literalCfg e) (valid : e.Valid literalCfg r)
    (needed : WordBoundary.demanded (e.fileUnit literalCfg) = true) :
    Nonempty (WordProgramBoundary linked.program) := by
  obtain ⟨header⟩ := linked.literalBoundary rfl
  exact ⟨{
    moduleName := r.moduleName
    declarationNames := r.declarationNames
    output := e.output r
    resolved := valid.section
    runtimeBoundary := r.runtime
    runtimeHeader := linked.header
    main := main
    certified := linked.certificate valid
    checkedInput := rfl
    literalHeader := header
    wrapperMember := (linked.required_mem valid needed).1
    allocatorMember := (linked.required_mem valid needed).2
  }⟩

/-- The linked table body returns the tagged word, without an external step or a runtime contract. -/
theorem smallWordReturns (linked : WordLinked literalCfg e) (valid : e.Valid literalCfg r) (runtime : Concrete.Runtime.Interface)
    {word : UInt64} (small : word.toNat < 2 ^ 63) (memory : Memory.State) :
    ReturnsInternally linked.program runtime wordBody [.long word] (.long (Concrete.Runtime.taggedWord word.toNat))
      memory := by
  obtain ⟨header⟩ := linked.literalBoundary rfl
  rw [uint64ToNatFunction_eq header]
  exact uint64ToNat_internalSteps header (linked.certificate valid) linked.program rfl runtime small memory

/-- The demanded symbol resolves to the body that actually runs, for any caller frame and initial memory. -/
theorem smallWordCall (linked : WordLinked literalCfg e) (valid : e.Valid literalCfg r)
    (needed : WordBoundary.demanded (e.fileUnit literalCfg) = true) (runtime : Concrete.Runtime.Interface)
    {word : UInt64} (small : word.toNat < 2 ^ 63) (memory : Memory.State) (caller : Clight.Function)
    (result : Clight.Ident) (locals : ClightSemantics.LocalEnvironment (clightModel linked.program runtime))
    (temps : ClightSemantics.TempEnvironment (clightModel linked.program runtime))
    (continuation : ClightSemantics.Continuation (clightModel linked.program runtime)) :
    ∃ block, (Global.ofProgram linked.program.input).findSymbol (LP64ClightContext.sourceIdentifier "lean_uint64_to_nat") =
        some block ∧ (Global.ofProgram linked.program.input).findFunction (.pointer block Offset.zero) =
        some (.internal wordBody) ∧ ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel linked.program runtime) (Clight1FunctionEntry linked.program runtime)
        (.calling (.internal wordBody) [.long word] (.call (some result) caller locals temps continuation) memory)
        traces (.executing caller .skip continuation locals (temps.set result (.long (Concrete.Runtime.taggedWord word.toNat)))
          finalMemory) ∧ (∀ trace ∈ traces, trace = runtime.emptyTrace) ∧ memory.PreservesExistingBlocks finalMemory := by
  obtain ⟨boundary⟩ := linked.programBoundary valid needed
  exact boundary.smallWordCall runtime small memory caller result locals temps continuation

end

end CertiLean.EndToEnd.Config.WordLinked
