/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.WordProgram
import CertiLean.Simulation.Concrete.Layers.WordLiteralBridge
import CertiLean.Runtime.Header.Extension

/-! The word boundary of the same certified assembly used by a literal caller. -/

namespace CertiLean.CompCert.V318.Concrete.WordProgramBoundary

open CertiLean.EmitC

local notation "ctx" => LP64ClightContext.context

/-- Derive both word definitions from the successful supplement of this certificate's exact
surface unit. The checked input is the caller's input, not a separately assembled program. -/
def ofBuild
    {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {base header : Program.HeaderBoundary} {main : Clight.Ident}
    (certified : Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      ctx header main)
    {program : CheckedProgram} (checkedInput : program.input = certified.program)
    (literalHeader : Clight1.LiteralRuntimeHeader.BoundaryCertificate ctx base)
    (needed : WordBoundary.demanded certified.surfaceUnit = true)
    (built : WordBoundary.build ctx rfl base certified.surfaceUnit = .ok header) :
    WordProgramBoundary program := by
  have members := WordBoundary.required_mem_of_assemble needed built
    certified.clight.lower_eq certified.assemble_eq
  exact {
    moduleName := moduleName
    declarationNames := declarationNames
    output := output
    resolved := resolved
    runtimeBoundary := runtimeBoundary
    runtimeHeader := header
    main := main
    certified := certified
    checkedInput := checkedInput
    literalHeader := literalHeader.mono (WordBoundary.base_subset_of_build built)
    wrapperMember := checkedInput.symm ▸ members.1
    allocatorMember := checkedInput.symm ▸ members.2 }

end CertiLean.CompCert.V318.Concrete.WordProgramBoundary

namespace CertiLean.CompCert.V318.Concrete.Runtime.WordLiteralBridge

/-- The old decimal and string inclusions survive adding the word rule. -/
theorem includes_wordExtension {runtime : Runtime.Interface}
    (cstr : Includes CstrToNatRuntimeLayer.Call runtime)
    (string : Includes StringRuntimeLayer.Call runtime) :
    Includes CstrToNatRuntimeLayer.Call (WordNatRuntimeLayer.extend runtime) ∧
      Includes StringRuntimeLayer.Call (WordNatRuntimeLayer.extend runtime) ∧
      Includes WordNatRuntimeLayer.Call (WordNatRuntimeLayer.extend runtime) :=
  ⟨cstr.lift cstrTransported (WordNatRuntimeLayer.Call runtime),
    string.lift stringTransported (WordNatRuntimeLayer.Call runtime),
    WordNatRuntimeLayer.includes runtime⟩

/-- If the old literal rules are already included, their combined extension adds only the word
rule. It is not equal to the old runtime unless the old runtime also includes that rule. -/
theorem wordExtension_eq_combined {runtime : Runtime.Interface}
    (cstr : Includes CstrToNatRuntimeLayer.Call runtime)
    (string : Includes StringRuntimeLayer.Call runtime) :
    WordNatRuntimeLayer.extend runtime = combined runtime := by
  change WordNatRuntimeLayer.extend runtime =
    WordNatRuntimeLayer.extend (LiteralRuntimeLayer.extend runtime)
  change WordNatRuntimeLayer.extend runtime =
    WordNatRuntimeLayer.extend (CstrToNatRuntimeLayer.extend (StringRuntimeLayer.extend runtime))
  have strings_eq : StringRuntimeLayer.extend runtime = runtime := string.externalUnion_eq
  have decimals_eq : CstrToNatRuntimeLayer.extend runtime = runtime := cstr.externalUnion_eq
  rw [strings_eq, decimals_eq]

/-- All old external outcomes survive, with the same arguments, trace, value and memory. -/
theorem preservesCall_wordExtension
    {runtime : Runtime.Interface} {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : runtime.Trace} {result : Value}
    (call : runtime.externalCall external arguments memory trace result finalMemory) :
    (WordNatRuntimeLayer.extend runtime).externalCall external arguments memory trace result
      finalMemory := Or.inl call

end CertiLean.CompCert.V318.Concrete.Runtime.WordLiteralBridge
