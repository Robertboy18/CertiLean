/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Every

/-!
# Two checked calls for one 64-bit result

Both entries use one program, callee, argument list and return proof. Only their
return expressions differ. The second call observes bits 32 through 63.
-/

namespace CertiLean.Wide
open CompCert.V318 CompCert.V318.Concrete EndToEnd EmitC EmitC.EntryPointClight

/-- The second caller casts the saved result to unsigned long before shifting it. -/
def projection (temp : Clight.Ident) (ty : Clight.CType) : Clight.Expr :=
  .binary .shiftRight (.cast (.tempVariable temp ty) ScalarClight.uint64Type)
    (.constInt 32 ScalarClight.signedIntType) ScalarClight.uint64Type

/-- The same call with a different exit expression. -/
def highEntry (callee temp : Clight.Ident) (function : Clight.Function)
    (args : List CertiLean.Runtime.Scalar) : Clight.Function :=
  callEntryOn callee temp function (args.map scalarConstant) (projection temp function.returnType)

/-- The unsigned shift of the temporary gives exactly the top half after conversion to int. -/
theorem observe {ty : Clight.CType} {temp : Clight.Ident} {w : UInt64}
    (wide : Computes.isWide ty = true)
    (p : CheckedProgram) (rt : Concrete.Runtime.Interface)
    (temps : ClightSemantics.TempEnvironment (clightModel p rt)) (memory : Memory.State)
    (found : temps temp = some (.long w)) :
    ∃ value, ClightSemantics.EvalExpr (clightModel p rt)
        (ClightSemantics.emptyLocalEnvironment _) temps memory (projection temp ty) value ∧
      (clightModel p rt).cast value (projection temp ty).typeOf (.int .i32 .signed Clight.noAttr)
        memory = some (.int (w >>> 32).toUInt32) := by
  have cast : (clightModel p rt).cast (.long w) ty ScalarClight.uint64Type memory =
      some (.long w) := by
    cases ty <;> first | rfl | cases wide
  exact ⟨.long (w >>> 32), .binary (.cast (.temp found) cast) .constInt rfl, rfl⟩

/-- Reconstruct the original word, including its sign bit, from the two exit words. -/
theorem recover (w : UInt64) :
    w.toUInt32.toNat + (w >>> 32).toUInt32.toNat * 2^32 = w.toNat := by
  simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rw [show (32 : UInt64).toNat % 64 = 32 by rfl]
  have := w.toNat_lt
  omega

open CompCert4Lean.Common.Events CompCert4Lean.Common.Behaviors CompCert4Lean.X86
open CompCert4Lean.Driver.Compiler

/-- Both assemblies terminate silently and the two exit words together denote exactly `w`. -/
def Reports (cfg : CompCert4Lean.Config.CompilerConfig) (low high : Asm.program) (w : UInt64) : Prop :=
  ∃ lo hi : UInt32, lo.toNat + hi.toNat * 2^32 = w.toNat ∧
    (∀ xi b, program_behaves (Asm.semantics cfg xi low) b ↔
      b = Terminates E0 (Translate.int32 lo)) ∧
    (∀ xi b, program_behaves (Asm.semantics cfg xi high) b ↔
      b = Terminates E0 (Translate.int32 hi))

/-- Read the value from the two observed termination codes. Each code is in the
CompCert semantics, before any operating system truncation. -/
theorem Reports.read {cfg low high w} (reports : Reports cfg low high w)
    {xi lo hi}
    (first : program_behaves (Asm.semantics cfg xi low) (Terminates E0 (Translate.int32 lo)))
    (second : program_behaves (Asm.semantics cfg xi high) (Terminates E0 (Translate.int32 hi))) :
    lo.toNat + hi.toNat * 2^32 = w.toNat := by
  obtain ⟨_, _, bits, lower, upper⟩ := reports
  rw [Values.int32_injective (program_behavior.Terminates.inj ((lower xi _).mp first)).2,
    Values.int32_injective (program_behavior.Terminates.inj ((upper xi _).mp second)).2]
  exact bits

/-- A successful compilation, with independent oracle tables for each entry. -/
def Compiles (cfg : CompCert4Lean.Config.CompilerConfig)
    (q : CompCert4Lean.Cfrontend.Clight.program) (tp : Asm.program) : Prop :=
  ∃ selection inlineCfg alloc order,
    transf_clight_program cfg selection inlineCfg alloc order q = .OK tp

variable {input : Closing.Input} {entry temp : Clight.Ident}
    {extra : List (Clight.Ident × Clight.GlobDef)} {args : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar} {w : UInt64}
    {test : Clight.CType → Bool}

/-- The long-only entry check also admits the unsigned conversion of the high caller. -/
theorem longWide (ty : Clight.CType) (ok : Computes.isLong ty = true) :
    Computes.isWide ty = true := by
  cases ty <;> first | rfl | cases ok

/-- Successful compilations of the two wrappers report the same wide result. -/
def atCall (program : CheckedProgram) (callee : Clight.Ident) (function : Clight.Function)
    (decls : List (Clight.Ident × Clight.GlobDef)) (main slot : Clight.Ident)
    (arguments : List CertiLean.Runtime.Scalar) (word : UInt64) : Prop :=
  let original := Declarations.extend program.input decls
  ∃ q q', Translate.program (zeroParameterProgram original main
      (callEntry callee slot function arguments)) = .OK q ∧
    Translate.program (zeroParameterProgram original main
      (highEntry callee slot function arguments)) = .OK q' ∧
    ∀ cfg low high, Compiles cfg q low → Compiles cfg q' high → Reports cfg low high word

namespace Linked

variable {input : Declarations.LinkedInput}

/-- The full result of a single certified call, from two compilations. The low caller's
initial check suffices because changing the return expression preserves the type of main. -/
theorem computes {p p' : CheckedProgram} {q q' : CompCert4Lean.Cfrontend.Clight.program}
    {cfg : CompCert4Lean.Config.CompilerConfig} {low high : Asm.program}
    (returns : Returns input.program input.function args result)
    (value : scalarValue result = .long w)
    (wide : ∀ ty, test ty = true → Computes.isWide ty = true)
    (checked : input.checkAt test entry args = true)
    (fresh : Declarations.freshCheck input.program.input entry extra = true)
    (lowEntry : p.input = zeroParameterProgram (Declarations.extend input.program.input extra)
      entry (callEntry input.identifier temp input.function args))
    (upperEntry : p'.input = zeroParameterProgram (Declarations.extend input.program.input extra)
      entry (highEntry input.identifier temp input.function args))
    (initial : initialCheck p = true)
    (translated : Translate.program p.input = .OK q)
    (translated' : Translate.program p'.input = .OK q')
    (compiled : Compiles cfg q low) (compiled' : Compiles cfg q' high) :
    Reports cfg low high w := by
  simp only [Declarations.LinkedInput.checkAt, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨newName, types⟩, tested⟩ := checked
  have valid := wide _ tested
  obtain ⟨_, _, _, _, lowOK⟩ := compiled
  obtain ⟨_, _, _, _, highOK⟩ := compiled'
  refine ⟨_, _, recover w, behaves_of_runs initial translated lowOK
    (input.runs returns newName types (Computes.wordCheck_of_isWide valid value) fresh p lowEntry _), ?_⟩
  have initial' := (initialCheck_entry (by rfl) upperEntry lowEntry).trans initial
  exact behaves_of_runs initial' translated' highOK
    (Declarations.LinkedInput.runsWith (input := input)
      (projection := projection temp input.function.returnType) (temp := temp)
      (expressions := args.map scalarConstant) returns newName
      (fun _ locals temps memory => types ▸ evalExprList_scalarConstant locals temps memory args)
      (fun program runtime temps memory found =>
        observe valid program runtime temps memory (found.trans (congrArg some value)))
      fresh p' upperEntry _)

/-- Both wrappers translate, and any successful compilations of those translations
report the given result. -/
def At (source : Declarations.LinkedInput) (decls : List (Clight.Ident × Clight.GlobDef))
    (main slot : Clight.Ident) (arguments : List CertiLean.Runtime.Scalar) (word : UInt64) : Prop :=
  atCall source.program source.identifier source.function decls main slot arguments word

/-- Reuse the original low entry checks and translation at any arguments of the same
types. Only the two compilation equations remain to instantiate at the new call. -/
theorem every {p : CheckedProgram} {q : CompCert4Lean.Cfrontend.Clight.program}
    {seed : List CertiLean.Runtime.Scalar}
    (returns : Returns input.program input.function args result)
    (value : scalarValue result = .long w)
    (wide : ∀ ty, test ty = true → Computes.isWide ty = true)
    (types : args.map scalarCType = seed.map scalarCType)
    (checked : input.checkAt test entry seed = true)
    (fresh : Declarations.freshCheck input.program.input entry extra = true)
    (lowEntry : p.input = zeroParameterProgram (Declarations.extend input.program.input extra)
      entry (callEntry input.identifier temp input.function seed))
    (initial : initialCheck p = true)
    (translated : Translate.program p.input = .OK q) :
    At input extra entry temp args w := by
  let wrap (f : Clight.Function) : CheckedProgram :=
    ⟨zeroParameterProgram (Declarations.extend input.program.input extra) entry f,
      input.program.composites, input.program.compositeCheck⟩
  let lo := wrap (callEntry input.identifier temp input.function args)
  let hi := wrap (highEntry input.identifier temp input.function args)
  rw [lowEntry] at translated
  obtain ⟨_, lower⟩ := Computes.translates (p₂ := lo.input) (by rfl) translated
  obtain ⟨_, upper⟩ := Computes.translates (p₂ := hi.input) (by rfl) translated
  exact ⟨_, _, lower, upper, fun _ _ _ =>
    computes (input := input) (temp := temp) (p := lo) (p' := hi) returns value wide
      (by unfold Declarations.LinkedInput.checkAt at checked ⊢; rw [types]; exact checked) fresh rfl rfl
      ((initialCheck_callEntry (p₁ := lo) rfl lowEntry).trans initial) lower upper⟩

end Linked

/-- The full result of a single certified call, from two compilations. The low caller's
initial check suffices because changing the return expression preserves the type of main. -/
theorem computes {p p' : CheckedProgram} {q q' : CompCert4Lean.Cfrontend.Clight.program}
    {cfg : CompCert4Lean.Config.CompilerConfig} {low high : Asm.program}
    (returns : Returns input.program input.function args result)
    (value : scalarValue result = .long w)
    (wide : ∀ ty, test ty = true → Computes.isWide ty = true)
    (checked : Computes.checkAt test input entry args = true)
    (fresh : Declarations.freshCheck input.program.input entry extra = true)
    (lowEntry : p.input = zeroParameterProgram (Declarations.extend input.program.input extra)
      entry (callEntry input.identifier temp input.function args))
    (upperEntry : p'.input = zeroParameterProgram (Declarations.extend input.program.input extra)
      entry (highEntry input.identifier temp input.function args))
    (initial : initialCheck p = true)
    (translated : Translate.program p.input = .OK q)
    (translated' : Translate.program p'.input = .OK q')
    (compiled : Compiles cfg q low) (compiled' : Compiles cfg q' high) :
    Reports cfg low high w :=
  Linked.computes (input := .ofClosing input (Computes.of_checkAt checked).1)
    returns value wide (Declarations.LinkedInput.checkAt_ofClosing checked) fresh
    lowEntry upperEntry initial translated translated' compiled compiled'

/-- Both wrappers translate, and any successful compilations of those translations
report the given result. -/
def At (source : Closing.Input) (decls : List (Clight.Ident × Clight.GlobDef))
    (main slot : Clight.Ident) (arguments : List CertiLean.Runtime.Scalar) (word : UInt64) : Prop :=
  atCall source.program source.identifier source.function decls main slot arguments word

/-- Reuse the original low entry checks and translation at any arguments of the same
types. Only the two compilation equations remain to instantiate at the new call. -/
theorem every {p : CheckedProgram} {q : CompCert4Lean.Cfrontend.Clight.program}
    {seed : List CertiLean.Runtime.Scalar}
    (returns : Returns input.program input.function args result)
    (value : scalarValue result = .long w)
    (wide : ∀ ty, test ty = true → Computes.isWide ty = true)
    (types : args.map scalarCType = seed.map scalarCType)
    (checked : Computes.checkAt test input entry seed = true)
    (fresh : Declarations.freshCheck input.program.input entry extra = true)
    (lowEntry : p.input = zeroParameterProgram (Declarations.extend input.program.input extra)
      entry (callEntry input.identifier temp input.function seed))
    (initial : initialCheck p = true)
    (translated : Translate.program p.input = .OK q) :
    At input extra entry temp args w :=
  Linked.every (input := .ofClosing input (Computes.of_checkAt checked).1)
    returns value wide types (Declarations.LinkedInput.checkAt_ofClosing checked) fresh
    lowEntry initial translated

end CertiLean.Wide
