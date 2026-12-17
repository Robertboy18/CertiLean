/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Layers
import CertiLean.Simulation.Concrete.WordNat

/-!
# Literal rules together with the allocating-word rule

The combined interface retains every old literal call. Its exact call relation
also records any behavior supplied by the base runtime; adding the word rule
does not assert determinism or replace a base rule at the same external.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.WordLiteralBridge

open CertiLean.EmitC

/-- The existing literal interface extended by the existing allocating-word rule. -/
abbrev combined (base : Runtime.Interface) : Runtime.Interface :=
  WordNatRuntimeLayer.extend (LiteralRuntimeLayer.extend base)

/-- Decimal rules inspect only the trace type and empty trace of their runtime. -/
theorem cstrCall_externalUnion_iff
    {runtime : Runtime.Interface}
    {added : Clight.ExternalFunction → List Value → Memory.State → runtime.Trace → Value → Memory.State → Prop}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : runtime.Trace} {result : Value} :
    CstrToNatRuntimeLayer.Call (externalUnion runtime added) external arguments memory trace result finalMemory ↔
      CstrToNatRuntimeLayer.Call runtime external arguments memory trace result finalMemory := by
  constructor
  · intro call
    exact CstrToNatRuntimeLayer.Call.rec (base := (externalUnion runtime added))
      (motive := fun trace result finalMemory _ =>
        CstrToNatRuntimeLayer.Call runtime external arguments memory trace result finalMemory)
      (fun {_ _ _ _ _} argumentMemory small external_eq arguments_eq trace_eq result_eq finalMemory_eq =>
        .immediate argumentMemory small external_eq arguments_eq trace_eq result_eq finalMemory_eq)
      (fun {_ _ _ _ _} argumentMemory large external_eq arguments_eq trace_eq result_eq transition =>
        .mpz argumentMemory large external_eq arguments_eq trace_eq result_eq transition) call
  · intro call
    exact CstrToNatRuntimeLayer.Call.rec (base := runtime)
      (motive := fun trace result finalMemory _ =>
        CstrToNatRuntimeLayer.Call (externalUnion runtime added) external arguments memory trace result finalMemory)
      (fun {_ _ _ _ _} argumentMemory small external_eq arguments_eq trace_eq result_eq finalMemory_eq =>
        .immediate argumentMemory small external_eq arguments_eq trace_eq result_eq finalMemory_eq)
      (fun {_ _ _ _ _} argumentMemory large external_eq arguments_eq trace_eq result_eq transition =>
        .mpz argumentMemory large external_eq arguments_eq trace_eq result_eq transition) call

/-- String rules inspect only the trace type and empty trace of their runtime. -/
theorem stringCall_externalUnion_iff
    {runtime : Runtime.Interface}
    {added : Clight.ExternalFunction → List Value → Memory.State → runtime.Trace → Value → Memory.State → Prop}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : runtime.Trace} {result : Value} :
    StringRuntimeLayer.Call (externalUnion runtime added) external arguments memory trace result finalMemory ↔
      StringRuntimeLayer.Call runtime external arguments memory trace result finalMemory := by
  constructor
  · intro call
    exact StringRuntimeLayer.Call.rec (base := (externalUnion runtime added))
      (motive := fun trace result finalMemory _ =>
        StringRuntimeLayer.Call runtime external arguments memory trace result finalMemory)
      (fun {_ _ _ _ _ _ _} argumentMemory argumentValues external_eq arguments_eq trace_eq result_eq transition =>
        .string argumentMemory argumentValues external_eq arguments_eq trace_eq result_eq transition) call
  · intro call
    exact StringRuntimeLayer.Call.rec (base := runtime)
      (motive := fun trace result finalMemory _ =>
        StringRuntimeLayer.Call (externalUnion runtime added) external arguments memory trace result finalMemory)
      (fun {_ _ _ _ _ _ _} argumentMemory argumentValues external_eq arguments_eq trace_eq result_eq transition =>
        .string argumentMemory argumentValues external_eq arguments_eq trace_eq result_eq transition) call

/-- Word rules also transport in both directions through arbitrary added calls. -/
theorem wordCall_externalUnion_iff
    {runtime : Runtime.Interface}
    {added : Clight.ExternalFunction → List Value → Memory.State → runtime.Trace → Value → Memory.State → Prop}
    {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : runtime.Trace} {result : Value} :
    WordNatRuntimeLayer.Call (externalUnion runtime added) external arguments memory trace result finalMemory ↔
      WordNatRuntimeLayer.Call runtime external arguments memory trace result finalMemory := by
  constructor
  · intro call
    exact WordNatRuntimeLayer.Call.rec (runtime := (externalUnion runtime added))
      (motive := fun external arguments memory trace result finalMemory _ =>
        WordNatRuntimeLayer.Call runtime external arguments memory trace result finalMemory)
      (fun {_ _ _} large transition => .allocate large transition) call
  · intro call
    exact WordNatRuntimeLayer.Call.rec (runtime := runtime)
      (motive := fun external arguments memory trace result finalMemory _ =>
        WordNatRuntimeLayer.Call (externalUnion runtime added) external arguments memory trace result finalMemory)
      (fun {_ _ _} large transition => .allocate large transition) call

theorem cstrTransported : Transported CstrToNatRuntimeLayer.Call :=
  fun call => cstrCall_externalUnion_iff.mp call

theorem stringTransported : Transported StringRuntimeLayer.Call :=
  fun call => stringCall_externalUnion_iff.mp call

/-- All string rules remain available after adding decimal and word rules. -/
theorem includesString (base : Runtime.Interface) : Includes StringRuntimeLayer.Call (combined base) :=
  ((includes_externalUnion stringTransported base).lift stringTransported
    (CstrToNatRuntimeLayer.Call (StringRuntimeLayer.extend base))).lift stringTransported
      (WordNatRuntimeLayer.Call (LiteralRuntimeLayer.extend base))

/-- All decimal rules remain available after adding word rules. -/
theorem includesCstr (base : Runtime.Interface) : Includes CstrToNatRuntimeLayer.Call (combined base) :=
  (includes_externalUnion cstrTransported (StringRuntimeLayer.extend base)).lift cstrTransported
    (WordNatRuntimeLayer.Call (LiteralRuntimeLayer.extend base))

/-- The new allocating-word boundary is explicit in the combined runtime. -/
theorem includesWord (base : Runtime.Interface) : Includes WordNatRuntimeLayer.Call (combined base) :=
  WordNatRuntimeLayer.includes (LiteralRuntimeLayer.extend base)

/-- Every call of the old combined literal interface is retained verbatim. -/
theorem preservesLiteralCall
    {base : Runtime.Interface} {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (call : (LiteralRuntimeLayer.extend base).externalCall external arguments memory trace result finalMemory) :
    (combined base).externalCall external arguments memory trace result finalMemory :=
  Or.inl call

/-- The exact four-way call relation, including all outcomes already supplied by the base. -/
theorem call_iff
    {base : Runtime.Interface} {external : Clight.ExternalFunction} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value} :
    (combined base).externalCall external arguments memory trace result finalMemory ↔
      base.externalCall external arguments memory trace result finalMemory ∨
      StringRuntimeLayer.Call base external arguments memory trace result finalMemory ∨
      CstrToNatRuntimeLayer.Call base external arguments memory trace result finalMemory ∨
      WordNatRuntimeLayer.Call base external arguments memory trace result finalMemory := by
  change ((base.externalCall external arguments memory trace result finalMemory ∨
    StringRuntimeLayer.Call base external arguments memory trace result finalMemory) ∨
    CstrToNatRuntimeLayer.Call (StringRuntimeLayer.extend base) external arguments memory trace result finalMemory) ∨
    WordNatRuntimeLayer.Call (LiteralRuntimeLayer.extend base) external arguments memory trace result finalMemory ↔ _
  have decimal := @cstrCall_externalUnion_iff base (StringRuntimeLayer.Call base)
    external arguments memory finalMemory trace result
  have wordInner := @wordCall_externalUnion_iff base (StringRuntimeLayer.Call base)
    external arguments memory finalMemory trace result
  have wordOuter := @wordCall_externalUnion_iff (StringRuntimeLayer.extend base)
    (CstrToNatRuntimeLayer.Call (StringRuntimeLayer.extend base))
    external arguments memory finalMemory trace result
  constructor
  · rintro (((old | string) | cstr) | word)
    · exact Or.inl old
    · exact Or.inr (Or.inl string)
    · exact Or.inr (Or.inr (Or.inl (decimal.mp cstr)))
    · exact Or.inr (Or.inr (Or.inr (wordInner.mp (wordOuter.mp word))))
  · rintro (old | string | cstr | word)
    · exact Or.inl (Or.inl (Or.inl old))
    · exact Or.inl (Or.inl (Or.inr string))
    · exact Or.inl (Or.inr (decimal.mpr cstr))
    · exact Or.inr (wordOuter.mpr (wordInner.mpr word))

/-- Adding the word rule changes no calls at another external. -/
theorem other_iff
    {base : Runtime.Interface} {external : Clight.ExternalFunction}
    (other : external ≠ WordNatRuntimeLayer.external) {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value} :
    (combined base).externalCall external arguments memory trace result finalMemory ↔
      (LiteralRuntimeLayer.extend base).externalCall external arguments memory trace result finalMemory :=
  WordNatRuntimeLayer.other_iff other

/-- The decimal literal layer does not own the word allocator's external. -/
theorem cstr_not_word
    {base : Runtime.Interface} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value} :
    ¬ CstrToNatRuntimeLayer.Call base WordNatRuntimeLayer.external arguments memory trace result finalMemory := by
  intro call
  have different : WordNatRuntimeLayer.external ≠ LiteralCallExecution.cstrExternal LP64ClightContext.context := by
    intro equal
    have names := congrArg (fun external => match external with | .external name _ => name | _ => "") equal
    exact (by decide +kernel : ("lean_big_uint64_to_nat" : String) ≠ "lean_cstr_to_nat") names
  cases call with
  | immediate _ _ external_eq _ _ _ _ => exact different external_eq
  | mpz _ _ external_eq _ _ _ _ => exact different external_eq

/-- The string literal layer does not own the word allocator's external. -/
theorem string_not_word
    {base : Runtime.Interface} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value} :
    ¬ StringRuntimeLayer.Call base WordNatRuntimeLayer.external arguments memory trace result finalMemory := by
  intro call
  have different : WordNatRuntimeLayer.external ≠ LiteralCallExecution.stringExternal LP64ClightContext.context := by
    intro equal
    have names := congrArg (fun external => match external with | .external name _ => name | _ => "") equal
    exact (by decide +kernel : ("lean_big_uint64_to_nat" : String) ≠ "lean_mk_string_unchecked") names
  cases call with
  | string _ _ external_eq _ _ _ _ => exact different external_eq

/-- The old literal layer adds no behavior at the word allocator's external. -/
theorem literal_at_word_iff
    {base : Runtime.Interface} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value} :
    (LiteralRuntimeLayer.extend base).externalCall WordNatRuntimeLayer.external arguments memory trace result finalMemory ↔
      base.externalCall WordNatRuntimeLayer.external arguments memory trace result finalMemory := by
  change (base.externalCall _ _ _ _ _ _ ∨ StringRuntimeLayer.Call base _ _ _ _ _ _) ∨
    CstrToNatRuntimeLayer.Call (StringRuntimeLayer.extend base) _ _ _ _ _ _ ↔ _
  have noDecimal := @cstr_not_word (StringRuntimeLayer.extend base) arguments memory finalMemory trace result
  simp only [noDecimal, string_not_word, or_false]

/-- Exact behavior at the word external retains any overlapping base outcomes. -/
theorem at_word_iff
    {base : Runtime.Interface} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value} :
    (combined base).externalCall WordNatRuntimeLayer.external arguments memory trace result finalMemory ↔
      base.externalCall WordNatRuntimeLayer.external arguments memory trace result finalMemory ∨
      WordNatRuntimeLayer.Call base WordNatRuntimeLayer.external arguments memory trace result finalMemory := by
  rw [call_iff]
  simp only [string_not_word, cstr_not_word, false_or]

/-- Exactness without a base disjunct requires the explicit exclusion of that base call. -/
theorem at_word_exact
    {base : Runtime.Interface} {arguments : List Value}
    {memory finalMemory : Memory.State} {trace : base.Trace} {result : Value}
    (excluded : ¬ base.externalCall WordNatRuntimeLayer.external arguments memory trace result finalMemory) :
    (combined base).externalCall WordNatRuntimeLayer.external arguments memory trace result finalMemory ↔
      WordNatRuntimeLayer.Call base WordNatRuntimeLayer.external arguments memory trace result finalMemory := by
  rw [at_word_iff]
  exact or_iff_right excluded

/-- A runtime admitting all three rules is unchanged by the combined extension. -/
theorem combined_eq
    {runtime : Runtime.Interface} (strings : Includes StringRuntimeLayer.Call runtime)
    (decimals : Includes CstrToNatRuntimeLayer.Call runtime) (words : Includes WordNatRuntimeLayer.Call runtime) :
    combined runtime = runtime := by
  change WordNatRuntimeLayer.extend (CstrToNatRuntimeLayer.extend (StringRuntimeLayer.extend runtime)) = runtime
  have strings_eq : StringRuntimeLayer.extend runtime = runtime := strings.externalUnion_eq
  have decimals_eq : CstrToNatRuntimeLayer.extend runtime = runtime := decimals.externalUnion_eq
  have words_eq : WordNatRuntimeLayer.extend runtime = runtime := words.externalUnion_eq
  rw [strings_eq, decimals_eq, words_eq]

/-- Allocation is inhabited for every initial memory at every large word. -/
theorem allocation_exists (base : Runtime.Interface) (memory : Memory.State) (word : UInt64)
    (large : 2 ^ 63 ≤ word.toNat) :
    ∃ finalMemory, ObjectAllocationMemory memory finalMemory ∧
      (combined base).externalCall WordNatRuntimeLayer.external [.long word] memory base.emptyTrace
        (.pointer memory.nextBlock Offset.zero) finalMemory := by
  obtain ⟨finalMemory, transition⟩ := ObjectAllocationMemory.exists_transition memory
  exact ⟨finalMemory, transition, (includesWord base).call (.allocate large transition)⟩

/-- The abstract allocation witness gives an actual Clight external step. -/
theorem allocation_step_exists (base : Runtime.Interface) (program : CheckedProgram)
    (entry : ClightSemantics.FunctionEntry (clightModel program (combined base)))
    (memory : Memory.State) (word : UInt64) (large : 2 ^ 63 ≤ word.toNat)
    (continuation : ClightSemantics.Continuation (clightModel program (combined base))) :
    ∃ finalMemory, ObjectAllocationMemory memory finalMemory ∧
      ClightSemantics.Step (clightModel program (combined base)) entry
        (.calling (RuntimeHeaderClight.externalFundef LP64ClightContext.context (WordBoundary.bigSpec LP64ClightContext.context))
          [.long word] continuation memory) base.emptyTrace
        (.returning (.pointer memory.nextBlock Offset.zero) continuation finalMemory) := by
  obtain ⟨finalMemory, transition⟩ := ObjectAllocationMemory.exists_transition memory
  exact ⟨finalMemory, transition, WordNatRuntimeLayer.step (includesWord base) large transition continuation⟩

end CertiLean.CompCert.V318.Concrete.Runtime.WordLiteralBridge
