/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Certify
import CertiLean.Entry

/-!
# The assembly of a call of a `Char` function or constant of `Init` computes the Lean definition

`Char.isUpper`, `Char.toUpper` and `Char.isAlpha` are functions of `Init` on a `Char`, the
`uint32_t` scalar `c.val`. `CertiLean.Certify` certifies them with `certify_imported`, from the
recordings that `recordImported` checks against their modules: `Char.isUpper` and `Char.toUpper`
on the line route, `Char.isAlpha` on the call route; each gets `f.codegen.returns`, whose result
is the Lean definition applied. `computes_witness` (`CertiLean.Entry`) adds at it every premise of
the theorem of the result row, each checked by the kernel, and `computes`: at every external-call
model, the only behaviour of the x86-64 assembly `tp` that CompCert4Lean compiles from the entry
`lean_codegen_entry` calling the function on the argument is to terminate with the empty trace and
`Translate.int32` of the Lean result as a 32-bit word: a `Bool` result as its byte `b.toUInt8`
zero-extended (the row `.uint8`, theorem `computes`), a `Char` result as `c.val` (the row
`.uint32`, theorem `computes_uint32`).
- `Core.isUpper.computes`: `Char.isUpper 'A'` (one example);
- `Core.toUpper.computes`: `Char.toUpper 'a'` (one example);
- `Core.isAlpha.computes`: `Char.isAlpha 'z'` (one example).

`Char.instInhabited`, the instance `⟨'A'⟩` of `Inhabited Char` of `Init`, is a constant: a call
with no arguments. `certify_imported` certifies it here; its `f.codegen.returnsValue` takes
`a : Unit` and the empty list of arguments and returns `.uint32 default.val`, the code point of the
`Char` field `default` of the instance (`Inhabited Char` is a structure with one `Char` field, the
row `.uint32`). `computes_witness` at the call `Char.instInhabited` takes `a := ()`:
- `Core.instInhabited.computes`: `default.val` at `Char.instInhabited`, no arguments (one
  example).

In each namespace `computes_witness` also adds `every`: at every argument, every assembly that
CompCert compiles from the translation of the entry program has the behaviour of `computes` at
that argument (`computesEvery`, from the kernel checks at the one argument; the compile equation
stays a premise). At `Char.instInhabited`, which has no arguments, `every` is that statement for
every assembly compiled from the translation, at every configuration and oracles.
-/

open LeanCodegen.EmitC

computes_witness CertiLean.Core.isUpper
  (call := Char.isUpper 'A')
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

computes_witness CertiLean.Core.toUpper
  (call := Char.toUpper 'a')
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

computes_witness CertiLean.Core.isAlpha
  (call := Char.isAlpha 'z')
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certify_imported Char.instInhabited

computes_witness CertiLean.Core.instInhabited
  (call := Char.instInhabited)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

/--
info: CertiLean.Core.instInhabited.computes : ∀ (xi : CompCert4Lean.Common.ExternalCalls.ExternalCalls)
  (b : CompCert4Lean.Common.Behaviors.program_behavior),
  CompCert4Lean.Common.Behaviors.program_behaves
      (CompCert4Lean.X86.Asm.semantics CompCert4Lean.Prototype.cfg xi CertiLean.Core.instInhabited.tp) b ↔
    b = CompCert4Lean.Common.Behaviors.Terminates CompCert4Lean.Common.Events.E0 (CertiLean.Translate.int32 default.val)
-/
#guard_msgs in
#check @CertiLean.Core.instInhabited.computes
