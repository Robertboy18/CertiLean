/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLeanFloatAsm.Standalone
import CertiLeanAsm.Answer
import CertiLeanAsm.Oracles
import CertiLean.Contract.Rows.LeanFloat32

/-!
# One compiled comparison

The theorems of `Standalone` and `Headers` speak about every successful compilation of an entry. This module has one:
the kernel evaluates CompCert4Lean's compiler on the entry that calls `lean_float32_beq` on the two zeros of binary32,
at the configuration of `CertiLeanAsm.Compiled` and with tables of the oracles' answers as there.

- `translate`: `Translate.program source = .OK q`;
- `compile`: `transf_clight_program` compiles `q` to `tp`;
- `exits`: the only behavior of `tp` is termination with the word 1, so the zeros are equal although their bits differ.

`q`, `tp` and the tables are the closed terms of the values that compiled code computes (`def_eval`).
-/

namespace CertiLean.IEEE.Compiled

open CompCert4Lean CompCert4Lean.Backend CompCert4Lean.Driver.Compiler
open CompCert4Lean.Common.Events CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Behaviors
open CertiLean.CompCert.V318 CertiLean.EmitC CertiLean.Source.Claim
open CompCert4Lean.Prototype (cfg)

/-- `lean_float32_beq`, whose parameters have the identifiers 1 and 2. -/
def equal : Clight.Function := Float32HeaderClight.beq .one (.bit0 .one)

/-- Two binary32 words as arguments. -/
def words (a : UInt32 × UInt32) : List CertiLean.Runtime.Scalar := [.float32Bits a.1, .float32Bits a.2]

/-- The words of `+0` and `-0`. -/
def zeros : UInt32 × UInt32 := (0, 0x80000000)

/-- The entry that returns the comparison of the two zeros. -/
def source : Clight.ProgramInput := Standalone.call equal (words zeros)

/-- The CompCert4Lean Clight program of `source`, computed by compiled code. -/
def_eval q : Cfrontend.Clight.program :=
  match Translate.program source with
  | .OK q => q
  | .Error _ => answerClight

/-- The translation of `source` is `q`, checked by the kernel's evaluation. -/
theorem translate : Translate.program source = .OK q := by
  kernel_rfl

/-- The register allocation of each internal function of `q`, computed by compiled code. -/
def_eval allocated : List (RTL.function × LTL.function) :=
  Oracles.allocations cfg Prototype.selectionOracle Prototype.inlineCfg q

/-- The block order of each internal function of `q` after this allocation, computed by compiled code. -/
def_eval ordered : List (LTL.function × List LTL.node) :=
  Oracles.orders cfg Prototype.selectionOracle Prototype.inlineCfg allocated q

/-- The assembly program that the compiler gives for `q`, computed by compiled code. -/
def_eval tp : X86.Asm.program :=
  match transf_clight_program cfg Prototype.selectionOracle Prototype.inlineCfg
      (Oracles.allocation allocated) (Oracles.enumeration ordered) q with
  | .OK tp => tp
  | .Error _ => { prog_defs := [], prog_public := [], prog_main := .xH }

/-- The compile equation, checked by the kernel's evaluation of the whole compiler on `q`. -/
theorem compile : transf_clight_program cfg Prototype.selectionOracle Prototype.inlineCfg
    (Oracles.allocation allocated) (Oracles.enumeration ordered) q = .OK tp := by
  kernel_rfl

/-- The two zeros are equal in the concrete model. -/
theorem equal_zeros : Concrete.FloatFormat.equal zeros.1 zeros.2 = true := by
  kernel_rfl

/-- The only behavior of the compiled program is termination with the word 1. -/
theorem exits (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (X86.Asm.semantics cfg xi tp) b ↔ b = Terminates E0 (Translate.int32 1) := by
  obtain ⟨p, translated, runs⟩ := Standalone.total (fn := equal) (enc := words)
    (res := fun b : Bool => .uint8 b.toUInt8) (inj := boolValue_injective)
    (spec := fun a => Concrete.FloatFormat.equal a.1 a.2) (test := Computes.isInt) (w := 1)
    (fun _ => Tactic.Header.totalCorrect_of_computes boolValue_injective rfl fun a =>
      Tactic.Header.Float32.computes_beq (by decide) a.1 a.2)
    zeros rfl rfl fun _ h => by
      rw [equal_zeros]
      exact Computes.wordCheck_of_isInt h rfl
  obtain rfl : q = p := by
    injection translate.symm.trans translated
  exact runs _ _ _ _ _ _ compile xi b

end CertiLean.IEEE.Compiled
