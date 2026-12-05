/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.EntryCheck
import CertiLean.ClightAsm
import CertiLean.Hypotheses
import CertiLean.Initial

/-!
# The headline theorem: CompCert's assembly of a checked entry returns its word

`headline`, for every entry whose check passes (`EntryCheck.check … = true`, every entry and
certificate) and every checked program of its entry program: if the program's Clight translates
(`Translate.program`) to CompCert4Lean's Clight program `q` and CompCert compiles `q` to the x86-64
assembly `tp` (`transf_clight_program`, at every configuration and oracle), then, at every
external-call model, the only behaviour of `tp` is to terminate with the empty trace and the result
`Translate.int32 word` that the check certified.

The checks are `EntryCheck.check` and `initialCheck` (an initial state exists:
`initialCheck_sound`). It holds under the one hypothesis of `Hypotheses`, a theorem argument and
not an axiom:
* H1 `ClightAgrees`: the translation runs as our Clight program does (the Clight simulation).
-/

namespace CertiLean

open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC.EntryPointClight
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Events
open CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Smallstep
open CompCert4Lean.Common.Behaviors
open CompCert4Lean.Cfrontend
open CompCert4Lean.Backend
open CompCert4Lean.X86
open CompCert4Lean.Driver.Compiler

/-- **The headline theorem (every checked entry, under `Hypotheses`).** If the check of an entry
passes, `program` is a checked program of its entry program whose initial-state check passes, the
Clight of `program` translates to `q`, and CompCert's `transf_clight_program` compiles `q` to the
x86-64 assembly `tp`, then at every external-call model `xi` the behaviours of `tp` are exactly
`Terminates E0 (Translate.int32 w)`: the assembly terminates, with the result `w` that the check
certified, and does nothing else. -/
theorem headline {input : Clight.ProgramInput} {callee entry temp : Clight.Ident}
    {fn : Clight.Function} {arguments : List LeanCodegen.Runtime.Scalar}
    {result : LeanCodegen.Runtime.Scalar} {w : UInt32} {c : EndToEnd.EntryCheck.Certificate}
    (checked : EndToEnd.EntryCheck.check input callee entry fn arguments result w c = true)
    {program : CheckedProgram}
    (entryProgram : program.input =
      zeroParameterProgram input entry (callEntry callee temp fn arguments))
    (initial : initialCheck program = true) (H : Hypotheses program) {q : Clight.program}
    (translated : Translate.program program.input = .OK q)
    {cfg : CompCert4Lean.Config.CompilerConfig} {selectionOracle : Selection.SelectionOracle}
    {inlineCfg : Inlining.InliningConfig} {regallocOracle : Allocation.RegallocOracle}
    {enumerationService : Linearize.EnumerationService} {tp : Asm.program}
    (compiled : transf_clight_program cfg selectionOracle inlineCfg regallocOracle
      enumerationService q = .OK tp)
    (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔ b = Terminates E0 (Translate.int32 w) :=
  ClightAsm.asm_behaves_iff compiled
    (H.clight q translated w (initialCheck_sound initial closed)
      (fun state start =>
        EndToEnd.EntryCheck.check_sound checked program entryProgram closed state start) xi)
    trivial b

end CertiLean
