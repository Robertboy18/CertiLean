/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Computes
import CertiLean.FrontEnd.Read
import CertiLean.FrontEnd.Split

/-!
# The headline theorems with CompCert's C compiler as the compile premise

The forms of `CertiLean.behaves_of_runs`, `CertiLean.headline`, `CertiLean.headlineCalls` and
`CertiLean.computesAt` whose compile premise is CompCert's whole compiler from CompCert C,
`transf_c_program … ctx p = .OK tp`, at every CompCert C program `p` and every fresh-identifier
context `ctx`, with the check premises `simplified : SimplExpr.transl_program ctx p = .OK q'` and
`lowered : generated cfg selectionOracle q' = generated cfg selectionOracle q`: the SimplExpr image
`q'` of `p` generates the same RTL program as the Clight program `q` that `Translate.program` gives
from ours (`translated`); at `q' = q` the second premise is `rfl`. `behaves_of_runs` and
`computesAt` are their original theorems at the compilation of `q` that `compiles_of`
(`FrontEnd.Split`) derives from the three premises, and `headline` and `headlineCalls` are
`behaves_of_runs` at the runs of their checks, as the originals are; the premises of the original
theorems other than the compilation of `q` stay.

Each form also takes `readSource : read t text q = some p`: `p` is the CompCert C program that the
trusted reader and elaborator (`FrontEnd.read`: `parse`, then `Elab.program t` within `q`) give from
the C text `text`. The proofs do not use it (the statements hold at every `p`); it names the program
of the compile premise. At the witnesses (`FrontEnd.Witness`), `text` is the function section that
Lean's emitter prints for the recording, and the kernel checks `readSource` there, so the trusted
items between that text and `p` are `parse` and `Elab.program`, not the lowering `ToClight`.
-/

namespace CertiLean.FrontEnd

open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC.EntryPointClight
open CompCert4Lean.Common.Events
open CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Behaviors
open CompCert4Lean.Cfrontend
open CompCert4Lean.Backend
open CompCert4Lean.X86
open CompCert4Lean.Driver.Compiler

variable {input : Clight.ProgramInput} {callee entry temp : Clight.Ident}
    {fn : Clight.Function} {arguments : List LeanCodegen.Runtime.Scalar}
    {result : LeanCodegen.Runtime.Scalar} {w : UInt32} {c : EndToEnd.EntryCheck.Certificate}
    (checked : EndToEnd.EntryCheck.check input callee entry fn arguments result w c = true)
    {extra : List (Clight.Ident × Clight.GlobDef)}
    (fresh : Declarations.freshCheck input entry extra = true)
    {program : CheckedProgram}
    (entryProgram : program.input =
      zeroParameterProgram (Declarations.extend input extra) entry
        (callEntry callee temp fn arguments))
    (initial : initialCheck program = true) {q : CompCert4Lean.Cfrontend.Clight.program}
    (translated : Translate.program program.input = .OK q)
    {cfg : CompCert4Lean.Config.CompilerConfig} {selectionOracle : Selection.SelectionOracle}
    {inlineCfg : Inlining.InliningConfig} {regallocOracle : Allocation.RegallocOracle}
    {enumerationService : Linearize.EnumerationService} {tp : Asm.program}
    {ctx : SimplExpr.FreshIdentContext} {p : Csyntax.program} {q' : Clight.program}
    (simplified : SimplExpr.transl_program ctx p = .OK q')
    (lowered : generated cfg selectionOracle q' = generated cfg selectionOracle q)
    (compiled : transf_c_program cfg selectionOracle inlineCfg regallocOracle
      enumerationService ctx p = .OK tp)
    {t : Elab.Table} {text : String} (readSource : read t text q = some p)

include initial translated simplified lowered compiled readSource

-- `readSource` names the program of the compile premise; the proof does not need it
set_option linter.unusedSectionVars false in
/-- **CompCert's assembly of a CompCert C program whose SimplExpr image is a Clight program that
runs to a word returns the word (every checked program, every CompCert C program).** If
`program` is a checked program whose initial-state check passes, every initial state of
`program` at `closed` runs to a final state with result `w` (`RunsToFinal`), the Clight of
`program` translates to `q`, SimplExpr translates the CompCert C program `p` at `ctx` to a Clight
program `q'` that generates the same RTL program as `q`, CompCert's `transf_c_program` compiles
`p` to the x86-64 assembly `tp`, and `p` is what `read` gives from a text within `q`, then at every
external-call model `xi` the behaviours of `tp` are exactly `Terminates E0 (Translate.int32 w)`.
It is `CertiLean.behaves_of_runs` at `compiles_of`. -/
theorem behaves_of_runs
    (runs : ∀ state, ClightSemantics.InitialState (clightModel program closed) program.input state →
      EndToEnd.RunsToFinal program closed state w)
    (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔ b = Terminates E0 (Translate.int32 w) :=
  CertiLean.behaves_of_runs initial translated (compiles_of compiled simplified lowered) runs xi b

include fresh entryProgram

include checked in
/-- **The headline theorem from CompCert C (every checked entry, every list of fresh
definitions, every CompCert C program).** `CertiLean.headline` with the compile premise
`transf_c_program … ctx p = .OK tp` at the program `p` that `read` gives from a text within `q`,
and the premises that SimplExpr translates `p` at `ctx` to a
Clight program that generates the same RTL program as the Clight program `q` of `program`: the
behaviours of `tp` are exactly `Terminates E0 (Translate.int32 w)` at every external-call model
`xi`. It is `behaves_of_runs` at `Declarations.runs`. -/
theorem headline (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔ b = Terminates E0 (Translate.int32 w) :=
  behaves_of_runs initial translated simplified lowered compiled readSource
    (Declarations.runs checked fresh program entryProgram _) xi b

/-- **The headline theorem for an entry checked with calls, from CompCert C (every checked entry,
every list of fresh definitions, every CompCert C program).** `CertiLean.headlineCalls` with the
compile premise `transf_c_program … ctx p = .OK tp` at the program `p` that `read` gives from a
text within `q`, and the premises that SimplExpr translates `p` at `ctx` to a Clight program that
generates the same RTL program as the Clight program `q` of `program`. It is `behaves_of_runs` at
`Declarations.runsCalls`. -/
theorem headlineCalls {d : EndToEnd.EntryCheck.Calls.Certificate}
    (checkedCalls : EndToEnd.EntryCheck.Calls.check input callee entry fn arguments result w d =
      true) (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔ b = Terminates E0 (Translate.int32 w) :=
  behaves_of_runs initial translated simplified lowered compiled readSource
    (Declarations.runsCalls checkedCalls fresh program entryProgram _) xi b

omit initial translated simplified lowered compiled readSource fresh entryProgram

-- `readSource` names the program of the compile premise; the proof does not need it
set_option linter.unusedVariables false in
/-- **CompCert's assembly from CompCert C computes the Lean definition (every pipeline input,
every Lean function with an integer result row, every return-type test, every argument, every
CompCert C program).** `CertiLean.computesAt` with the compile premise
`transf_c_program … ctx p = .OK tp` at the program `p` that `read` gives from a text within `q`,
and the premises that SimplExpr translates `p` at `ctx` to a
Clight program that generates the same RTL program as the Clight program `q` of `program`: the
behaviours of `tp` are exactly `Terminates E0 (Translate.int32 (word (f a)))` at every
external-call model `xi`. -/
theorem computesAt {input : EndToEnd.Closing.Input} {program : CheckedProgram}
    {q q' : CompCert4Lean.Cfrontend.Clight.program} {p : Csyntax.program}
    {α : Sort _} {β : Sort _} {f : α → β}
    {enc : α → List LeanCodegen.Runtime.Scalar} {res : β → LeanCodegen.Runtime.Scalar}
    {test : Clight.CType → Bool} {word : β → UInt32}
    (value : ∀ b (function : Clight.Function), test function.returnType = true →
      EndToEnd.EntryCheck.wordCheck function (res b) (word b) = true)
    (returns : ∀ a, EndToEnd.Returns input.program input.function (enc a) (res (f a))) (a : α)
    (checked : Computes.checkAt test input entry (enc a) = true)
    (fresh : Declarations.freshCheck input.program.input entry extra = true)
    (entryProgram : program.input =
      zeroParameterProgram (Declarations.extend input.program.input extra) entry
        (callEntry input.identifier temp input.function (enc a)))
    (initial : initialCheck program = true)
    (translated : Translate.program program.input = .OK q)
    (simplified : SimplExpr.transl_program ctx p = .OK q')
    (lowered : generated cfg selectionOracle q' = generated cfg selectionOracle q)
    (compiled : transf_c_program cfg selectionOracle inlineCfg regallocOracle
      enumerationService ctx p = .OK tp)
    {t : Elab.Table} {text : String} (readSource : read t text q = some p)
    (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔
      b = Terminates E0 (Translate.int32 (word (f a))) :=
  CertiLean.computesAt value returns a checked fresh entryProgram initial translated
    (compiles_of compiled simplified lowered) xi b

/-- info: 'CertiLean.FrontEnd.behaves_of_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms behaves_of_runs
/-- info: 'CertiLean.FrontEnd.headline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms headline
/-- info: 'CertiLean.FrontEnd.headlineCalls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms headlineCalls
/-- info: 'CertiLean.FrontEnd.computesAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms computesAt

end CertiLean.FrontEnd
