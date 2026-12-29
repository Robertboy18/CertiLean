/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Backend
import CertiLean.EndToEnd.EntryCheck.Calls
import CertiLeanAsm.ClightAsm
import CertiLeanAsm.Declarations
import CertiLeanAsm.Hypotheses
import CertiLeanAsm.Initial
import CertiLeanAsm.Lockstep

/-!
# The headline theorem: CompCert's assembly of a checked entry returns its word

`headline`, for every entry whose check passes (`EntryCheck.check … = true`, every entry and
certificate), every list `extra` of definitions with distinct names that the program of the entry
does not define and that are not the entry (`Declarations.freshCheck … = true`), and every checked
program of its entry program with `extra` appended to the definitions of the program before the
entry (`Declarations.extend`): if the program's Clight translates (`Translate.program`) to
CompCert4Lean's Clight program `q` and CompCert compiles `q` to the x86-64 assembly `tp`
(`transf_clight_program`, at every configuration and oracle), then, at every external-call model,
the only behaviour of `tp` is to terminate with the empty trace and the result
`Translate.int32 word` that the check certified. The appended definitions are any fresh
definitions, for example the external declarations of the imported module initializers
(`Declarations.initializers`): the module initializer of the program calls them, and CompCert
compiles only a program that defines every global it references. At `extra := []` the entry
program is that of the check itself.

`headlineCalls` is the same statement at the second entry check, `EntryCheck.Calls.check` (an entry
whose function calls internal functions of the lowered file, with the certificate
`EntryCheck.Calls.Certificate` and its fuel), for every such entry and certificate. Both are
corollaries of `behaves_of_runs`, for every checked program: if its initial-state check passes,
every initial state at `closed` runs to a final state with result `w` (`RunsToFinal`), and its
Clight translates to `q` that CompCert compiles to `tp`, then the only behaviour of `tp` is to
terminate with the empty trace and `Translate.int32 w`. The Clight run of the entry program is
`Declarations.runs` for `headline` and `Declarations.runsCalls` for `headlineCalls`.

The checks are `EntryCheck.check` (or `EntryCheck.Calls.check`), `Declarations.freshCheck` and
`initialCheck` (an initial state exists: `initialCheck_sound`). The Clight part is the one field of
`Hypotheses`:
* H1 `ClightAgrees`: the translation runs as our Clight program does (the Clight simulation).

H1 is proved for every checked program (`Lockstep.hypotheses`), so `behaves_of_runs` takes it from
that proof: H1 is discharged. The checks, the program identity (`entryProgram`), the translation
(`translated`) and the successful compilation (`compiled`) remain premises. `Witness`,
`Witness.Identity` and `Witness.Classify` prove all of them together for `headline`, and
`Witness.AddOne` for `headlineCalls`, at one example each.
-/

namespace CertiLean

open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC.EntryPointClight
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Events
open CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Smallstep
open CompCert4Lean.Common.Behaviors
open CompCert4Lean.Cfrontend
open CompCert4Lean.Backend
open CompCert4Lean.X86
open CompCert4Lean.Driver.Compiler

/-- A model with no external transitions witnesses that the domain of
external-call models is inhabited. The proof still covers all models. -/
private theorem externalModels : Nonempty ExternalCalls := by
  let none : extcall_sem := fun _ _ _ _ _ _ => False
  have laws : ∀ sg, extcall_properties none sg := by
    intro sg
    constructor <;> intros <;> contradiction
  exact ⟨⟨⟨fun _ _ => none, fun _ => laws⟩, ⟨fun _ _ => none, fun _ => laws⟩⟩⟩

/-- x86-64 assembly with the exact event traces of CompCert4Lean. -/
def x86Target (cfg : CompCert4Lean.Config.CompilerConfig) :
    EndToEnd.Target Asm.program ExternalCalls program_behavior where
  behaves tp xi := program_behaves (Asm.semantics cfg xi tp)
  returns w := Terminates E0 (Translate.int32 w)
  worlds := externalModels
  faithful := fun _ _ h => Values.int32_injective (program_behavior.Terminates.inj h).2

/-- Record a successful translation and compilation with any valid oracle choices. -/
def compiledX86 (cfg : CompCert4Lean.Config.CompilerConfig) (p : CheckedProgram)
    (tp : Asm.program) : Prop :=
  ∃ q selection inlineCfg allocation order,
    Translate.program p.input = .OK q ∧
    transf_clight_program cfg selection inlineCfg allocation order q = .OK tp

/-- The CompCert4Lean backend discharges the generic preservation obligation.
The initial state comes from the entry proof, independently of the compiler. -/
theorem x86Correct (cfg : CompCert4Lean.Config.CompilerConfig) :
    (x86Target cfg).Correct (fun p => EndToEnd.EntryResult p closed) (compiledX86 cfg) := by
  rintro p tp w ⟨q, selection, inlineCfg, allocation, order, translated, compiled⟩ entry xi b
  exact ClightAsm.asm_behaves_iff compiled
    (Lockstep.hypotheses.clight q translated w entry.initial entry.runs xi) trivial b

variable {input : Clight.ProgramInput} {callee entry temp : Clight.Ident}
    {fn : Clight.Function} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar} {w : UInt32} {c : EndToEnd.EntryCheck.Certificate}
    (checked : EndToEnd.EntryCheck.check input callee entry fn arguments result w c = true)
    {extra : List (Clight.Ident × Clight.GlobDef)}
    (fresh : Declarations.freshCheck input entry extra = true)
    {program : CheckedProgram}
    (entryProgram : program.input =
      zeroParameterProgram (Declarations.extend input extra) entry
        (callEntry callee temp fn arguments))
    (initial : initialCheck program = true) {q : Clight.program}
    (translated : Translate.program program.input = .OK q)
    {cfg : CompCert4Lean.Config.CompilerConfig} {selectionOracle : Selection.SelectionOracle}
    {inlineCfg : Inlining.InliningConfig} {regallocOracle : Allocation.RegallocOracle}
    {enumerationService : Linearize.EnumerationService} {tp : Asm.program}
    (compiled : transf_clight_program cfg selectionOracle inlineCfg regallocOracle
      enumerationService q = .OK tp)

include initial translated compiled

/-- **CompCert's assembly of a Clight program that runs to a word returns the word (every checked
program).** If `program` is a checked program whose initial-state check passes, every initial
state of `program` at the runtime interface `closed` runs by the Clight steps of `clightModel` to
a final state with result `w` (`RunsToFinal`), the Clight of `program` translates to `q`, and
CompCert's `transf_clight_program` compiles `q` to the x86-64 assembly `tp`, then at every
external-call model `xi` the behaviours of `tp` are exactly `Terminates E0 (Translate.int32 w)`.
H1 is `Lockstep.hypotheses`; the assembly part is `ClightAsm.asm_behaves_iff`. `headline` and
`headlineCalls` are this theorem at the run that their entry checks give. -/
theorem behaves_of_runs
    (runs : ∀ state, ClightSemantics.InitialState (clightModel program closed) program.input state →
      EndToEnd.RunsToFinal program closed state w)
    (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔ b = Terminates E0 (Translate.int32 w) :=
  x86Correct cfg (p := program) (a := tp) (w := w)
    ⟨q, selectionOracle, inlineCfg, regallocOracle, enumerationService, translated, compiled⟩
    ⟨initialCheck_sound initial closed, runs⟩ xi b

include fresh entryProgram

include checked in
/-- **The headline theorem (every checked entry, every list of fresh definitions).** If the check
of an entry passes, the definitions `extra` have distinct names that are neither names of
definitions of `input` nor `entry` (`Declarations.freshCheck`), `program` is a checked program of
the entry program of `input` with `extra` appended to its definitions (`Declarations.extend`)
whose initial-state check passes, the Clight of `program` translates to `q`, and CompCert's
`transf_clight_program` compiles `q` to the x86-64 assembly `tp`, then at every external-call model
`xi` the behaviours of `tp` are exactly `Terminates E0 (Translate.int32 w)`: the assembly
terminates, with the result `w` that the check certified, and does nothing else. The definitions
of `extra` are any fresh definitions, for example the imported module initializers
(`Declarations.initializers`); at `extra := []` the entry program is that of the check. It is
`behaves_of_runs` at `Declarations.runs`. -/
theorem headline (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔ b = Terminates E0 (Translate.int32 w) :=
  behaves_of_runs initial translated compiled
    (Declarations.runs checked fresh program entryProgram _) xi b

/-- **The headline theorem for an entry checked with calls (every checked entry, every list of
fresh definitions).** `headline` at the check of an entry whose function calls internal functions
(`EntryCheck.Calls.check`, certificate `EntryCheck.Calls.Certificate` with a fuel): if that check
passes, the definitions `extra` are fresh for `input` and `entry` (`Declarations.freshCheck`),
`program` is a checked program of the entry program of `input` with `extra` appended
(`Declarations.extend`) whose initial-state check passes, the Clight of `program` translates to
`q`, and CompCert's `transf_clight_program` compiles `q` to the x86-64 assembly `tp`, then at every
external-call model `xi` the behaviours of `tp` are exactly `Terminates E0 (Translate.int32 w)`.
It is `behaves_of_runs` at `Declarations.runsCalls`. -/
theorem headlineCalls {d : EndToEnd.EntryCheck.Calls.Certificate}
    (checkedCalls : EndToEnd.EntryCheck.Calls.check input callee entry fn arguments result w d =
      true) (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔ b = Terminates E0 (Translate.int32 w) :=
  behaves_of_runs initial translated compiled
    (Declarations.runsCalls checkedCalls fresh program entryProgram _) xi b

end CertiLean
