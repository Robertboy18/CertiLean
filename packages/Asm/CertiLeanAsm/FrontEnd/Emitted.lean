/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.FrontEnd.Header

/-!
# The headline from the C text that Lean's emitter prints, with the definitions it covers

The forms of `FrontEnd.Headline` hold at the program `p` that the reader and the elaboration give
from any text `text` within the Clight program `q` (`readSource : read t text q = some p`), and the
elaboration takes from `q` every internal function that the text does not define
(`Elab.definition`): that premise alone holds at an empty text too, and a definition that only the
text has is not in `p`. The forms here fix the text, take the bodies of the `lean.h` functions that
the text of `lean.h` defines from that text (`FrontEnd.Header`), and check where each function of
`p` comes from:
* the text is the function section that Lean's emitter prints for the recording `recording` under
  the inline-closure flag `c` (`(unitOf recording c).render`, `FrontEnd.Witness`), read with the
  tables of that configuration, and each internal function of `q` that it does not define and the
  text of `lean.h` defines is elaborated from the text of `lean.h` (`Header.read`):
  `readText : Header.read (table c) (unitOf recording c).render q = some p`;
* `helpers t u q` are the internal functions that the elaboration may take from `q`: those of `q`
  that the unit `u` does not define. At `u = unitOf recording c` they are the functions that the
  emitter does not print; they are computed from `u` and `q`, no name is listed;
* `covers t u r q` checks a reading `r` against the unit `u` (a `Bool`, evaluated by compiled code
  and by the kernel): `u` defines at least one function and each at an identifier under `t`; `r`
  defines the functions of `u` at the same identifiers, both ways; `q` has a definition at each of
  them and no two are the same, neither in `r` nor in `u`, so `Elab.program t r q` puts the
  elaboration of each into its program; and the bodies of the text of `lean.h` agree with `q`
  (`Header.agrees t r q`). So every internal function of `q` that `r` does not define is one of
  `helpers t u q` (`helper_of_covers`), the elaboration embeds from `q` (`Elab.embedFunction`) only
  those, and the program with the bodies of the text of `lean.h` is the program of `read`
  (`read_eq`).
  `coverage t u q` is `covers` at what `parse` reads from the print of `u` (`coverage_of_parse`),
  the reading that the elaboration of `readSource` starts from (`covers_of_read`). It fails at the
  empty unit that `unitOf` gives when the evaluation of the recording fails: when
  `coverage (table c) (unitOf recording c) q` passes, the evaluation succeeds and the unit is its
  file unit (`evaluates_of_coverage`). These four theorems hold for every unit, reading,
  recording, flag and Clight program;
* `behaves_of_runs`, `headline`, `headlineCalls` and `computesAt` are the forms of `FrontEnd` at
  that text with the premise `covered : coverage (table c) (unitOf recording c) q = true`, and
  `compiles_of` is `FrontEnd.compiles_of` with the same two premises (the compile premise of the
  instances whose proof is transported, `FrontEnd.Corpus`). Each is a one-line corollary of the
  form of `FrontEnd` (whose text is arbitrary) at the `readSource` that `read_eq` gives from
  `readText` and `covered`, so the statements hold for every recording, flag, Clight program and
  CompCert C program; the two premises say which program `p` is and where its functions come
  from.

`emitted_witness n` (`emitted_witness n calls`) adds in the namespace `n` of a `front_end_witness`
the theorem `covered`, the coverage of the reading (`kernel_rfl`), and `behavesE`, the statement of
`behaves` proved by `Emitted.headline` (`Emitted.headlineCalls`) at `covered` and the `readText`
that `read_eq` gives from `readSource` and `covered`.
`emitted_computes n` adds in the namespace `n` of a `front_end_computes` the theorem `covered` and
`computesE`, the instance of `Emitted.computesAt` at the witness: the proof of `computes` is a
row theorem of `computes_witness` (`CertiLean.computes`, `computes_uint32`, `computes_uint64`,
`computes_usize`, `computes_nat`), each a corollary of `CertiLean.computesAt`; the command unfolds
it (`reach`) to its application of `CertiLean.computesAt` and applies `Emitted.computesAt` to the
same arguments (the row's `value`, the return theorem, the argument and the checks) with
`simplified`, `lowered`, `compiledC`, `readText` (from `readSource` and `covered`) and `covered` for
the compile premise, and the kernel checks that the result has the type of `computes` (`addDecl`).
For a callee certified in an already linked program, the head is `Declarations.LinkedInput.computesAt`.
The command reapplies it with the same arguments and the compile equation supplied by
`Emitted.compiles_of readText covered compiledC simplified lowered` at that program's `q`.
As for `computesC`, `compiledC` is itself derived from `compiled` (`FrontEnd.compiles_eq`). Each
instance covers the one program of its witness.
-/

namespace CertiLean.FrontEnd.Emitted

open CertiLean CertiLean.EmitC CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC.EntryPointClight
open CompCert4Lean.Common.Events
open CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Behaviors
open CompCert4Lean.Cfrontend
open CompCert4Lean.Backend
open CompCert4Lean.X86
open CompCert4Lean.Driver.Compiler
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (positive)

/-- The identifiers of the internal functions of the Clight program `q`, in the order of its
definitions. -/
def internals (q : CompCert4Lean.Cfrontend.Clight.program) : List positive :=
  q.prog_defs.filterMap fun
    | (i, .Gfun (.Internal _)) => some i
    | _ => none

/-- The identifiers under `t` of the function definitions of the unit `u`, in the order of the
unit; `none` at a name that `t` has no identifier of. -/
def defined (t : Elab.Table) (u : Surface.TranslationUnit) : List (Option positive) :=
  (Elab.definitions u).map (t.ident ·.name)

/-- **The functions that the elaboration may take from `q`**: the identifiers of the internal
functions of the Clight program `q` at which the unit `u` defines no function. At the function
section that Lean's emitter prints for a recording (`u = unitOf recording c`) and the Clight
program of its pipeline, these are the internal functions that the emitter does not print: the
adapted `lean.h` bodies and the entry wrapper (`Entry.target`, `zeroParameterProgram`); CompCert's
runtime helpers are external functions of `q`. The list is computed from `u` and `q`; it names no
function. -/
def helpers (t : Elab.Table) (u : Surface.TranslationUnit)
    (q : CompCert4Lean.Cfrontend.Clight.program) : List positive :=
  (internals q).filter fun i => !(defined t u).contains (some i)

/-- **The coverage check of a reading.** The reading `r` against the unit `u` within the Clight
program `q`: `u` defines at least one function, and every function definition of `u` has an
identifier under `t`; every identifier of the definitions of `u` is one of those of `r`, and every
one of `r` is one of those of `u`; `q` has a definition at every identifier of `r`, and no two
definitions of `r` have the same identifier, so `Elab.program t r q` puts the elaboration of each
into its program (`Elab.definition`); no two definitions of `u` have the same identifier either, so
`r` and `u` define the same number of functions and a reading that drops one of two definitions of
`u` at one identifier fails; and the bodies of the text of `lean.h` agree with `q`
(`Header.agrees t r q`). So every internal function of `q` at which `r` defines no function is one
of `helpers t u q` (`helper_of_covers`): the elaboration embeds from `q` (`Elab.embedFunction`) only
those, and the ones that the text of `lean.h` defines are its elaborations (`read_eq`). -/
def covers (t : Elab.Table) (u r : Surface.TranslationUnit)
    (q : CompCert4Lean.Cfrontend.Clight.program) : Bool :=
  let expected := defined t u
  let ids := defined t r
  !expected.isEmpty && expected.all Option.isSome && expected.all ids.contains &&
    ids.all expected.contains && ids.all (fun i => (q.prog_defs.map (some ·.1)).contains i) &&
    decide ids.Nodup && decide expected.Nodup && Header.agrees t r q

/-- **The coverage check of the print of `u`**: `covers t u r q` at the reading `r` that `parse`
reads from the text of `u`; `false` when `parse` fails. -/
def coverage (t : Elab.Table) (u : Surface.TranslationUnit)
    (q : CompCert4Lean.Cfrontend.Clight.program) : Bool :=
  match parse u.render with
  | .ok r => covers t u r q
  | .error _ => false

/-- `coverage` passes when the reading of the print of `u` passes `covers` (every unit, reading,
table and program). -/
theorem coverage_of_parse {t : Elab.Table} {u r : Surface.TranslationUnit}
    {q : CompCert4Lean.Cfrontend.Clight.program} (parsed : parse u.render = .ok r)
    (h : covers t u r q = true) : coverage t u q = true := by
  unfold coverage
  rw [parsed]
  exact h

/-- **The reading behind both premises (every unit, table, Clight program and CompCert C
program).** When the reader and the elaboration give `p` from the print of `u` within `q` and the
print passes `coverage`, one reading `r` of the print gives `p` by the elaboration and passes
`covers`: the check is about the reading that `p` is elaborated from. -/
theorem covers_of_read {t : Elab.Table} {u : Surface.TranslationUnit}
    {q : CompCert4Lean.Cfrontend.Clight.program} {p : Csyntax.program}
    (readSource : read t u.render q = some p) (covered : coverage t u q = true) :
    ∃ r, parse u.render = .ok r ∧ Elab.program t r q = some p ∧ covers t u r q = true := by
  unfold read at readSource
  unfold coverage at covered
  cases h : parse u.render with
  | error _ => rw [h] at readSource; cases readSource
  | ok r => rw [h] at readSource covered; exact ⟨r, rfl, readSource, covered⟩

/-- **A reading that passes the check leaves only helpers to `q` (every unit, reading, table and
Clight program).** An internal function of `q` at whose identifier the reading `r` defines no
function is one of `helpers t u q`: the unit `u` defines no function there either. -/
theorem helper_of_covers {t : Elab.Table} {u r : Surface.TranslationUnit}
    {q : CompCert4Lean.Cfrontend.Clight.program} (covered : covers t u r q = true) {i : positive}
    (internal : i ∈ internals q) (unread : (defined t r).contains (some i) = false) :
    i ∈ helpers t u q := by
  simp only [covers, Bool.and_eq_true, List.all_eq_true] at covered
  refine List.mem_filter.2 ⟨internal, ?_⟩
  show (!(defined t u).contains (some i)) = true
  cases expected : (defined t u).contains (some i)
  · rfl
  · rw [covered.1.1.1.1.1.2 (some i) (by simpa using expected)] at unread
    cases unread

/-- **A reading that passes the check defines as many functions as the unit (every unit, reading,
table and Clight program).** The identifiers of the definitions of `r` are those of `u`, both
ways, and no two of either are the same, so each list is a permutation of the other. -/
theorem length_of_covers {t : Elab.Table} {u r : Surface.TranslationUnit}
    {q : CompCert4Lean.Cfrontend.Clight.program} (covered : covers t u r q = true) :
    (Elab.definitions r).length = (Elab.definitions u).length := by
  simp only [covers, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at covered
  have perm : (defined t r).Perm (defined t u) :=
    (List.perm_ext_iff_of_nodup covered.1.1.2 covered.1.2).2 fun i =>
      ⟨fun h => by simpa using covered.1.1.1.1.2 i h,
        fun h => by simpa using covered.1.1.1.1.1.2 i h⟩
  simpa [defined] using perm.length_eq

/-- **The check fails when the evaluation of the recording fails (every recording, flag and
Clight program).** When the reading of the print of `unitOf recording c` passes `coverage`, the
emitter's pipeline evaluates the recording, and `unitOf recording c` is the file unit of that
evaluation: the empty unit that `unitOf` gives on a failed evaluation defines no function, and
`covers` rejects every unit without a definition. -/
theorem evaluates_of_coverage {recording : EndToEnd.Recording} {c : Bool}
    {q : CompCert4Lean.Cfrontend.Clight.program}
    (covered : coverage (table c) (unitOf recording c) q = true) :
    ∃ e, EndToEnd.evaluate (EndToEnd.Config.lp64With c) recording = .ok e ∧
      unitOf recording c = e.fileUnit (EndToEnd.Config.lp64With c) := by
  revert covered
  simp only [unitOf]
  split
  · next e evaluated => exact fun _ => ⟨e, evaluated, rfl⟩
  · intro covered
    unfold coverage at covered
    split at covered
    · simp [covers, defined, Elab.definitions] at covered
    · cases covered

/-- **The program with the bodies of the text of `lean.h` is the program of `read` (every unit,
table and Clight program).** When the print of `u` passes `coverage`, the reader that elaborates
the bodies of the text of `lean.h` (`Header.read`) gives what `read` gives: `covers` checks
`Header.agrees` at the reading (`Header.read_eq`). -/
theorem read_eq {t : Elab.Table} {u : Surface.TranslationUnit}
    {q : CompCert4Lean.Cfrontend.Clight.program} (covered : coverage t u q = true) :
    Header.read t u.render q = read t u.render q :=
  Header.read_eq fun r parsed => by
    unfold coverage at covered
    rw [parsed] at covered
    simp only [covers, Bool.and_eq_true] at covered
    exact covered.2

variable {cfg : CompCert4Lean.Config.CompilerConfig} {selectionOracle : Selection.SelectionOracle}
    {inlineCfg : Inlining.InliningConfig} {regallocOracle : Allocation.RegallocOracle}
    {enumerationService : Linearize.EnumerationService} {tp : Asm.program}
    {ctx : SimplExpr.FreshIdentContext} {p : Csyntax.program}
    {q q' : CompCert4Lean.Cfrontend.Clight.program} {recording : EndToEnd.Recording} {c : Bool}

-- `readText` and `covered` name the program of the compile premise; the proof does not need them
set_option linter.unusedVariables false in
/-- **The compilation of `q` from the compilation of the program read from the emitter's print
(every recording, flag, Clight program and CompCert C program).** If `p` is what the reader and
the elaboration give within `q` from the function section that Lean's emitter prints for
`recording`, with the bodies of the text of `lean.h` (`readText`), the reading passes the coverage
check (`covered`), SimplExpr translates `p` at `ctx` to a Clight program `q'` that generates the
same RTL program as `q`, and CompCert's `transf_c_program` compiles `p` to `tp`, then
`transf_clight_program` compiles `q` to `tp`. It is `FrontEnd.compiles_of`. -/
theorem compiles_of
    (readText : Header.read (table c) (unitOf recording c).render q = some p)
    (covered : coverage (table c) (unitOf recording c) q = true)
    (compiled : transf_c_program cfg selectionOracle inlineCfg regallocOracle enumerationService
      ctx p = .OK tp)
    (simplified : SimplExpr.transl_program ctx p = .OK q')
    (lowered : generated cfg selectionOracle q' = generated cfg selectionOracle q) :
    transf_clight_program cfg selectionOracle inlineCfg regallocOracle enumerationService q =
      .OK tp :=
  FrontEnd.compiles_of compiled simplified lowered

variable {input : Clight.ProgramInput} {callee entry temp : Clight.Ident}
    {fn : Clight.Function} {arguments : List CertiLean.Runtime.Scalar}
    {result : CertiLean.Runtime.Scalar} {w : UInt32} {cert : EndToEnd.EntryCheck.Certificate}
    {extra : List (Clight.Ident × Clight.GlobDef)} {program : CheckedProgram}

/-- **CompCert's assembly of the program read from the emitter's print of a recording, whose
SimplExpr image is a Clight program that runs to a word, returns the word (every checked program,
every recording, every CompCert C program).** `FrontEnd.behaves_of_runs` with the text fixed to the
function section that Lean's emitter prints for `recording`, the bodies of the text of `lean.h`
(`Header.read`) and the premise that the reading passes the coverage check: at every external-call
model `xi` the behaviours of `tp` are exactly `Terminates E0 (Translate.int32 w)`. -/
theorem behaves_of_runs (initial : initialCheck program = true)
    (translated : Translate.program program.input = .OK q)
    (simplified : SimplExpr.transl_program ctx p = .OK q')
    (lowered : generated cfg selectionOracle q' = generated cfg selectionOracle q)
    (compiled : transf_c_program cfg selectionOracle inlineCfg regallocOracle
      enumerationService ctx p = .OK tp)
    (readText : Header.read (table c) (unitOf recording c).render q = some p)
    (covered : coverage (table c) (unitOf recording c) q = true)
    (runs : ∀ state, ClightSemantics.InitialState (clightModel program closed) program.input state →
      EndToEnd.RunsToFinal program closed state w)
    (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔ b = Terminates E0 (Translate.int32 w) :=
  FrontEnd.behaves_of_runs initial translated simplified lowered compiled
    ((read_eq covered).symm.trans readText) runs xi b

/-- **The headline theorem from the emitter's print (every checked entry, every list of fresh
definitions, every recording, every CompCert C program).** `FrontEnd.headline` with the text fixed
to the function section that Lean's emitter prints for `recording`, the bodies of the text of
`lean.h` (`Header.read`) and the premise that the reading passes the coverage check. -/
theorem headline
    (checked : EndToEnd.EntryCheck.check input callee entry fn arguments result w cert = true)
    (fresh : Declarations.freshCheck input entry extra = true)
    (entryProgram : program.input =
      zeroParameterProgram (Declarations.extend input extra) entry
        (callEntry callee temp fn arguments))
    (initial : initialCheck program = true)
    (translated : Translate.program program.input = .OK q)
    (simplified : SimplExpr.transl_program ctx p = .OK q')
    (lowered : generated cfg selectionOracle q' = generated cfg selectionOracle q)
    (compiled : transf_c_program cfg selectionOracle inlineCfg regallocOracle
      enumerationService ctx p = .OK tp)
    (readText : Header.read (table c) (unitOf recording c).render q = some p)
    (covered : coverage (table c) (unitOf recording c) q = true)
    (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔ b = Terminates E0 (Translate.int32 w) :=
  FrontEnd.headline checked fresh entryProgram initial translated simplified lowered compiled
    ((read_eq covered).symm.trans readText) xi b

/-- **The headline theorem for an entry checked with calls, from the emitter's print (every
checked entry, every list of fresh definitions, every recording, every CompCert C program).**
`FrontEnd.headlineCalls` with the text fixed to the function section that Lean's emitter prints
for `recording`, the bodies of the text of `lean.h` (`Header.read`) and the premise that the
reading passes the coverage check. -/
theorem headlineCalls {d : EndToEnd.EntryCheck.Calls.Certificate}
    (checkedCalls : EndToEnd.EntryCheck.Calls.check input callee entry fn arguments result w d =
      true)
    (fresh : Declarations.freshCheck input entry extra = true)
    (entryProgram : program.input =
      zeroParameterProgram (Declarations.extend input extra) entry
        (callEntry callee temp fn arguments))
    (initial : initialCheck program = true)
    (translated : Translate.program program.input = .OK q)
    (simplified : SimplExpr.transl_program ctx p = .OK q')
    (lowered : generated cfg selectionOracle q' = generated cfg selectionOracle q)
    (compiled : transf_c_program cfg selectionOracle inlineCfg regallocOracle
      enumerationService ctx p = .OK tp)
    (readText : Header.read (table c) (unitOf recording c).render q = some p)
    (covered : coverage (table c) (unitOf recording c) q = true)
    (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔ b = Terminates E0 (Translate.int32 w) :=
  FrontEnd.headlineCalls fresh entryProgram initial translated simplified lowered compiled
    ((read_eq covered).symm.trans readText) checkedCalls xi b

/-- **CompCert's assembly of the program read from the emitter's print computes the Lean
definition (every pipeline input, every Lean function with an integer result row, every
return-type test, every argument, every recording, every CompCert C program).**
`FrontEnd.computesAt` with the text fixed to the function section that Lean's emitter prints for
`recording`, the bodies of the text of `lean.h` (`Header.read`) and the premise that the reading
passes the coverage check: the behaviours of `tp` are exactly `Terminates E0 (Translate.int32 (word
(f a)))` at every external-call model `xi`. -/
theorem computesAt {input : EndToEnd.Closing.Input} {program : CheckedProgram}
    {α : Sort _} {β : Sort _} {f : α → β}
    {enc : α → List CertiLean.Runtime.Scalar} {res : β → CertiLean.Runtime.Scalar}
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
    (readText : Header.read (table c) (unitOf recording c).render q = some p)
    (covered : coverage (table c) (unitOf recording c) q = true)
    (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔
      b = Terminates E0 (Translate.int32 (word (f a))) :=
  FrontEnd.computesAt value returns a checked fresh entryProgram initial translated simplified
    lowered compiled ((read_eq covered).symm.trans readText) xi b

/-- info: 'CertiLean.FrontEnd.Emitted.coverage_of_parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coverage_of_parse
/-- info: 'CertiLean.FrontEnd.Emitted.covers_of_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms covers_of_read
/-- info: 'CertiLean.FrontEnd.Emitted.helper_of_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms helper_of_covers
/-- info: 'CertiLean.FrontEnd.Emitted.evaluates_of_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evaluates_of_coverage
/-- info: 'CertiLean.FrontEnd.Emitted.read_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read_eq
/-- info: 'CertiLean.FrontEnd.Emitted.compiles_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compiles_of
/-- info: 'CertiLean.FrontEnd.Emitted.behaves_of_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms behaves_of_runs
/-- info: 'CertiLean.FrontEnd.Emitted.headline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms headline
/-- info: 'CertiLean.FrontEnd.Emitted.headlineCalls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms headlineCalls
/-- info: 'CertiLean.FrontEnd.Emitted.computesAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms computesAt

open Lean Elab Command Meta

open Lean Elab Command in
set_option hygiene false in
/-- The theorem `covered` of `emitted_witness` and `emitted_computes`, with `closure` the
inline-closure flag of the recording: the reading `reading` of the print of the recording passes
`covers` with the helpers of `unit`, the unit of the recording (`unit_eq`), evaluated by the
kernel. -/
def coveredCommand (closure : Term) : CommandElabM Command :=
  `(set_option maxRecDepth 100000 in
    /-- The reading of the print of the recording passes the coverage check (one example). -/
    theorem covered : CertiLean.FrontEnd.Emitted.coverage (CertiLean.FrontEnd.table $closure)
        (CertiLean.FrontEnd.unitOf recording $closure) q = true :=
      CertiLean.FrontEnd.Emitted.coverage_of_parse read (by
        rw [unit_eq]
        kernel_rfl))

open Lean Elab Command in
set_option hygiene false in
/-- `emitted_witness n` (`emitted_witness n calls` for an entry checked with calls) adds in the
namespace `n` of a `front_end_witness` the theorems `covered` and `behavesE` (the module
docstring). -/
elab "emitted_witness " n:ident c:(&"calls")? : command => do
  let h ← match c with
    | some _ => `(term| CertiLean.FrontEnd.Emitted.headlineCalls (fresh := fresh)
        (entryProgram := entryProgram) (initial := initial) (translated := translated)
        (simplified := simplified) (lowered := lowered) (compiled := compiledC)
        (readText := (CertiLean.FrontEnd.Emitted.read_eq covered).trans readSource)
        (covered := covered) (checkedCalls := checked) xi b)
    | none => `(term| CertiLean.FrontEnd.Emitted.headline (checked := checked) (fresh := fresh)
        (entryProgram := entryProgram) (initial := initial) (translated := translated)
        (simplified := simplified) (lowered := lowered) (compiled := compiledC)
        (readText := (CertiLean.FrontEnd.Emitted.read_eq covered).trans readSource)
        (covered := covered) xi b)
  let commands := #[← `(namespace $n), ← coveredCommand (← `(certificate.inlineClosure)),
    ← `(/-- `behaves` from the compilation by CompCert's C compiler of `source`, the program that
      the reader and elaborator give from the emitter's print of the recording, whose reading
      passes the coverage check (one example). -/
      theorem behavesE : type_of% @behaves := fun xi b => $h),
    ← `(end $n)]
  elabCommand (mkNullNode (commands.map (·.raw)))

/-- The theorem `name` of the namespace `ns` of `emitted_computes`, or an error that names `what`
is missing. -/
private def theoremAt (ns : Name) (name : Name) (what : String) : CommandElabM TheoremVal := do
  match (← getEnv).find? (ns ++ name) with
  | some (.thmInfo t) => return t
  | _ => throwError "emitted_computes: no theorem {ns ++ name}: {what}"

/-- The application of `CertiLean.computesAt` or `Declarations.LinkedInput.computesAt` reached when the theorem at the
head of `e` is unfolded (its value at the arguments, `Expr.beta`) at most `fuel` times; `none` when a head
before it is no theorem. A row theorem of `computes_witness` is such a chain:
`CertiLean.computes_uint32` is `CertiLean.computes` at the identity word, which is
`CertiLean.computesAt` at `Computes.isInt`. -/
def reach : Nat → Expr → CoreM (Option Expr)
  | fuel, e => do
    let e := e.headBeta
    if let some head := e.getAppFn.constName? then
      if [``CertiLean.computesAt, ``Declarations.LinkedInput.computesAt].contains head &&
          e.getAppNumArgs == (← getConstInfo head).type.getForallBinderNames.length then
        return some e
    match fuel, e.getAppFn with
    | k + 1, .const n us =>
      match (← getEnv).find? n with
      | some (.thmInfo t) =>
        reach k ((t.value.instantiateLevelParams t.levelParams us).beta e.getAppArgs)
      | _ => return none
    | _, _ => return none

/-- The binder names of the type of the constant `c`. -/
private def binders (c : Name) : CoreM (List Name) :=
  return (← getConstInfo c).type.getForallBinderNames

/-- The constant of the theorem `t` at its universe parameters. -/
private def constOf (t : TheoremVal) : Expr := mkConst t.name (t.levelParams.map mkLevelParam)

set_option hygiene false in
/-- `emitted_computes n` adds in the namespace `n` of a `front_end_computes` the theorems `covered`
and `computesE`, the result of reapplying the certified caller in the proof of `computes` (`reach`),
with `simplified`, `lowered`, `compiledC`,
`readText` (from `readSource` and `covered`) and `covered` for its compile premise (the module
docstring). -/
elab "emitted_computes " n:ident : command => do
  let ns := (← getCurrNamespace) ++ n.getId
  let why := "the namespace is not one of a `front_end_computes`"
  let [computes, compiled] ← [`computes, `compiled].mapM (theoremAt ns · why) | unreachable!
  let argumentsIn (body : Expr) : CoreM (Name × List (Name × Expr)) := do
    let some app ← reach 8 body
      | throwError "emitted_computes: the proof of {computes.name} does not reach a certified caller"
    let head := app.getAppFn.constName!
    let given := (← binders head).zip app.getAppArgs.toList
    unless (given.lookup `compiled).any (·.isConstOf compiled.name) do
      throwError "emitted_computes: the compile premise of {head} in the proof of \
        {computes.name} is not {compiled.name}"
    return (head, given)
  let _ ← liftTermElabM <| lambdaTelescope computes.value fun _ body => argumentsIn body
  let [compiledC, simplified, lowered, readSource] ← [`compiledC, `simplified, `lowered,
      `readSource].mapM (theoremAt ns · why) | unreachable!
  elabCommand (mkNullNode #[(← `(namespace $n)).raw,
    (← coveredCommand (← `(whnf% sourceInlineClosure))).raw, (← `(end $n)).raw])
  let covered ← theoremAt ns `covered "the coverage check failed"
  let value ← liftTermElabM <| lambdaTelescope computes.value fun xs body => do
    let (head, given) ← argumentsIn body
    let readText ← mkAppM ``Eq.trans
      #[← mkAppM ``CertiLean.FrontEnd.Emitted.read_eq #[constOf covered], constOf readSource]
    let linked := head == ``Declarations.LinkedInput.computesAt
    let target := if linked then head else ``CertiLean.FrontEnd.Emitted.computesAt
    let compilePremise ← if linked then
      mkAppM ``CertiLean.FrontEnd.Emitted.compiles_of #[readText, constOf covered,
        constOf compiledC, constOf simplified, constOf lowered]
    else pure (constOf compiledC)
    let front := [(`simplified, constOf simplified), (`lowered, constOf lowered),
      (`compiled, compilePremise), (`readText, readText), (`covered, constOf covered)]
    let proof ← mkAppOptM target <| (← binders target).toArray.map fun k =>
      match front.lookup k with
      | some t => some t
      | none => given.lookup k
    let value ← instantiateMVars (← mkLambdaFVars xs proof)
    unless ← isDefEq (← inferType value) computes.type do
      throwError "emitted_computes: the instance of {target}{indentExpr value}\ndoes not \
        have the type of {computes.name}{indentExpr computes.type}"
    return value
  let name := ns ++ `computesE
  liftCoreM <| addDecl <| .thmDecl
    { name, levelParams := computes.levelParams, type := computes.type, value }
  addDocStringCore name s!"`{computes.name}` from the compilation by CompCert's C compiler of \
    `source`, the program that the reader and elaborator give from the emitter's print of the \
    recording, whose reading passes the coverage check (one example): \
    the same certified caller and return row as `computes`, with the actual \
    `simplified lowered compiledC readText covered` for its compile \
    premise, `readText` from `readSource` and `covered` (`emitted_computes`)."

end CertiLean.FrontEnd.Emitted

/-- error: emitted_computes: no theorem CertiLean.FrontEnd.computes: the namespace is not one of a
`front_end_computes` -/
#guard_msgs in
emitted_computes CertiLean.FrontEnd
