/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.FrontEnd.Witness

/-!
# The headline from the C text that Lean's emitter prints, with the definitions it covers

The forms of `FrontEnd.Headline` hold at the program `p` that the reader and the elaboration give
from any text `text` within the Clight program `q` (`readSource : read t text q = some p`), and the
elaboration takes from `q` every internal function that the text does not define
(`Elab.definition`): that premise alone holds at an empty text too, and a definition that only the
text has is not in `p`. The forms here fix the text and check where each function of `p` comes
from:
* the text is the function section that Lean's emitter prints for the recording `recording` under
  the inline-closure flag `c` (`(unitOf recording c).render`, `FrontEnd.Witness`), read with the
  tables of that configuration:
  `readSource : read (table c) (unitOf recording c).render q = some p`;
* `helpers t u q` are the internal functions that the elaboration may take from `q`: those of `q`
  that the unit `u` does not define. At `u = unitOf recording c` they are the functions that the
  emitter does not print; they are computed from `u` and `q`, no name is listed;
* `covers t u r q` checks a reading `r` (a `Bool`, evaluated by compiled code and by the kernel):
  every function definition of `r` has an identifier under `t` at which `q` has a definition, and
  no two have the same one, so `Elab.program t r q` puts the elaboration of each into its program;
  and every internal function of `q` that `r` does not define is one of `helpers t u q`, so the
  elaboration embeds from `q` (`Elab.embedFunction`) only those. `coverage t u q` is `covers` at
  what `parse` reads from the print of `u` (`coverage_of_parse`), the reading that the elaboration
  of `readSource` starts from (`covers_of_read`);
* `behaves_of_runs`, `headline`, `headlineCalls` and `computesAt` are the forms of `FrontEnd` at
  that text with the premise `covered : coverage (table c) (unitOf recording c) q = true`, and
  `compiles_of` is `FrontEnd.compiles_of` with the same two premises (the compile premise of the
  instances whose proof is transported, `FrontEnd.Corpus`). Each is a one-line corollary of the
  form of `FrontEnd` (whose text is arbitrary): the proofs use neither `readSource` nor `covered`,
  so the statements hold for every recording, flag, Clight program and CompCert C program; the two
  premises say which program `p` is and where its functions come from.

`emitted_witness n` (`emitted_witness n calls`) adds in the namespace `n` of a `front_end_witness`
the theorem `covered`, the coverage of the reading (`kernel_rfl`), and `behavesE`, the statement of
`behaves` proved by `Emitted.headline` (`Emitted.headlineCalls`) at `readSource` and `covered`.
`emitted_computes n` adds in the namespace `n` of a `front_end_computes` the theorem `covered` and
`computesE`, the proof of `computes` with the constant `compiled` replaced by
`Emitted.compiles_of readSource covered compiledC simplified lowered`, checked by the kernel
(`addDecl`). As for `computesC`, `compiledC` is itself derived from `compiled`
(`FrontEnd.compiles_eq`), so `computesE` is a transport through the checked equality of the
compilers' outputs. Each instance covers the one program of its witness.
-/

namespace CertiLean.FrontEnd.Emitted

open LeanCodegen LeanCodegen.EmitC LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC.EntryPointClight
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
CompCert runtime helpers, the adapted `lean.h` bodies and the entry wrapper (`Entry.target`,
`zeroParameterProgram`). The list is computed from `u` and `q`; it names no function. -/
def helpers (t : Elab.Table) (u : Surface.TranslationUnit)
    (q : CompCert4Lean.Cfrontend.Clight.program) : List positive :=
  (internals q).filter fun i => !(defined t u).contains (some i)

/-- **The coverage check of a reading.** The reading `r` within the Clight program `q`, with the
helpers of the unit `u`: every function definition of `r` has an identifier under `t` at which `q`
has a definition, and no two have the same identifier, so `Elab.program t r q` puts the
elaboration of each into its program (`Elab.definition`); and every internal function of `q` at
which `r` defines no function is one of `helpers t u q`, so the elaboration embeds from `q`
(`Elab.embedFunction`) only those. -/
def covers (t : Elab.Table) (u r : Surface.TranslationUnit)
    (q : CompCert4Lean.Cfrontend.Clight.program) : Bool :=
  let ids := defined t r
  let allowed := helpers t u q
  ids.all (fun i => (q.prog_defs.map (some ·.1)).contains i) && decide ids.Nodup &&
    (internals q).all fun i => ids.contains (some i) || allowed.contains i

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

variable {cfg : CompCert4Lean.Config.CompilerConfig} {selectionOracle : Selection.SelectionOracle}
    {inlineCfg : Inlining.InliningConfig} {regallocOracle : Allocation.RegallocOracle}
    {enumerationService : Linearize.EnumerationService} {tp : Asm.program}
    {ctx : SimplExpr.FreshIdentContext} {p : Csyntax.program}
    {q q' : CompCert4Lean.Cfrontend.Clight.program} {recording : EndToEnd.Recording} {c : Bool}

-- `readSource` and `covered` name the program of the compile premise; the proof does not need them
set_option linter.unusedVariables false in
/-- **The compilation of `q` from the compilation of the program read from the emitter's print
(every recording, flag, Clight program and CompCert C program).** If `p` is what the reader and
the elaboration give within `q` from the function section that Lean's emitter prints for
`recording` (`readSource`), the reading passes the coverage check (`covered`), SimplExpr
translates `p` at `ctx` to a Clight program `q'` that generates the same RTL program as `q`, and
CompCert's `transf_c_program` compiles `p` to `tp`, then `transf_clight_program` compiles `q` to
`tp`. It is `FrontEnd.compiles_of`. -/
theorem compiles_of
    (readSource : read (table c) (unitOf recording c).render q = some p)
    (covered : coverage (table c) (unitOf recording c) q = true)
    (compiled : transf_c_program cfg selectionOracle inlineCfg regallocOracle enumerationService
      ctx p = .OK tp)
    (simplified : SimplExpr.transl_program ctx p = .OK q')
    (lowered : generated cfg selectionOracle q' = generated cfg selectionOracle q) :
    transf_clight_program cfg selectionOracle inlineCfg regallocOracle enumerationService q =
      .OK tp :=
  FrontEnd.compiles_of compiled simplified lowered

variable {input : Clight.ProgramInput} {callee entry temp : Clight.Ident}
    {fn : Clight.Function} {arguments : List LeanCodegen.Runtime.Scalar}
    {result : LeanCodegen.Runtime.Scalar} {w : UInt32} {cert : EndToEnd.EntryCheck.Certificate}
    {extra : List (Clight.Ident × Clight.GlobDef)} {program : CheckedProgram}

-- `readSource` and `covered` name the program of the compile premise; the proof does not need them
set_option linter.unusedVariables false in
/-- **CompCert's assembly of the program read from the emitter's print of a recording, whose
SimplExpr image is a Clight program that runs to a word, returns the word (every checked program,
every recording, every CompCert C program).** `FrontEnd.behaves_of_runs` with the text fixed to
the function section that Lean's emitter prints for `recording` and the premise that the reading
passes the coverage check: at every external-call model `xi` the behaviours of `tp` are exactly
`Terminates E0 (Translate.int32 w)`. -/
theorem behaves_of_runs (initial : initialCheck program = true)
    (translated : Translate.program program.input = .OK q)
    (simplified : SimplExpr.transl_program ctx p = .OK q')
    (lowered : generated cfg selectionOracle q' = generated cfg selectionOracle q)
    (compiled : transf_c_program cfg selectionOracle inlineCfg regallocOracle
      enumerationService ctx p = .OK tp)
    (readSource : read (table c) (unitOf recording c).render q = some p)
    (covered : coverage (table c) (unitOf recording c) q = true)
    (runs : ∀ state, ClightSemantics.InitialState (clightModel program closed) program.input state →
      EndToEnd.RunsToFinal program closed state w)
    (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔ b = Terminates E0 (Translate.int32 w) :=
  FrontEnd.behaves_of_runs initial translated simplified lowered compiled readSource runs xi b

-- `readSource` and `covered` name the program of the compile premise; the proof does not need them
set_option linter.unusedVariables false in
/-- **The headline theorem from the emitter's print (every checked entry, every list of fresh
definitions, every recording, every CompCert C program).** `FrontEnd.headline` with the text fixed
to the function section that Lean's emitter prints for `recording` and the premise that the
reading passes the coverage check. -/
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
    (readSource : read (table c) (unitOf recording c).render q = some p)
    (covered : coverage (table c) (unitOf recording c) q = true)
    (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔ b = Terminates E0 (Translate.int32 w) :=
  FrontEnd.headline checked fresh entryProgram initial translated simplified lowered compiled
    readSource xi b

-- `readSource` and `covered` name the program of the compile premise; the proof does not need them
set_option linter.unusedVariables false in
/-- **The headline theorem for an entry checked with calls, from the emitter's print (every
checked entry, every list of fresh definitions, every recording, every CompCert C program).**
`FrontEnd.headlineCalls` with the text fixed to the function section that Lean's emitter prints
for `recording` and the premise that the reading passes the coverage check. -/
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
    (readSource : read (table c) (unitOf recording c).render q = some p)
    (covered : coverage (table c) (unitOf recording c) q = true)
    (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔ b = Terminates E0 (Translate.int32 w) :=
  FrontEnd.headlineCalls fresh entryProgram initial translated simplified lowered compiled
    readSource checkedCalls xi b

-- `readSource` and `covered` name the program of the compile premise; the proof does not need them
set_option linter.unusedVariables false in
/-- **CompCert's assembly of the program read from the emitter's print computes the Lean
definition (every pipeline input, every Lean function with an integer result row, every
return-type test, every argument, every recording, every CompCert C program).**
`FrontEnd.computesAt` with the text fixed to the function section that Lean's emitter prints for
`recording` and the premise that the reading passes the coverage check: the behaviours of `tp`
are exactly `Terminates E0 (Translate.int32 (word (f a)))` at every external-call model `xi`. -/
theorem computesAt {input : EndToEnd.Closing.Input} {program : CheckedProgram}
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
    (readSource : read (table c) (unitOf recording c).render q = some p)
    (covered : coverage (table c) (unitOf recording c) q = true)
    (xi : ExternalCalls) (b : program_behavior) :
    program_behaves (Asm.semantics cfg xi tp) b ↔
      b = Terminates E0 (Translate.int32 (word (f a))) :=
  FrontEnd.computesAt value returns a checked fresh entryProgram initial translated simplified
    lowered compiled readSource xi b

/-- info: 'CertiLean.FrontEnd.Emitted.coverage_of_parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coverage_of_parse
/-- info: 'CertiLean.FrontEnd.Emitted.covers_of_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms covers_of_read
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
        (readSource := readSource) (covered := covered) (checkedCalls := checked) xi b)
    | none => `(term| CertiLean.FrontEnd.Emitted.headline (checked := checked) (fresh := fresh)
        (entryProgram := entryProgram) (initial := initial) (translated := translated)
        (simplified := simplified) (lowered := lowered) (compiled := compiledC)
        (readSource := readSource) (covered := covered) xi b)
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

set_option hygiene false in
/-- `emitted_computes n` adds in the namespace `n` of a `front_end_computes` the theorems `covered`
and `computesE` (the module docstring). -/
elab "emitted_computes " n:ident : command => do
  let ns := (← getCurrNamespace) ++ n.getId
  let why := "the namespace is not one of a `front_end_computes`"
  let [computes, compiled, compiledC, simplified, lowered, readSource] ← [`computes, `compiled,
      `compiledC, `simplified, `lowered, `readSource].mapM (theoremAt ns · why) | unreachable!
  unless (computes.value.find? (·.isConstOf compiled.name)).isSome do
    throwError "emitted_computes: {compiled.name} does not occur in the proof of {computes.name}"
  elabCommand (mkNullNode #[(← `(namespace $n)).raw,
    (← coveredCommand (← `(whnf% pipelineInput.inlineClosure))).raw, (← `(end $n)).raw])
  let covered ← theoremAt ns `covered "the coverage check failed"
  let premise ← liftTermElabM do
    let premise ← mkAppM ``CertiLean.FrontEnd.Emitted.compiles_of <|
      #[readSource, covered, compiledC, simplified, lowered].map fun t =>
        mkConst t.name (t.levelParams.map mkLevelParam)
    unless ← withReducible <| isDefEq (← inferType premise) compiled.type do
      throwError "emitted_computes: {indentExpr premise}\ndoes not have the type of \
        {compiled.name}{indentExpr compiled.type}"
    instantiateMVars premise
  let value := computes.value.replace fun e => if e.isConstOf compiled.name then premise else none
  let name := ns ++ `computesE
  liftCoreM <| addDecl <| .thmDecl
    { name, levelParams := computes.levelParams, type := computes.type, value }
  addDocStringCore name s!"`{computes.name}` from the compilation by CompCert's C compiler of \
    `source`, the program that the reader and elaborator give from the emitter's print of the \
    recording, whose reading passes the coverage check (one example): the proof of `computes` with \
    `compiled` replaced by `CertiLean.FrontEnd.Emitted.compiles_of readSource covered compiledC \
    simplified lowered` (`emitted_computes`)."

end CertiLean.FrontEnd.Emitted

/-- error: emitted_computes: no theorem CertiLean.FrontEnd.computes: the namespace is not one of a
`front_end_computes` -/
#guard_msgs in
emitted_computes CertiLean.FrontEnd
