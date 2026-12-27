/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Config
public import CertiLean.EndToEnd.Recording
public import CertiLean.Program.Assembled

/-!
# One evaluation of the certified pipeline

`evaluate cfg r` runs every stage of the generated-C pipeline on the recording
`r` under the configuration `cfg`: it resolves the function table, checks the
function section's readiness, emits the function section, checks that the
initialization text renders, checks the callable occurrences and the Clight
lowering of the function section, builds the typed initialization sections,
checks the callable occurrences of the file unit and lowers it, and emits and
lowers each function definition. It returns the intermediate values as an
`Evaluation`, or the first failing stage as an `Evaluation.Error`. It does not
keep the initialization text, which the kernel would build character by
character; `Recording.initializationText` is that text, and
`Recording.importedInitializers?` the imported initializers that its section
declares. `kernel_eval` reduces
`evaluate` in the kernel on the recordings of the tests; `certilean` does
the same on the recording of each declaration it certifies.

`evaluate` reads only the lowering context of `cfg`, so `Config.lp64` and
`Config.lp64InlineClosure`, which have the same one, have the same evaluation
(`evaluate_of_context`): the kernel evaluates the pipeline once for both.

`evaluate_valid` turns `evaluate cfg r = .ok e` into `Evaluation.Valid cfg r e`,
the equations and checks of all stages. `Evaluation.Checks` collects the
remaining checks of `e`: the rendering of the typed sections, which uses
well-founded recursion, and the freshness of the lowered names for the
prelude of `cfg`. From these, `Valid.section`, `Valid.translationUnit`,
`Valid.clightFile`, `Valid.programCertificate` and `Valid.program` build the
function section, the certificates of the generated C file, and the checked
CompCert program. A certificate module therefore evaluates the pipeline once, with
`kernel_eval`, instead of running each check separately.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The function section of the recording `r` with the resolved function table `functions`. -/
def Recording.functionSection (r : Recording) (functions : Resolve.FunctionTable)
    (functions_eq :
      Resolve.resolveFunctionTable r.emitEnvironment r.internalized.declarations
          r.otherModuleDeclarations =
        .ok functions) :
    Resolve.FunctionSection where
  environment := r.emitEnvironment
  localDeclarations := r.localDeclarations
  internalized := r.internalized
  otherModuleDeclarations := r.otherModuleDeclarations
  functions := functions
  functions_eq := functions_eq

/--
One emitted function: the impure declaration it is emitted from, its C
definition, the string table its Clight lowering starts from, and that
lowering.
-/
structure FunctionEvaluation where
  declaration : Decl .impure
  definition : Surface.FunctionDefinition
  stringTable : ToClight.StringTable
  lowered : ToClight.LoweredFunction

/--
The values computed by one run of the pipeline: the resolved function table,
the emitted function section, the typed initialization sections, the Clight
lowering of the file unit, and the
emitted and lowered function definitions.
-/
structure Evaluation where
  functions : Resolve.FunctionTable
  unit : Surface.TranslationUnit
  sections : Clight.GeneratedSections
  lowered : ToClight.LoweredTranslationUnit
  definitions : List FunctionEvaluation

deriving instance ToExpr for FunctionEvaluation
deriving instance ToExpr for Evaluation

/-- The first stage of `evaluate` that fails, with the stage's error. -/
inductive Evaluation.Error where
  /-- The function table does not resolve. -/
  | resolve (error : Resolve.Error)
  /-- The function section is not ready for emission. -/
  | notReady
  /-- The function section does not emit. -/
  | emit (error : Direct.Error)
  /-- A callable occurrence of the function section is not checked. -/
  | callable (error : PartialApplicationCallableReadiness.CheckError)
  /-- The function section does not lower to Clight. -/
  | lowering (error : ToClight.Error)
  /-- The initialization text does not render. -/
  | initialization (error : Initialization.Error)
  /-- The typed initialization sections do not build. -/
  | build (error : Clight.Error)
  /-- A callable occurrence of the file unit is not checked. -/
  | fileCallable (error : PartialApplicationCallableReadiness.CheckError)
  /-- The file unit does not lower to Clight. -/
  | fileLowering (error : ToClight.Error)
  /-- The declaration `name` does not emit a function definition. -/
  | definition (name : Name) (error : Direct.Error)
  /-- The definition of the declaration `name` does not lower to Clight. -/
  | functionLowering (name : Name) (error : ToClight.Error)
  deriving Repr

/--
The initialization and entry-point text of the transparent emitter on `r`, or
the empty string when it does not render.
-/
def Recording.initializationText (r : Recording) : String :=
  match Initialization.initializationAndMainText r.moduleName r.emitEnvironment
      r.localDeclarations with
  | .ok text => text
  | .error _ => ""

/--
The imported initializers of the initialization section that `Clight.build`
builds for `r`, or `none` when the build fails.
-/
def Recording.importedInitializers? (r : Recording) : Option (List String) :=
  match Clight.build r.moduleName r.emitEnvironment r.localDeclarations with
  | .ok sections => some sections.initialization.importedDeclarations
  | .error _ => none

/-- The Surface unit of the C file of `e`: the function section followed by the typed sections. -/
def Evaluation.fileUnit (e : Evaluation) (cfg : Config) : Surface.TranslationUnit :=
  e.sections.withFunctionSection e.unit cfg.context.target.charSignedness

/--
The C file of `e` on `r`: the file header, the function section, the
initialization text, the footer.
-/
def Evaluation.output (e : Evaluation) (r : Recording) : String :=
  Envelope.fileHeaderText r.moduleName r.environment.imports ++ e.unit.render ++
    r.initializationText ++ Envelope.fileFooterText

/--
Emit and lower the function definitions of `declarations` in order, threading
the string table from `stringTable` through the lowerings. Declarations
without a C definition are skipped.
-/
def evaluateFunctions (context : ToClight.Context) (baseContext : Direct.Context) :
    List (Decl .impure) → ToClight.StringTable →
      Except Evaluation.Error (List FunctionEvaluation)
  | [], _ => .ok []
  | declaration :: declarations, stringTable =>
      match Direct.emitFunctionDefinition baseContext declaration with
      | .error error => .error (.definition declaration.name error)
      | .ok none => evaluateFunctions context baseContext declarations stringTable
      | .ok (some definition) =>
          match ToClight.lowerFunction context definition stringTable with
          | .error error => .error (.functionLowering declaration.name error)
          | .ok lowered =>
              match evaluateFunctions context baseContext declarations
                  lowered.stringTable with
              | .error error => .error error
              | .ok rest => .ok ({ declaration, definition, stringTable, lowered } :: rest)

/--
Run the stages of the pipeline after resolution on the function section
`resolved` of `r`, whose function table is `functions`, with the lowering context `context`; see the
module docstring.
-/
def evaluateSection (context : ToClight.Context) (r : Recording) (functions : Resolve.FunctionTable)
    (resolved : Resolve.FunctionSection) : Except Evaluation.Error Evaluation :=
  match FunctionSectionReadiness.check resolved r.runtime with
  | none => .error .notReady
  | some _ =>
      match resolved.emit r.runtime with
      | .error error => .error (.emit error)
      | .ok unit =>
          match PartialApplicationCallableReadiness.check resolved r.runtime unit with
          | .error error => .error (.callable error)
          | .ok _ =>
              match ToClight.lowerTranslationUnit context unit with
              | .error error => .error (.lowering error)
              | .ok _ =>
                  match Initialization.initializationAndMainText r.moduleName
                      r.emitEnvironment r.localDeclarations with
                  | .error error => .error (.initialization error)
                  | .ok _ =>
                      match Clight.build r.moduleName r.emitEnvironment
                          r.localDeclarations with
                      | .error error => .error (.build error)
                      | .ok sections =>
                          match PartialApplicationCallableReadiness.check resolved
                              r.runtime
                              (sections.withFunctionSection unit
                                context.target.charSignedness) with
                          | .error error => .error (.fileCallable error)
                          | .ok _ =>
                              match ToClight.lowerTranslationUnit context
                                  (sections.withFunctionSection unit
                                    context.target.charSignedness) with
                              | .error error => .error (.fileLowering error)
                              | .ok lowered =>
                                  match evaluateFunctions context
                                      (resolved.context r.runtime)
                                      r.internalized.declarations.toList {} with
                                  | .error error => .error error
                                  | .ok definitions =>
                                      .ok {
                                        functions, unit, sections, lowered,
                                        definitions }

/-- Run the pipeline on the recording `r` under `cfg`; see the module docstring. -/
def evaluate (cfg : Config) (r : Recording) : Except Evaluation.Error Evaluation :=
  match functions_eq :
      Resolve.resolveFunctionTable r.emitEnvironment r.internalized.declarations
        r.otherModuleDeclarations with
  | .error error => .error (.resolve error)
  | .ok functions =>
      evaluateSection cfg.context r functions (r.functionSection functions functions_eq)

/-- `evaluate` reads only the lowering context of its configuration. -/
theorem evaluate_congr {cfg other : Config} (same : cfg.context = other.context) (r : Recording) :
    evaluate cfg r = evaluate other r := by
  unfold evaluate
  rw [same]

/-- An evaluation under `other` is one under every configuration with the same lowering context. -/
theorem evaluate_of_context {cfg other : Config} {r : Recording} {e : Evaluation}
    (same : cfg.context = other.context) (evaluated : evaluate other r = .ok e) :
    evaluate cfg r = .ok e :=
  (evaluate_congr same r).trans evaluated

/--
The facts of the stages after resolution of one evaluation `e` of `r` under
`cfg` on the function section `resolved`: the readiness check, the emission of
the function section and its checks, the initialization text of `r`, the
typed sections, the checks and the lowering of the file unit, and, for each
function evaluation, the emission and lowering of a
declaration of `r`.
-/
structure Evaluation.Stages (cfg : Config) (r : Recording) (resolved : Resolve.FunctionSection)
    (e : Evaluation) : Prop where
  ready : (FunctionSectionReadiness.check resolved r.runtime).isSome = true
  emit_eq : resolved.emit r.runtime = .ok e.unit
  callable : (PartialApplicationCallableReadiness.check resolved r.runtime e.unit).isOk = true
  lowers : (ToClight.lowerTranslationUnit cfg.context e.unit).isOk = true
  initialization_eq :
    Initialization.initializationAndMainText r.moduleName r.emitEnvironment
        r.localDeclarations =
      .ok r.initializationText
  build_eq :
    Clight.build r.moduleName r.emitEnvironment r.localDeclarations =
      .ok e.sections
  fileCallable :
    (PartialApplicationCallableReadiness.check resolved r.runtime
      (e.fileUnit cfg)).isOk = true
  lower_eq : ToClight.lowerTranslationUnit cfg.context (e.fileUnit cfg) = .ok e.lowered
  definitions_emitted :
    ∀ f ∈ e.definitions, f.declaration ∈ r.internalized.declarations.toList ∧
      Direct.emitFunctionDefinition (resolved.context r.runtime) f.declaration =
        .ok (some f.definition) ∧
      ToClight.lowerFunction cfg.context f.definition f.stringTable = .ok f.lowered

/--
Each function evaluation of `e` is the emission of a declaration of `r` and
the lowering of that emission.
-/
theorem Evaluation.Stages.definitions_valid {cfg : Config} {r : Recording}
    {resolved : Resolve.FunctionSection} {e : Evaluation} (stages : e.Stages cfg r resolved) :
    ∀ f ∈ e.definitions, ∃ declaration ∈ r.internalized.declarations.toList,
      Direct.emitFunctionDefinition (resolved.context r.runtime) declaration =
        .ok (some f.definition) ∧
      ToClight.lowerFunction cfg.context f.definition f.stringTable = .ok f.lowered :=
  fun f member =>
    let ⟨declarationMember, facts⟩ := stages.definitions_emitted f member
    ⟨f.declaration, declarationMember, facts⟩

/--
The facts of one evaluation `e` of `r` under `cfg`: the equation of its
function table, and the facts of the later stages on the function section of
`r` with that table.
-/
structure Evaluation.Valid (cfg : Config) (r : Recording) (e : Evaluation) : Prop where
  functions_eq :
    Resolve.resolveFunctionTable r.emitEnvironment r.internalized.declarations
        r.otherModuleDeclarations =
      .ok e.functions
  stages : e.Stages cfg r (r.functionSection e.functions functions_eq)

/--
Every function evaluation of `evaluateFunctions` is the emission and lowering
of one of the declarations.
-/
theorem evaluateFunctions_valid {context : ToClight.Context} {baseContext : Direct.Context} :
    ∀ {declarations : List (Decl .impure)} {stringTable : ToClight.StringTable}
      {evaluations : List FunctionEvaluation},
      evaluateFunctions context baseContext declarations stringTable = .ok evaluations →
      ∀ f ∈ evaluations, f.declaration ∈ declarations ∧
        Direct.emitFunctionDefinition baseContext f.declaration = .ok (some f.definition) ∧
        ToClight.lowerFunction context f.definition f.stringTable = .ok f.lowered
  | [], _, _, evaluated => by
      cases evaluated
      intro f member
      cases member
  | declaration :: declarations, stringTable, evaluations, evaluated => by
      unfold evaluateFunctions at evaluated
      rcases emitted : Direct.emitFunctionDefinition baseContext declaration with
        error | _ | definition
      · simp [emitted] at evaluated
      · simp only [emitted] at evaluated
        intro f member
        obtain ⟨sourceMember, facts⟩ := evaluateFunctions_valid evaluated f member
        exact ⟨.tail _ sourceMember, facts⟩
      simp only [emitted] at evaluated
      rcases loweredEq : ToClight.lowerFunction context definition stringTable with
        error | lowered
      · simp [loweredEq] at evaluated
      simp only [loweredEq] at evaluated
      rcases restEq :
          evaluateFunctions context baseContext declarations lowered.stringTable with
        error | rest
      · simp [restEq] at evaluated
      simp only [restEq] at evaluated
      cases evaluated
      intro f member
      cases member with
      | head => exact ⟨.head _, emitted, loweredEq⟩
      | tail _ member =>
          obtain ⟨sourceMember, facts⟩ := evaluateFunctions_valid restEq f member
          exact ⟨.tail _ sourceMember, facts⟩

/-- A successful run of the stages after resolution satisfies `Evaluation.Stages`. -/
theorem evaluateSection_stages {cfg : Config} {r : Recording}
    {functions : Resolve.FunctionTable} {resolved : Resolve.FunctionSection} {e : Evaluation}
    (evaluated : evaluateSection cfg.context r functions resolved = .ok e) :
    e.functions = functions ∧ e.Stages cfg r resolved := by
  unfold evaluateSection at evaluated
  rcases ready : FunctionSectionReadiness.check resolved r.runtime with _ | certificate
  · simp [ready] at evaluated
  simp only [ready] at evaluated
  rcases emit_eq : resolved.emit r.runtime with error | unit
  · simp [emit_eq] at evaluated
  simp only [emit_eq] at evaluated
  rcases callable : PartialApplicationCallableReadiness.check resolved r.runtime unit with
    error | callableCertificate
  · simp [callable] at evaluated
  simp only [callable] at evaluated
  rcases lowers : ToClight.lowerTranslationUnit cfg.context unit with error | loweredUnit
  · simp [lowers] at evaluated
  simp only [lowers] at evaluated
  rcases initialization_eq :
      Initialization.initializationAndMainText r.moduleName r.emitEnvironment
        r.localDeclarations with
    error | text
  · simp [initialization_eq] at evaluated
  simp only [initialization_eq] at evaluated
  rcases build_eq :
      Clight.build r.moduleName r.emitEnvironment r.localDeclarations with
    error | sections
  · simp [build_eq] at evaluated
  simp only [build_eq] at evaluated
  rcases fileCallable :
      PartialApplicationCallableReadiness.check resolved r.runtime
        (sections.withFunctionSection unit cfg.context.target.charSignedness) with
    error | fileCertificate
  · simp [fileCallable] at evaluated
  simp only [fileCallable] at evaluated
  rcases lower_eq :
      ToClight.lowerTranslationUnit cfg.context
        (sections.withFunctionSection unit cfg.context.target.charSignedness) with
    error | lowered
  · simp [lower_eq] at evaluated
  simp only [lower_eq] at evaluated
  rcases definitions_eq :
      evaluateFunctions cfg.context (resolved.context r.runtime)
        r.internalized.declarations.toList {} with
    error | definitions
  · simp [definitions_eq] at evaluated
  simp only [definitions_eq] at evaluated
  cases evaluated
  exact ⟨rfl, {
    ready := by rw [ready]; rfl
    emit_eq
    callable := by rw [callable]; rfl
    lowers := by rw [lowers]; rfl
    initialization_eq := by simp only [Recording.initializationText, initialization_eq]
    build_eq
    fileCallable := by
      rw [Evaluation.fileUnit, fileCallable]
      rfl
    lower_eq
    definitions_emitted := evaluateFunctions_valid definitions_eq }⟩

/-- A successful evaluation satisfies `Evaluation.Valid`. -/
theorem evaluate_valid {cfg : Config} {r : Recording} {e : Evaluation}
    (evaluated : evaluate cfg r = .ok e) : e.Valid cfg r := by
  unfold evaluate at evaluated
  split at evaluated
  · cases evaluated
  · next functions functions_eq =>
      obtain ⟨rfl, stages⟩ := evaluateSection_stages evaluated
      exact ⟨functions_eq, stages⟩

/--
The checks of an evaluation `e` of `r` under `cfg` with the facts `facts` that
`evaluate` does not compute: the typed sections render to the initialization
text of `r` (rendering uses well-founded recursion, and `evaluate` does not
compute the text, which the kernel builds character by character), the
string globals and the definitions of the lowered file unit have
distinct names, the CompCert helpers and the header define none of them other than the external
declarations that the header repeats (`Program.withoutRepeatedDeclarations`), and
every direct call of a lowered function to a function whose prototype the lowering drops
(`Program.headerFunctionIdentifiers`) names one of the assembled definitions
(`resolved`, checked by the kernel when omitted).
-/
structure Evaluation.Checks {cfg : Config} (facts : cfg.Facts) (r : Recording) (e : Evaluation) :
    Prop where
  render_eq : e.sections.render = r.initializationText
  own : ((e.lowered.stringGlobals ++ e.lowered.definitions).map Prod.fst).Nodup
  disjoint :
    ∀ name ∈ (e.lowered.stringGlobals ++
        Program.withoutRepeatedDeclarations facts.header.definitions e.lowered.definitions).map
          Prod.fst,
      name ∉ (facts.helpers ++ facts.header.definitions).map Prod.fst
  resolved :
    Program.unresolvedHeaderCallees cfg.context e.lowered.definitions
      (facts.helpers ++ e.lowered.stringGlobals ++ facts.header.definitions ++
        e.lowered.definitions) = [] := by decide +kernel

namespace Evaluation.Valid

variable {cfg : Config} {r : Recording} {e : Evaluation}

/-- The function section of a valid evaluation. -/
def «section» (valid : e.Valid cfg r) : Resolve.FunctionSection :=
  r.functionSection e.functions valid.functions_eq

/-- The recording resolves to the very section used by its successful evaluation. -/
theorem resolved_eq (valid : e.Valid cfg r) : r.resolved = .ok valid.section := by
  have resolved : Resolve.resolveFunctionSection r.emitEnvironment r.localDeclarations
      r.internalized r.otherModuleDeclarations = .ok valid.section := by
    unfold Resolve.resolveFunctionSection
    split
    · next failed => cases valid.functions_eq.symm.trans failed
    · next functions found =>
        have same : e.functions = functions := Except.ok.inj (valid.functions_eq.symm.trans found)
        subst functions
        rfl
  simp only [Recording.resolved, resolved]

/-- The complete C text named by the evaluation is the transparent emitter's output. -/
theorem output_eq (valid : e.Valid cfg r) : r.output = .ok (e.output r) := by
  have emitted : valid.section.emit r.runtime = .ok e.unit := valid.stages.emit_eq
  have initialized : Initialization.initializationAndMainText r.moduleName r.emitEnvironment
      valid.section.localDeclarations = .ok r.initializationText := valid.stages.initialization_eq
  simp only [Recording.output, valid.resolved_eq, bind, Except.bind, emitted, initialized,
    pure, Except.pure, Evaluation.output]

/-- The translation-unit certificate of the C file `e.output r`. -/
def translationUnit (valid : e.Valid cfg r) :
    Pipeline.GeneratedCTranslationUnitCertificate r.moduleName r.declarationNames
      (e.output r) valid.section r.runtime cfg.context :=
  .ofChecks cfg.target_eq.symm valid.stages.ready valid.stages.emit_eq
    valid.stages.callable valid.stages.lowers valid.stages.initialization_eq rfl

/-- The complete-Clight certificate of `e.output r`, whose lowering is `e.lowered`. -/
def clightFile (valid : e.Valid cfg r)
    (render_eq : e.sections.render = r.initializationText) :
    Clight.Certificate r.moduleName r.declarationNames (e.output r)
      valid.section r.runtime cfg.context where
  source := valid.translationUnit
  sections := e.sections
  build_eq := valid.stages.build_eq
  render_eq
  partialApplications := okValue _ valid.stages.fileCallable
  lowered := e.lowered
  lower_eq := valid.stages.lower_eq

/--
The typed sections of a valid evaluation of `r` render to the initialization
text of `r` when the sections `sections` that `Clight.build` produces
for `r` do.
-/
theorem render_eq_of_build (valid : e.Valid cfg r) {sections : Clight.GeneratedSections}
    (sections_eq :
      Clight.build r.moduleName r.emitEnvironment r.localDeclarations = .ok sections)
    (rendered : sections.render = r.initializationText) :
    e.sections.render = r.initializationText := by
  rw [Except.ok.inj (valid.stages.build_eq.symm.trans sections_eq)]
  exact rendered

/-- The string globals of `e.lowered`, in the order of the lowering. -/
def strings (e : Evaluation) : Program.StringGlobalOrder e.lowered.stringGlobals :=
  ⟨e.lowered.stringGlobals, List.Perm.refl _⟩

/--
The complete-program certificate of `e.output r` with the header of `facts`:
its program is `Program.assembled` of the prelude and `e.lowered`.
-/
def programCertificate (valid : e.Valid cfg r) (facts : cfg.Facts) (checks : e.Checks facts r) :
    Program.Certificate r.moduleName r.declarationNames (e.output r)
      valid.section r.runtime cfg.context facts.header cfg.main :=
  .ofUnit (valid.clightFile checks.render_eq) (strings e)
    (Program.assembled facts.helpers facts.header e.lowered (strings e) cfg.main) <| by
    refine Program.assemble_eq_ok facts.helpers_eq ?_ checks.resolved
    have nodup := Program.nodup_of_prelude facts.prelude_nodup
      ((((Program.withoutRepeatedDeclarations_sublist facts.header.definitions
        e.lowered.definitions).append_left e.lowered.stringGlobals).map Prod.fst).nodup checks.own)
      checks.disjoint
    rwa [Program.withoutRepeatedDeclarations_idem] at nodup

/--
The program of `valid.programCertificate facts checks` with the composite
environment of `facts`.
-/
def program (valid : e.Valid cfg r) (facts : cfg.Facts) (checks : e.Checks facts r) :
    Concrete.CheckedProgram where
  input := (valid.programCertificate facts checks).program
  composites := facts.composites
  compositeCheck := facts.composites_eq

/-- The checked program's input is the program of the complete-program certificate. -/
theorem program_input (valid : e.Valid cfg r) (facts : cfg.Facts) (checks : e.Checks facts r) :
    (valid.program facts checks).input = (valid.programCertificate facts checks).program :=
  rfl

/-- Every lowered definition of `e` is a definition of the checked program. -/
theorem mem_program (valid : e.Valid cfg r) (facts : cfg.Facts) (checks : e.Checks facts r)
    {definition : Clight.Ident × Clight.GlobDef} (member : definition ∈ e.lowered.definitions) :
    definition ∈ (valid.program facts checks).input.definitions :=
  Program.mem_assembled_of_mem_lowered member

end Evaluation.Valid

end CertiLean.EndToEnd
