/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import Lean

public import CertiLean.Base.Kernel.Evaluation
public import CertiLean.CompCert.V318.IdentifierNodup
public import CertiLean.EndToEnd.EntryCheck.Render
public import CertiLean.EndToEnd.Evaluation
public import CertiLean.Tactic.Axioms

/-!
# `certilean_certificate`: the certificate lemmas of an end-to-end example

Every example under `EndToEnd` states the same lemmas about the run of the pipeline on its
recorded module: the function section of `resolved` is `functionSection`, `Clight.build` gives
`sections`, the typed sections render to the initialization text, the checked program is the
assembled one, the emitter produces `definition`, and so on. `certilean_certificate kind`
generates one of them in the current namespace, under its usual name, from the names every
example defines (`resolved`, `runtime`, `functionSection`, `moduleName`, `environment`,
`initializationText`, `evaluation`, `recording`, `valid`, `checked`, `programCertificate`,
`internalDeclaration`, `definition`, `information`, `clightContext`, `lowered`, `identifier`).
Each statement is proved by the kernel: by `decide +kernel` on the success of one computation,
by `rfl` or `kernel_rfl`, or by `eq_okValue` / `eq_ok_some_get` when the right side is defined
as the value of a computation the kernel has shown to succeed (the generator reads the
definition to choose); `valid` and `function_mem` follow by `evaluate_valid` from
`evaluation_eq` (of `kernel_eval evaluation`) and by `mem_of_lookup` from a lookup, and
`render_eq` of an example with an `evaluation` from `valid`. No proof evaluates anything
outside the kernel. The command ends with `#assert_axioms` on the theorems it adds.

The kinds, with the declarations each one adds:

* `emit_eq`: `resolved.emit runtime = .ok functionSection`;
* `initializationText_eq`: `Initialization.initializationAndMainText moduleName environment
  resolved.localDeclarations = .ok initializationText`;
* `build_eq`: the definition `sections` (the checked value of `Clight.build moduleName
  environment resolved.localDeclarations`) and `Clight.build … = .ok sections`;
* `render_eq`: for an example with an `evaluation` (the run of `evaluate` on `recording`),
  `kernel_eval sections` of `Clight.build` on `recording` and `evaluation.sections.render =
  recording.initializationText`, from `valid` (`EntryCheck.Render.render_eq_of_valid`); otherwise `kernel_value initializationProgram`,
  `sections_entryPoint : sections.entryPoint = none` and `sections.render = initializationText`;
* `checks (facts := t)`: `evaluation.Checks t recording`, from `render_eq` and two kernel
  decisions (`t` is `Config.lp64Facts` when omitted);
* `checked_input`: `checked.input = programCertificate.program`;
* `definition_eq (declaration := d) (definition := c)`:
  `Direct.emitFunctionDefinition (resolved.context runtime) d = .ok (some c)`;
* `requireFunction_eq (declaration := d) (information := i)`:
  `Direct.requireFunction (resolved.context runtime) d.name = .ok i`;
* `valid (config := g)`: `evaluation.Valid g recording`, from `evaluation_eq` (`g` is
  `Config.lp64` when omitted);
* `lowered_eq (definition := f) (lowered := l)`:
  `ToClight.lowerFunction clightContext f {} = .ok l`;
* `lookup_identifier (identifier := x) (lowered := l)`:
  `checked.input.definitions.lookup x = some (.function (.internal l.function))`;
* `function_mem (identifier := x) (lowered := l) (lookup := h)`:
  `(x, .function (.internal l.function)) ∈ checked.input.definitions`, from the lookup `h`;
* `value_eq (declaration := d) (code := b)`: `d.value = .code b`, by `kernel_rfl`;
* `namesNodup (lowered := l)`: `((l.function.parameters ++ l.function.variables).map
  Prod.fst).Nodup`;
* `definitions_length (length := n)`: `evaluation.definitions.length = n`;
* `declaration_mem (declaration := d) (function := f)`: `d ∈
  resolved.internalized.declarations.toList`, from `valid.stages.definitions_emitted f` when
  `f` (an identifier unfolding to an element of `evaluation.definitions`) is given, otherwise as
  the element of a one-element list or by `simp` with `resolved`;
* `emitJoinPoints_eq (context := c) (code := b)`: `Direct.emitJoinPoints c b = .ok []`;
* `localType (context := c) (fvar := x) (type := t)`: `c.localType x = some t`;
* `parametersChecked (context := c) (state := s) (declaration := d) (lowered := l)`:
  `parametersReady c s.locals d.params.toList l.function.parameters = true`;
* `identifiersChecked (state := s)`: `identifiersAgree s = true`;
* `startState_identifiers (state := s)`:
  `ToClight.State.SourceIdentifiersAgree LP64ClightContext.context s`, from the check
  `identifiersAgree s` (`sourceIdentifiersAgree_of_check`);
* `compatibility (context := c) (declaration := d)`:
  `RuntimeRefinement.NatLiteralTargetCompatibility c LP64ClightContext.context`, from
  `programNatLiteralTargetCompatibilityAtDeclaration programCertificate`;
* `startState_locals (state := s) (binding := p)`: `s.locals = [p]`;
* `parameterLookup (parameter := x) (state := s) (binding := p) (locals := e)`:
  `ToClight.findLocal? x s.locals = some p`, from `e : s.locals = [p]`;
* `parameterTypeTranslation (type := t) (binding := p)`:
  `ToClight.ofType LP64ClightContext.context t = .ok p.type`;
* `lowered_variables (lowered := l) (variables := v)`: `l.function.variables = v`;
* `lowered_parameters (lowered := l) (parameters := ps)`: `l.function.parameters = ps`;
* `params_eq (declaration := d) (parameters := ps)`: `d.params = ps`;
* `directContext_target (context := c)`: `c.target = Surface.TargetModel.lp64`;
* `selfCallsReady (context := c) (code := b)`: `Readiness.CodeSelfCallsReady c.currentFunction
  c.currentParameters.toList b`, from `ToImpureReadiness.checkCode_sound` and the kernel's run of
  the check `checkCode (codeFuel b + 1)`;
* `globalsCovered (context := c) (globals := g) (information := i)`:
  `Readiness.ContextCoversGlobals c g` for the global information `g` of one function, by
  `ContextCoversGlobals.ofSingleFunction` at its resolved information `i`, whose signature types
  `Closing.signatureCheck` accepts in the kernel;
* `prelude_nodup (header := h) (numbers := r) (numbers_eq := e)`: the LP64 CompCert helpers
  and `h` define distinct names, by the kernel's test of their numbers `r` (`e` states that
  they are the numbers of those names), or by `identifiers_nodup` when neither `r`, `e` nor
  `reservedNumbers_eq` is given or defined;
* `lowered_disjoint (header := h) (numbers := r) (numbers_eq := e)`: no name of `strings` or of
  the lowered definitions of `clight` is a name of the LP64 CompCert helpers or of `h`, by the
  kernel's test of their numbers against `r`.

With `(function := f)`, `lowered_eq` states instead `ToClight.lowerFunction clightContext
f.definition f.stringTable = .ok l`, from `valid.stages.definitions_emitted f`.

`d`, `c` and `i` default to `internalDeclaration`, `definition` and `information` (`c` to
`directContext` for `emitJoinPoints_eq`, `localType`, `parametersChecked`, `compatibility`,
`directContext_target`, `selfCallsReady` and `globalsCovered`,
`d` to `declaration` for `parametersChecked` and `compatibility`), and `f`, `x`, `l`, `h`, `b`
and `s` to `definition`, `identifier`, `lowered`, `lookup_identifier`, `code` and `startState`
(`x` to `parameterName` for `parameterLookup`), `p`, `e` and `v` to `parameterBinding`,
`startState_locals` and `[]`; `localType` needs `x` and `t`, `parameterTypeTranslation` needs
`t` and `definitions_length` needs `n`;
`(name := n)` renames the theorem, and a doc comment before the command replaces the generated
docstring of the theorem. The statements are elaborated in the namespace of the command, so each
name means the example's own declaration.

The definition kinds add the definitions of the same names that the lemmas read; where an
example has an `evaluation` (and `valid`), the value is read off the checked run, otherwise it is
the value the kernel checks step by step:

* `resolved`: `valid.section`, or the function section of `environment`, `declaration`,
  `internalDeclaration`, `locals` and `information`;
* `runtime`: the abbreviation `recording.runtime`;
* `declarationNames`: `recording.declarationNames`;
* `functionSection` and `initializationText`: the values of `resolved.emit runtime` and of
  `Initialization.initializationAndMainText moduleName environment resolved.localDeclarations`
  (empty on an error, which `emit_eq` and `initializationText_eq` exclude);
* `output`: `evaluation.output recording`, or the envelope around `functionSection` and
  `initializationText`;
* `translationUnit (moduleName := m) (declarationNames := n) (context := c)`: the
  `Pipeline.GeneratedCTranslationUnitCertificate m n output resolved runtime c`, from `valid` or
  by `.ofChecks` from `emit_eq` and `initializationText_eq`;
* `functionSectionCertificate`: `translationUnit.envelope.functionSection`;
* `unit`: `sections` with the function section of `translationUnit`;
* `clight`: the `Clight.Certificate` of `translationUnit`, from `loweredUnit` and
  `loweredUnit_eq` when the example defines them, otherwise by `.ofChecks`;
* `strings`: the string globals of `clight.lowered` in their order;
* `programCertificate (moduleName := m) (declarationNames := n) (context := c) (header := h)
  (main := e) (facts := t)`: `valid.programCertificate t checks`; for an example with `strings`,
  `Program.assembled` of the LP64 helpers, `h`, `clight.lowered` and `strings`; otherwise by
  `.ofChecks clight`;
* `assembled`: `programCertificate.program`;
* `checked (facts := t)`: `valid.program t checks`, or the checked `Concrete.checkProgram
  assembled`;
* `function (index := k)`: the element `k` of `evaluation.definitions`;
* `definition`: the C definition `Direct.emitFunctionDefinition` produces for
  `internalDeclaration`;
* `lowered (function := f)`: `f.lowered`, or the checked `ToClight.lowerFunction clightContext
  definition {}`;
* `identifier (definition := c)`: `LP64ClightContext.sourceIdentifier c.name`;
* `directContext (declaration := d)`: the emitter context
  `FunctionContext.forDeclaration (resolved.context runtime) d`;
* `information (declaration := d)`: the checked value of
  `Direct.requireFunction (resolved.context runtime) d.name` (`d` defaults to `declaration`);
* `declaration`: `function.declaration`;
* `parameterBinding (sourceName := x) (type := t)`: the variable binding of the C name `x` with
  the Clight type `t`; `x` and `t` default to `parameterName` and `uint8Type`;
* `parameterLowering (definition := c) (stringTable := s)`: the checked lowering of the
  parameters of `c` by `ToClight.addParameter clightContext` from the string table `s`;
* `startState (lowering := p)`: `p.2`;
* `body (context := x) (code := b)`: the checked value of `Direct.emitCode x b`;
* `bodyLowering (body := b) (state := t)`: the checked `ToClight.lowerStatements clightContext
  [b]` from `t`;
* `placement (model := M) (definition := c) (stringTable := s) (body := b) (code := q)
  (context := x) (lowered := l) (lowering := p) (state := t) (statements := u)
  (lowered_eq := e)`: the `EmittedFunctionStartPlacement x q clightContext l continuation` of a
  body that starts the function at `_start`, for every continuation of `M runtime` (of every
  model when `M` is omitted): `c` with the parameters of `p` lowered from `s` to the state `t`,
  the body `b` lowered from `t` by `u`, and `e : ToClight.lowerFunction clightContext c s = .ok
  l`. In `startState`, `body`, `bodyLowering` and `placement`, `x`, `l`, `p`, `t`, `u` and `e`
  default to `directContext`, `lowered`, `parameterLowering`, `startState`, `bodyLowering` and
  `lowered_eq`, so an example with several functions generates each one's placement under its
  own names;
* `functionNames (code := q) (declaration := d) (context := x) (lowered := l) (placement := p)
  (information := i) (requireFunction_eq := r) (value_eq := v) (definition_eq := e)`: the
  `EmittedFunctionNameCertificate` of `x` and `l.function` for every runtime and continuation of
  `clightModel checked runtime`: the body `q` at `p`, the base context `resolved.context runtime`
  at the example's own `runtime`, the declaration `d` with the information `i`, and the
  emitter's facts `r`, `v` and `e` about them; `x`, `l`, `p`, `i`, `r`, `v` and `e` default to
  `directContext`, `lowered`, `placement`, `information`, `requireFunction_eq`, `value_eq` and
  `definition_eq`;
* `programEnvironment (declaration := d)`: the `ErasedLetProgramEnvironment programCertificate
  checked runtime d directContext lowered.function`, from `checked_input` and `functionNames`;
* `closedPrimitives (declaration := d)`: `Source.Model.prims.closeCalls [d]`;
* `entryState (parameter := x)`: the source state `(objectSource o).1.write x.fvarId
  (objectSource o).2` for `o : Option UInt32`;
* `callee (code := q) (context := x) (declaration := d) (information := i) (lowered := l)
  (placement := p) (state := s) ...`: the `GeneratedCallee checked runtime`, for every runtime,
  of a function with the body `q` placed at `_start` (`p .stop`), no partial application and no
  partial application local, its base context `resolved.context runtime` at the example's own
  `runtime`. Its readiness facts come from the function section `f` at `declaration_mem` and
  `value_eq`; its parameter origins and facts from one kernel evaluation of
  `Closing.calleeParametersCheck x s d l.function.parameters` (no parameter is void, each one is
  a scalar or an object parameter), which needs the module `EndToEnd.Closing.CalleeParameters`;
  `ready` is the compiler readiness of `q` over all the parameters of `d`. The other keys are
  `joinPoints`, `requireFunction_eq`, `value_eq`, `definition_eq`, `functionSection`,
  `declaration_mem`, `selfCallsReady`, `globals`, `globalsCovered`, `ready` and
  `loweringIdentifiers`, each defaulting to the example's declaration of that name, with `x`,
  `d`, `i`, `l`, `p`, `s`, `f` and `ready` defaulting to `directContext`, `declaration`,
  `information`, `lowered`, `placement`, `startState`, `translationUnit.envelope.functionSection`
  and `codeReady`, and `loweringIdentifiers` to `sourceIdentifiersAgree_of_check
  identifiersChecked`.

`m`, `n` and `c` default to `moduleName`, `declarationNames` and `clightContext`, `h`, `e` and
`t` to `Config.lp64Facts.header`, `Config.lp64.main` (`main` without `valid`) and
`Config.lp64Facts`, `k` to `0` and `c` of `identifier` to `definition`; `d` defaults to
`internalDeclaration` (to `declaration` for `closedPrimitives`), `c` of `parameterLowering` and
`placement` to `definition`, `s` to the empty string table, `b` to `body` and `x` to
`parameter`; `b` of `body` and `q` default to `code`; `g` and `i` of `globalsCovered` default
to `globals` and `information`; `h`, `r` and `e` of `prelude_nodup` and `lowered_disjoint`
default to `header`, `reservedNumbers` and `reservedNumbers_eq`.
-/

public meta section

namespace CertiLean.EndToEnd

open Lean Elab Command
open CertiLean.CompCert.V318
open CertiLean.EmitC

/--
A computation of an optional value that the kernel has shown to succeed with `some`: it
returns the value `Option.get` takes out of its `okValue`.
-/
theorem eq_ok_some_get {ε α : Type} (result : Except ε (Option α))
    (succeeds : result.isOk = true) (present : (okValue result succeeds).isSome = true) :
    result = .ok (some ((okValue result succeeds).get present)) := by
  rw [Option.some_get]
  exact eq_okValue result succeeds

/-- One named argument `(key := value)` of `certilean_certificate`. -/
syntax certificateArgument := "(" ident " := " term ")"

/--
`certilean_certificate kind (key := value)*` adds the certificate lemma `kind` of the example of
the current namespace; the module docstring of `CertiLean.Tactic.Certify.Certificate` lists
the kinds, their statements and their arguments.
-/
syntax (name := certileanCertificate) (docComment)?
  "certilean_certificate " ident (ppSpace certificateArgument)* : command

namespace Certificate

/-- The value of the constant `term` names, when it is an identifier of a definition. -/
def definitionValue? (term : Term) : CommandElabM (Option Expr) := do
  unless term.raw.isIdent do return none
  -- No record: the command elaborates a term that is no constant and gives the error.
  try
    let name ← liftCoreM <| realizeGlobalConstNoOverload term
    return (← getEnv).find? name |>.bind (·.value?)
  catch _ => return none

/-- Whether `value` is `okValue r h`, with `r` an application of `head` when given. -/
def isOkValue (value : Expr) (head? : Option Name := none) : Bool :=
  value.isAppOfArity ``okValue 4 &&
    head?.all fun head => (value.getArg! 2).isAppOf head

/-- Whether `value` is `(okValue r h).get h'`. -/
def isOkValueGet (value : Expr) : Bool :=
  value.isAppOfArity ``Option.get 3 && isOkValue (value.getArg! 1)

/-- The source text of `term`, for a generated docstring. -/
def text (term : Term) : String :=
  toString (toString term.raw.prettyPrint).trimAscii

/-- The identifier `name`, unhygienic, so that it means the example's own declaration. -/
def named (name : Name) : Ident :=
  mkIdent name

/-- The argument `term` as an identifier, for `unfold`; an error if it is not one. -/
def identifier (term : Term) : CommandElabM Ident := do
  unless term.raw.isIdent do
    throwErrorAt term "certilean_certificate: the function must be an identifier"
  return ⟨term.raw⟩

/--
Elaborate `command`, the declaration `name` of the current namespace, and give it the
docstring `doc`; return its full name.
-/
def declare (name : Name) (doc : String) (command : TSyntax `command) : CommandElabM Name := do
  elabCommand command
  let declName := (← getCurrNamespace) ++ name
  liftCoreM <| addDocStringCore declName doc
  return declName

/-- The kinds of `certilean_certificate` and the argument keys each one takes. -/
def kinds : List (Name × List Name) :=
  [(`emit_eq, []), (`initializationText_eq, []), (`build_eq, []), (`render_eq, []),
    (`checks, [`facts]), (`checked_input, []),
    (`definition_eq, [`declaration, `definition]),
    (`requireFunction_eq, [`declaration, `information]), (`valid, [`config]),
    (`lowered_eq, [`definition, `lowered, `function]),
    (`lookup_identifier, [`identifier, `lowered]),
    (`function_mem, [`identifier, `lowered, `lookup]), (`value_eq, [`declaration, `code]),
    (`namesNodup, [`lowered]), (`definitions_length, [`length]),
    (`declaration_mem, [`declaration, `function]), (`emitJoinPoints_eq, [`context, `code]),
    (`localType, [`context, `fvar, `type]),
    (`parametersChecked, [`context, `state, `declaration, `lowered]),
    (`identifiersChecked, [`state]), (`startState_identifiers, [`state]),
    (`compatibility, [`context, `declaration]), (`startState_locals, [`state, `binding]),
    (`parameterLookup, [`parameter, `state, `binding, `locals]),
    (`parameterTypeTranslation, [`type, `binding]), (`lowered_variables, [`lowered, `variables]),
    (`lowered_parameters, [`lowered, `parameters]),
    (`params_eq, [`declaration, `parameters]),
    (`directContext_target, [`context]), (`selfCallsReady, [`context, `code]),
    (`globalsCovered, [`context, `globals, `information]),
    (`prelude_nodup, [`header, `numbers, `numbers_eq]),
    (`lowered_disjoint, [`header, `numbers, `numbers_eq]),
    (`resolved, []), (`runtime, []), (`declarationNames, []), (`functionSection, []),
    (`initializationText, []), (`output, []),
    (`translationUnit, [`moduleName, `declarationNames, `context]),
    (`functionSectionCertificate, []), (`unit, []), (`clight, []), (`strings, []),
    (`programCertificate, [`moduleName, `declarationNames, `context, `header, `facts, `main]),
    (`assembled, []), (`checked, [`facts]), (`function, [`index]), (`definition, []),
    (`lowered, [`function]), (`identifier, [`definition]),
    (`directContext, [`declaration]), (`information, [`declaration]), (`declaration, []),
    (`parameterBinding, [`sourceName, `type]), (`parameterLowering, [`definition, `stringTable]),
    (`startState, [`lowering]), (`body, [`context, `code]), (`bodyLowering, [`body, `state]),
    (`placement, [`model, `definition, `stringTable, `body, `code, `context, `lowered, `lowering,
      `state, `statements, `lowered_eq]),
    (`functionNames, [`code, `declaration, `context, `lowered, `placement, `information,
      `requireFunction_eq, `value_eq, `definition_eq]),
    (`programEnvironment, [`declaration]),
    (`closedPrimitives, [`declaration]),
    (`entryState, [`parameter]),
    (`callee, [`code, `context, `declaration, `information, `lowered, `placement, `state,
      `joinPoints, `requireFunction_eq, `value_eq, `definition_eq, `functionSection,
      `declaration_mem, `selfCallsReady, `globals, `globalsCovered, `ready,
      `loweringIdentifiers])]

/-- Whether the current namespace defines `name`: the definition kinds read it to choose the
form of an example (one evaluated by `evaluate`, with `valid`, or one checked step by step). -/
def defined (name : Name) : CommandElabM Bool :=
  return (← getEnv).contains ((← getCurrNamespace) ++ name)

set_option hygiene false in
/--
Add the definition `kind` under the name `name`, with the docstring `doc?` when given, reading
the arguments from `argument?`; return the declarations added. The quotations are unhygienic:
every name in a generated definition means what it means at the command, as it did in the
definitions the kinds replace.
-/
def generateDefinition (kind name : Name) (doc? : Option String)
    (argument? : Name → Option Term) : CommandElabM (Array Name) := do
  let id := mkIdent name
  let argumentOr (key : Name) (default : Term) : Term := (argument? key).getD default
  let add (generated : String) (command : TSyntax `command) : CommandElabM (Array Name) := do
    return #[← declare name (doc?.getD generated) command]
  let moduleName := argumentOr `moduleName (named `moduleName)
  let declarationNames := argumentOr `declarationNames (named `declarationNames)
  let context := argumentOr `context (named `clightContext)
  match kind with
  | `resolved =>
      if ← defined `valid then
        add "The function section of `recording`." (← `(command|
          def $id : Resolve.FunctionSection := valid.section))
      else
        add "The function section prepared by the emitter for `declarationNames`." (← `(command|
          def $id : Resolve.FunctionSection where
            environment := environment
            localDeclarations := #[declaration]
            internalized := {
              declarations := #[internalDeclaration]
              locals := locals }
            otherModuleDeclarations := #[]
            functions := { entries := [information] }
            functions_eq := by kernel_rfl))
  | `runtime =>
      add "The pinned LP64 target and the recorded closure-arity limit." (← `(command|
        abbrev $id : Resolve.RuntimeBoundary := recording.runtime))
  | `declarationNames =>
      add "The declaration names passed to `emitCForDecls`." (← `(command|
        def $id : Array Name := recording.declarationNames))
  | `functionSection =>
      add "The function section emitted by the transparent emitter." (← `(command|
        def $id : Surface.TranslationUnit :=
          match resolved.emit runtime with
          | .ok unit => unit
          | .error _ => { items := [] }))
  | `initializationText =>
      add "The initialization text rendered by the transparent emitter." (← `(command|
        def $id : String :=
          match
              Initialization.initializationAndMainText moduleName environment
                resolved.localDeclarations with
          | .ok text => text
          | .error _ => ""))
  | `output =>
      if ← defined `evaluation then
        add "The C file of the transparent emitter on `recording`." (← `(command|
          def $id : String := evaluation.output recording))
      else
        add "The complete C file of the transparent emitter." (← `(command|
          def $id : String :=
            Envelope.fileHeaderText moduleName environment.imports ++
              functionSection.render ++
              initializationText ++
              Envelope.fileFooterText))
  | `translationUnit =>
      if ← defined `valid then
        add "The decomposition of `output`, from the checks of `valid`." (← `(command|
          def $id :
              Pipeline.GeneratedCTranslationUnitCertificate $moduleName $declarationNames
                output resolved runtime $context :=
            valid.translationUnit))
      else
        add "The decomposition of `output`, from the kernel's checks of \
            the function section." (← `(command|
          def $id :
              Pipeline.GeneratedCTranslationUnitCertificate $moduleName $declarationNames
                output resolved runtime $context :=
            .ofChecks rfl (by decide +kernel) emit_eq (by decide +kernel)
              (by decide +kernel) initializationText_eq rfl))
  | `functionSectionCertificate =>
      add "The function section of `output`, its emission, and its lowering." (← `(command|
        def $id : Pipeline.FunctionSectionCertificate resolved runtime clightContext output :=
          translationUnit.envelope.functionSection))
  | `unit =>
      add "The complete Surface C unit: the function section and initialization." (← `(command|
        def $id : Surface.TranslationUnit :=
          sections.withFunctionSection translationUnit.envelope.functionSection.unit
            clightContext.target.charSignedness))
  | `clight =>
      if ← defined `loweredUnit then
        add "The complete generated C file and its Clight lowering." (← `(command|
          def $id :
              Clight.Certificate moduleName declarationNames output resolved
                runtime clightContext where
            source := translationUnit
            sections := sections
            build_eq := build_eq
            render_eq := render_eq
            partialApplications :=
              okValue (PartialApplicationCallableReadiness.check resolved runtime unit)
                (by decide +kernel)
            lowered := loweredUnit
            lower_eq := loweredUnit_eq))
      else
        add "The complete generated C file and its Clight lowering." (← `(command|
          def $id :
              Clight.Certificate moduleName declarationNames output resolved
                runtime clightContext :=
            .ofChecks translationUnit build_eq render_eq (by decide +kernel)
              (by decide +kernel)))
  | `strings =>
      add "The string globals of the lowered unit, in the order of the lowering." (← `(command|
        def $id : Program.StringGlobalOrder clight.lowered.stringGlobals :=
          ⟨clight.lowered.stringGlobals, List.Perm.refl _⟩))
  | `programCertificate =>
      let header := argumentOr `header (named `Config.lp64Facts.header)
      if ← defined `valid then
        let facts := argumentOr `facts (named `Config.lp64Facts)
        let main := argumentOr `main (named `Config.lp64.main)
        add "The complete-program certificate of the generated C file `output`." (← `(command|
          def $id :
              Program.Certificate $moduleName $declarationNames output resolved runtime
                $context $header $main :=
            valid.programCertificate $facts checks))
      else if ← defined `strings then
        let main := argumentOr `main (named `main)
        add "The complete-program certificate of the generated C file `output`: its program is \
            `Program.assembled` of the LP64 helpers, `header` and the lowered unit." (← `(command|
          noncomputable def $id :
              Program.Certificate moduleName declarationNames output resolved
                runtime clightContext $header $main :=
            .ofUnit clight strings
              (Program.assembled lp64Helpers $header clight.lowered strings $main)
              (Program.assemble_eq_ok lp64Helpers_eq
                (Program.nodup_of_prelude prelude_nodup (by identifiers_nodup) lowered_disjoint)
                (by decide +kernel))))
      else
        let main := argumentOr `main (named `main)
        add "The complete-program certificate of the generated C file `output`." (← `(command|
          def $id :
              Program.Certificate moduleName declarationNames output resolved
                runtime clightContext $header $main :=
            .ofChecks clight (by decide +kernel)))
  | `assembled =>
      add "The CompCert program assembled from the complete unit and the header." (← `(command|
        def $id : Clight.ProgramInput := programCertificate.program))
  | `checked =>
      let certificateName := (← getCurrNamespace) ++ `programCertificate
      let fromCertificate := (← definitionValue? (named `assembled)).any fun value =>
        value.isAppOfArity ``Program.Certificate.program 9 && (value.getArg! 8).isConstOf certificateName
      if ← defined `valid then
        let facts := argumentOr `facts (named `Config.lp64Facts)
        add "The assembled program with the checked composite \
            environment of the header." (← `(command|
          def $id : Concrete.CheckedProgram := valid.program $facts checks))
      else if fromCertificate then
        add "The assembled program with the checked composite environment of its header." (← `(command|
          def $id : Concrete.CheckedProgram := programCertificate.withCheckedLayout (by decide +kernel)))
      else
        add "The assembled program with its checked composite environment." (← `(command|
          def $id : Concrete.CheckedProgram :=
            okValue (Concrete.checkProgram assembled) (by decide +kernel)))
  | `function =>
      let index := argumentOr `index (← `(0))
      add s!"The emitted C function number {text index} of `evaluation` and its Clight \
          lowering." (← `(command|
        def $id : FunctionEvaluation :=
          evaluation.definitions[$index]'(by rw [definitions_length]; decide)))
  | `definition =>
      add "The C definition the emitter produces for `internalDeclaration`." (← `(command|
        def $id : Surface.FunctionDefinition :=
          (okValue
              (Direct.emitFunctionDefinition (resolved.context runtime)
                internalDeclaration)
              (by decide +kernel)).get
            (by decide +kernel)))
  | `lowered =>
      match argument? `function with
      | some function =>
          add s!"The Clight lowering of the C function of `{text function}`." (← `(command|
            def $id : ToClight.LoweredFunction := ($function).lowered))
      | none =>
          add "The checked Clight lowering of `definition`." (← `(command|
            def $id : ToClight.LoweredFunction :=
              okValue (ToClight.lowerFunction clightContext definition {})
                (by decide +kernel)))
  | `identifier =>
      let definition := argumentOr `definition (named `definition)
      add s!"The CompCert identifier of the C function `{text definition}`." (← `(command|
        def $id : Clight.Ident := LP64ClightContext.sourceIdentifier ($definition).name))
  | `directContext =>
      let declaration := argumentOr `declaration (named `internalDeclaration)
      add s!"The emitter context inside `{text declaration}`." (← `(command|
        abbrev $id : Direct.Context :=
          FunctionContext.forDeclaration (resolved.context runtime) $declaration))
  | `information =>
      let declaration := argumentOr `declaration (named `declaration)
      add s!"The C names and modes the emitter resolves for `{text declaration}`." (← `(command|
        def $id : Direct.FunctionInfo :=
          okValue (Direct.requireFunction (resolved.context runtime) ($declaration).name)
            (by decide +kernel)))
  | `declaration =>
      add "The internalized declaration of `function`." (← `(command|
        abbrev $id : Decl .impure := function.declaration))
  | `parameterBinding =>
      let sourceName := argumentOr `sourceName (named `parameterName)
      let type := argumentOr `type (named `uint8Type)
      add "The checked lowering binding of the parameter." (← `(command|
        def $id : ToClight.LocalBinding where
          sourceName := $sourceName
          identifier := LP64ClightContext.sourceIdentifier $sourceName
          type := $type
          kind := .variable))
  | `parameterLowering =>
      let definition := argumentOr `definition (named `definition)
      let stringTable := argumentOr `stringTable (← `({}))
      add s!"The lowering of the parameter list of `{text definition}` from the string table \
          `{text stringTable}`." (← `(command|
        def $id : List (Clight.Ident × Clight.CType) × ToClight.State :=
          okValue
            ((($definition).parameters.mapM (ToClight.addParameter clightContext)).run
              { stringTable := $stringTable })
            (by decide +kernel)))
  | `startState =>
      let lowering := argumentOr `lowering (named `parameterLowering)
      add "The lowering state at `_start`: the parameters are the only locals." (← `(command|
        abbrev $id : ToClight.State := ($lowering).2))
  | `body =>
      let directContext := argumentOr `context (named `directContext)
      let code := argumentOr `code (named `code)
      add s!"The Surface-C body the emitter produces for `{text code}`." (← `(command|
        def $id : Surface.Statement :=
          okValue (Direct.emitCode $directContext $code) (by decide +kernel)))
  | `bodyLowering =>
      let body := argumentOr `body (named `body)
      let state := argumentOr `state (named `startState)
      add "The checked Clight lowering of the body at `_start`." (← `(command|
        def $id : List Clight.Statement × ToClight.State :=
          okValue ((ToClight.lowerStatements clightContext [$body]).run $state)
            (by decide +kernel)))
  | `placement =>
      let definition := argumentOr `definition (named `definition)
      let stringTable := argumentOr `stringTable (← `({}))
      let body := argumentOr `body (named `body)
      let code := argumentOr `code (named `code)
      let directContext := argumentOr `context (named `directContext)
      let lowered := argumentOr `lowered (named `lowered)
      let lowering := argumentOr `lowering (named `parameterLowering)
      let state := argumentOr `state (named `startState)
      let statements := argumentOr `statements (named `bodyLowering)
      let loweredEq := argumentOr `lowered_eq (named `lowered_eq)
      let value ← `({
        definition := $definition
        stringTable := $stringTable
        parameters := ($lowering).1
        parameterState := $state
        bodyInitialLoweringState := $state
        bodyFinalLoweringState := ($statements).2
        surfaceOuterBefore := []
        body := $body
        entryName := "_start"
        entryLabel := LP64ClightContext.sourceIdentifier "_start"
        clightOuterBefore := []
        bodyStatements := ($statements).1
        bodyEmission := eq_okValue _ _
        definitionBody := by kernel_rfl
        parametersLowering := eq_okValue _ _
        entryIdentifier := rfl
        outerBeforeLowering := by
          rw [ToClight.lowerStatements]
          rfl
        bodyLowering := eq_okValue _ _
        functionLowering := $loweredEq
        outerLabelsAbsent := by
          intro statement member
          simp at member })
      let doc := "The emitted placement of the body inside its lowered C function: nothing \
        precedes `_start`."
      match argument? `model with
      | some model =>
          add doc (← `(command|
            def $id (runtime : Concrete.Runtime.Interface)
                (continuation : ClightSemantics.Continuation ($model runtime)) :
                EmittedFunctionStartPlacement $directContext $code clightContext $lowered
                  continuation :=
              $value))
      | none =>
          add doc (← `(command|
            def $id {model : ClightSemantics.Model}
                (continuation : ClightSemantics.Continuation model) :
                EmittedFunctionStartPlacement $directContext $code clightContext $lowered
                  continuation :=
              $value))
  | `functionNames =>
      let baseRuntime := mkIdent ((← getCurrNamespace) ++ `runtime)
      let code := argumentOr `code (named `code)
      let declaration := argumentOr `declaration (named `internalDeclaration)
      let directContext := argumentOr `context (named `directContext)
      let lowered := argumentOr `lowered (named `lowered)
      let placement := argumentOr `placement (named `placement)
      let information := argumentOr `information (named `information)
      let requireFunction := argumentOr `requireFunction_eq (named `requireFunction_eq)
      let value := argumentOr `value_eq (named `value_eq)
      let emission := argumentOr `definition_eq (named `definition_eq)
      add "The emitted function, with the emission and placement data from which its separation \
          from runtime helper names is derived." (← `(command|
        def $id (runtime : Concrete.Runtime.Interface)
            (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
            OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
              (model := clightModel checked runtime) (clightContext := LP64ClightContext.context)
              $directContext ($lowered).function where
          code := $code
          lowered := $lowered
          continuation := continuation
          placement := $placement (continuation := continuation)
          function_eq := rfl
          baseContext := resolved.context $baseRuntime
          declaration := $declaration
          info := $information
          sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
          requireFunction := $requireFunction
          active := by decide +kernel
          value_eq := $value
          emission := $emission))
  | `programEnvironment =>
      let declaration := argumentOr `declaration (named `internalDeclaration)
      add "The program environment of the erased lets of the body: the checked program is the \
          assembled one and its function names are the emitted ones." (← `(command|
        def $id (runtime : Concrete.Runtime.Interface)
            (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
            ErasedLetProgramEnvironment programCertificate checked runtime $declaration
              directContext lowered.function :=
          ⟨checked_input, rfl, functionNames runtime continuation⟩))
  | `closedPrimitives =>
      let declaration := argumentOr `declaration (named `declaration)
      add s!"The primitives of the closed module `[{text declaration}]`: a call of the \
          declaration runs its body." (← `(command|
        abbrev $id : CertiLean.Runtime.Primitives :=
          Source.Model.prims.closeCalls [$declaration]))
  | `entryState =>
      let parameter := argumentOr `parameter (named `parameter)
      add s!"The source state binding the parameter `{text parameter}` to the source \
          representation `(objectSource o).2` of `o`." (← `(command|
        def $id (o : Option UInt32) : CertiLean.Runtime.State :=
          (objectSource o).1.write ($parameter).fvarId (objectSource o).2))
  | `callee =>
      let baseRuntime := mkIdent ((← getCurrNamespace) ++ `runtime)
      let code := argumentOr `code (named `code)
      let directContext := argumentOr `context (named `directContext)
      let declaration := argumentOr `declaration (named `declaration)
      let information := argumentOr `information (named `information)
      let lowered := argumentOr `lowered (named `lowered)
      let placement := argumentOr `placement (named `placement)
      let state := argumentOr `state (named `startState)
      let joinPoints := argumentOr `joinPoints (named `joinPoints)
      let requireFunction := argumentOr `requireFunction_eq (named `requireFunction_eq)
      let value := argumentOr `value_eq (named `value_eq)
      let emission := argumentOr `definition_eq (named `definition_eq)
      let functionSection :=
        argumentOr `functionSection (named `translationUnit.envelope.functionSection)
      let member := argumentOr `declaration_mem (named `declaration_mem)
      let selfCalls := argumentOr `selfCallsReady (named `selfCallsReady)
      let globals := argumentOr `globals (named `globals)
      let globalsCovered := argumentOr `globalsCovered (named `globalsCovered)
      let ready := argumentOr `ready (named `codeReady)
      let identifiers := argumentOr `loweringIdentifiers
        (← `(sourceIdentifiersAgree_of_check identifiersChecked))
      add "The function as a generated function of `checked`: its emitted placement at \
          `_start`, readiness facts and parameter origins, each computed by the kernel from the \
          recorded module." (← `(command|
        noncomputable def $id (runtime : Concrete.Runtime.Interface) :
            GeneratedCallee checked runtime :=
          have calleeParametersChecked :
              CertiLean.EndToEnd.Closing.calleeParametersCheck $directContext $state $declaration
                ($lowered).function.parameters = true := by
            decide +kernel
          { ($functionSection).bodyReadiness $member $value with
            baseContext := resolved.context $baseRuntime
            directContext := $directContext
            declaration := $declaration
            code := $code
            info := $information
            lowered := $lowered
            placement := $placement .stop
            outerEmpty := rfl
            joinPoints := $joinPoints
            context_eq := rfl
            functionInfo := $requireFunction
            active := by decide +kernel
            value := $value
            functionEmission := $emission
            selfCallsReady := $selfCalls
            partialApplicationsReady := ⟨by repeat' constructor⟩
            partialApplicationLocalsReady :=
              PartialApplicationLocalReadiness.Environment.empty ⟨by repeat' constructor⟩
            globals := $globals
            globalsCovered := $globalsCovered
            ready := by
              rw [CertiLean.EndToEnd.Closing.nonvoid_of_calleeParametersCheck calleeParametersChecked]
              exact $ready
            origins := CertiLean.EndToEnd.Closing.checkedOrigins calleeParametersChecked
            parameters_eq := (CertiLean.EndToEnd.Closing.clightParameters_checkedOrigins calleeParametersChecked).symm
            namesNodup := by decide +kernel
            parametersByValue := CertiLean.EndToEnd.Closing.byValueType_of_calleeParametersReady
              (CertiLean.EndToEnd.Closing.ready_of_calleeParametersCheck calleeParametersChecked)
            loweringIdentifiers := $identifiers
            localNamesInjective := localNamesInjective_forDeclaration (by decide +kernel)
            parameterTypes := CertiLean.EndToEnd.Closing.localTypes_of_calleeParametersCheck calleeParametersChecked
            parametersNodup := by decide +kernel }))
  | _ => throwError "certilean_certificate: unknown kind {kind}; the kinds are {kinds.map (·.1)}"

/--
Add the lemma `kind` under the name `name`, with the docstring `doc?` when given, reading the
arguments from `argument?`; return the theorems added.
-/
def generate (kind name : Name) (doc? : Option String) (argument? : Name → Option Term) :
    CommandElabM (Array Name) := do
  let theoremName := mkIdent name
  let docOr (generated : String) := doc?.getD generated
  let argumentOr (key : Name) (default : Name := key) : Term := (argument? key).getD (named default)
  let runtime := named `runtime
  match kind with
  | `emit_eq =>
      let functionSection := named `functionSection
      return #[← declare name (docOr "The transparent emitter produces the function section \
          `functionSection` from `resolved` under `runtime`; the kernel decides that it \
          succeeds.") (← `(command|
        theorem $theoremName : $(named `resolved.emit) $runtime = Except.ok $functionSection := by
          have succeeds : ($(named `resolved.emit) $runtime).isOk = true := by decide +kernel
          unfold $functionSection:ident
          split
          · next unit emitted => exact emitted
          · next error emitted =>
              rw [emitted] at succeeds
              simp [Except.isOk, Except.toBool] at succeeds))]
  | `initializationText_eq =>
      let initializationText := named `initializationText
      return #[← declare name (docOr "The initialization and `main` text of the local \
          declarations of `resolved` in `environment` is `initializationText`; the kernel \
          decides that the renderer succeeds.") (← `(command|
        theorem $theoremName :
            Initialization.initializationAndMainText $(named `moduleName) $(named `environment)
                $(named `resolved.localDeclarations) =
              Except.ok $initializationText := by
          have succeeds :
              (Initialization.initializationAndMainText $(named `moduleName)
                $(named `environment) $(named `resolved.localDeclarations)).isOk = true := by
            decide +kernel
          unfold $initializationText:ident
          split
          · next text rendered => exact rendered
          · next error rendered =>
              rw [rendered] at succeeds
              simp [Except.isOk, Except.toBool] at succeeds))]
  | `build_eq =>
      let sections := named `sections
      discard <| declare `sections "The typed initialization and entry-point sections \
          `Clight.build` produces from `environment`, whose success the kernel decides."
        (← `(command|
          def $sections : Clight.GeneratedSections :=
            okValue (Clight.build $(named `moduleName) $(named `environment)
              $(named `resolved.localDeclarations)) (by decide +kernel)))
      return #[← declare name (docOr "`Clight.build` produces `sections` from `environment` \
          and the local declarations of `resolved`.") (← `(command|
        theorem $theoremName :
            Clight.build $(named `moduleName) $(named `environment)
                $(named `resolved.localDeclarations) =
              Except.ok $sections :=
          eq_okValue _ _))]
  | `render_eq =>
      let sections := named `sections
      if (← getEnv).contains ((← getCurrNamespace) ++ `evaluation) then
        elabCommand (← `(command|
          kernel_eval $sections : Clight.GeneratedSections :=
            Clight.build $(named `recording.moduleName) $(named `recording.emitEnvironment)
              $(named `recording.localDeclarations)))
        return #[← declare name (docOr "The typed sections of `evaluation` render to the \
            initialization text of `recording`.") (← `(command|
          theorem $theoremName :
              $(named `evaluation.sections.render) = $(named `recording.initializationText) :=
            CertiLean.EndToEnd.EntryCheck.Render.render_eq_of_valid $(named `valid)))]
      let initializationProgram := named `initializationProgram
      elabCommand (← `(command|
        kernel_value $initializationProgram : InitializationClight.Program :=
          $(named `sections.initialization)))
      let entryPoint ← declare `sections_entryPoint "The typed sections `sections` have no \
          entry point." (← `(command|
        theorem $(named `sections_entryPoint) : $(named `sections.entryPoint) = Option.none := by
          have absent : $(named `sections.entryPoint).isNone = true := by decide +kernel
          simpa using absent))
      return #[entryPoint, ← declare name (docOr "The typed sections render to the text of \
          the transparent emitter.") (← `(command|
        theorem $theoremName : $(named `sections.render) = $(named `initializationText) := by
          simp only [Clight.GeneratedSections.render, $(named `sections_entryPoint):ident]
          rw [$(named `initializationProgram.eq):ident]
          simp only [$initializationProgram:ident, InitializationClight.Program.render,
            InitializationClight.Section.render,
            InitializationClight.importedDeclarationText,
            InitializationClight.renderStatements,
            InitializationClight.Statement.render, Surface.Expr.render,
            Surface.IntegerSuffix.render, List.map_cons, List.map_nil]
          decide +kernel))]
  | `checks =>
      let facts ← match argument? `facts with
        | some facts => pure facts
        | none => `(Config.lp64Facts)
      return #[← declare name (docOr "The checks of `evaluation` that `evaluate` does not \
          compute: the rendering of its typed sections (`render_eq`), and the freshness of its \
          lowered names for the prelude of the facts.") (← `(command|
        theorem $theoremName : $(named `evaluation.Checks) $facts $(named `recording) where
          $(named `render_eq):ident := $(named `render_eq)
          $(named `own):ident := by decide +kernel
          $(named `disjoint):ident := by decide +kernel))]
  | `checked_input =>
      let checked := named `checked
      let checkedOkValue := (← definitionValue? checked).any (isOkValue · ``Concrete.checkProgram)
      let proof ← if checkedOkValue then `(Concrete.checkProgram_input (eq_okValue _ _))
        else `(rfl)
      return #[← declare name (docOr "The program of `checked` is the assembled program of \
          `programCertificate`.") (← `(command|
        theorem $theoremName : $(named `checked.input) = $(named `programCertificate.program) :=
          $proof))]
  | `definition_eq =>
      let declaration ← match argument? `declaration with
        | some declaration => pure declaration
        | none => pure (named `internalDeclaration)
      let definition ← match argument? `definition with
        | some definition => pure definition
        | none => pure (named `definition)
      let definitionOkValue := (← definitionValue? definition).any isOkValueGet
      let proof ← if definitionOkValue then `(eq_ok_some_get _ _ _) else `(by kernel_rfl)
      return #[← declare name (docOr s!"The emitter produces `{text definition}` \
          for `{text declaration}` in the resolved context of `runtime`.")
        (← `(command|
          theorem $theoremName :
              Direct.emitFunctionDefinition ($(named `resolved.context) $runtime) $declaration =
                Except.ok (Option.some $definition) :=
            $proof))]
  | `requireFunction_eq =>
      let declaration ← match argument? `declaration with
        | some declaration => pure declaration
        | none => pure (named `internalDeclaration)
      let information ← match argument? `information with
        | some information => pure information
        | none => pure (named `information)
      let informationOkValue := (← definitionValue? information).any (isOkValue ·)
      let proof ← if informationOkValue then `(eq_okValue _ _) else `(by kernel_rfl)
      return #[← declare name (docOr s!"The resolved context of `runtime` finds \
          `{text information}` for the name of `{text declaration}`.")
        (← `(command|
          theorem $theoremName :
              Direct.requireFunction ($(named `resolved.context) $runtime) ($declaration).name =
                Except.ok $information :=
            $proof))]
  | `valid =>
      let config ← match argument? `config with
        | some config => pure config
        | none => `(Config.lp64)
      return #[← declare name (docOr "The facts of every stage of `evaluation`.") (← `(command|
        theorem $theoremName : $(named `evaluation.Valid) $config $(named `recording) :=
          evaluate_valid $(named `evaluation_eq)))]
  | `lowered_eq =>
      let definition := argumentOr `definition
      let lowered := argumentOr `lowered
      if let some function := argument? `function then
        let functionIdent ← identifier function
        return #[← declare name (docOr s!"`ToClight.lowerFunction` lowers the C function of \
            `{text function}` with its string table to `{text lowered}` \
            (`definitions_emitted`).") (← `(command|
          theorem $theoremName :
              ToClight.lowerFunction $(named `clightContext) ($function).definition
                  ($function).stringTable =
                Except.ok $lowered :=
            ($(named `valid.stages.definitions_emitted) $function (by
              unfold $functionIdent:ident
              exact List.getElem_mem _)).2.2))]
      return #[← declare name (docOr s!"`ToClight.lowerFunction` lowers \
          `{text definition}` in `clightContext` to `{text lowered}`.")
        (← `(command|
          theorem $theoremName :
              ToClight.lowerFunction $(named `clightContext) $definition {} =
                Except.ok $lowered :=
            eq_okValue _ _))]
  | `lookup_identifier =>
      let identifier := argumentOr `identifier
      let lowered := argumentOr `lowered
      return #[← declare name (docOr s!"The checked program defines \
          `{text identifier}` as the internal function of \
          `{text lowered}`.") (← `(command|
        theorem $theoremName :
            List.lookup $identifier $(named `checked.input.definitions) =
              Option.some (.function (.internal ($lowered).function)) := by
          first
          | rw [($(named `checked_input))]
            apply Program.Certificate.lookup_lowered $(named `programCertificate) <;> kernel_rfl
          | kernel_rfl))]
  | `function_mem =>
      let identifier := argumentOr `identifier
      let lowered := argumentOr `lowered
      let lookup := argumentOr `lookup `lookup_identifier
      return #[← declare name (docOr s!"The definitions of the checked program contain \
          `{text identifier}` with the internal function of \
          `{text lowered}`.") (← `(command|
        theorem $theoremName :
            ($identifier, .function (.internal ($lowered).function)) ∈
              $(named `checked.input.definitions) :=
          mem_of_lookup $lookup))]
  | `value_eq =>
      let declaration := argumentOr `declaration `internalDeclaration
      let code := argumentOr `code
      return #[← declare name (docOr s!"The internalized declaration `{text declaration}` has \
          the body `{text code}`.") (← `(command|
        theorem $theoremName : ($declaration).value = .code $code := by
          kernel_rfl))]
  | `namesNodup =>
      let lowered := argumentOr `lowered
      return #[← declare name (docOr s!"The C names of the parameters and locals of \
          `{text lowered}` are pairwise different; the kernel decides it.") (← `(command|
        theorem $theoremName :
            ((($lowered).function.parameters ++ ($lowered).function.variables).map
              Prod.fst).Nodup := by
          decide +kernel))]
  | `definitions_length =>
      let some length := argument? `length
        | throwError "certilean_certificate: definitions_length needs (length := n)"
      return #[← declare name (docOr s!"The module emits {text length} C functions; the kernel \
          decides it.") (← `(command|
        theorem $theoremName : $(named `evaluation.definitions.length) = $length := by
          decide +kernel))]
  | `declaration_mem =>
      let declaration := argumentOr `declaration `internalDeclaration
      let declarations := named `resolved.internalized.declarations.toList
      if let some function := argument? `function then
        let functionIdent ← identifier function
        return #[← declare name (docOr s!"The internalized declarations of `resolved` contain \
            `{text declaration}` (`definitions_emitted`).") (← `(command|
          theorem $theoremName : $declaration ∈ $declarations :=
            ($(named `valid.stages.definitions_emitted) $function (by
              unfold $functionIdent:ident
              exact List.getElem_mem _)).1))]
      return #[← declare name (docOr s!"The internalized declarations of `resolved` contain \
          `{text declaration}`.") (← `(command|
        theorem $theoremName : $declaration ∈ $declarations := by
          first
            | exact List.mem_singleton.mpr rfl
            | simp [$(named `resolved):ident]))]
  | `emitJoinPoints_eq =>
      let context := argumentOr `context `directContext
      let code := argumentOr `code
      return #[← declare name (docOr s!"The body `{text code}` declares no join point.")
        (← `(command|
          theorem $theoremName : $(named `Direct.emitJoinPoints) $context $code = Except.ok [] := by
            kernel_rfl))]
  | `directContext_target =>
      let context := argumentOr `context `directContext
      return #[← declare name (docOr s!"The emitter context `{text context}` targets LP64.")
        (← `(command|
          theorem $theoremName : ($context).target = $(named `Surface.TargetModel.lp64) := by
            kernel_rfl))]
  | `selfCallsReady =>
      let context := argumentOr `context `directContext
      let code := argumentOr `code
      return #[← declare name
        (docOr s!"Every full self call in `{text code}` is ready for the parameters of \
          `{text context}`.")
        (← `(command|
          theorem $theoremName :
              $(named `CertiLean.EmitC.Readiness.CodeSelfCallsReady) ($context).currentFunction
                ($context).currentParameters.toList $code :=
            $(named `CertiLean.Passes.ToImpureReadiness.checkCode_sound)
              (fuel := $(named `CertiLean.codeFuel) $code + 1) (by decide +kernel)))]
  | `globalsCovered =>
      let context := argumentOr `context `directContext
      let globals := argumentOr `globals `globals
      let information := argumentOr `information `information
      return #[← declare name
        (docOr s!"The emitter context `{text context}` covers the global information \
          `{text globals}` of its one function.")
        (← `(command|
          theorem $theoremName :
              $(named `CertiLean.EmitC.Readiness.ContextCoversGlobals) $context $globals :=
            $(named `CertiLean.EmitC.Readiness.ContextCoversGlobals.ofSingleFunction)
              (fun _ => rfl) $information (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
              ($(named `CertiLean.EndToEnd.Closing.signatureTypesReady_of_signatureCheck)
                (name := ($information).signature.name) (by decide +kernel)).2))]
  | `prelude_nodup | `lowered_disjoint =>
      let header := argumentOr `header
      let numbers := argumentOr `numbers `reservedNumbers
      let numbersEq := argumentOr `numbers_eq `reservedNumbers_eq
      let toNat := named `CertiLean.CompCert.V318.Clight.Positive.toNat
      let prelude ← `((($(named `CertiLean.EndToEnd.lp64Helpers) ++ ($header).definitions).map
        Prod.fst))
      let numbersOf ← `(tactic|
        rw [show ($prelude).map $toNat = $numbers from $numbersEq])
      if kind == `prelude_nodup then
        let byNumbers := (argument? `numbers).isSome || (argument? `numbers_eq).isSome ||
          (← defined `reservedNumbers_eq)
        let proof ← if byNumbers then
            `(term| $(named `CertiLean.EndToEnd.nodup_of_natNodupCheck_map) $toNat
              (by $numbersOf:tactic; decide +kernel))
          else `(term| by identifiers_nodup)
        return #[← declare name (docOr s!"The LP64 CompCert helpers and `{text header}` define \
            distinct names.") (← `(command|
          theorem $theoremName : ($prelude).Nodup := $proof))]
      else
        let element := mkIdent `name
        return #[← declare name (docOr s!"No name of the string globals or lowered definitions is \
            a name of the LP64 CompCert helpers or of `{text header}`: the test of their numbers \
            against `{text numbers}`.") (← `(command|
          theorem $theoremName :
              ∀ $element:ident ∈ ($(named `strings.ordered) ++
                  $(named `clight.lowered.definitions)).map Prod.fst,
                $element ∉ $prelude := by
            refine $(named `CertiLean.EndToEnd.not_mem_of_natDisjointCheck_map) $toNat ?_
            $numbersOf:tactic
            decide +kernel))]
  | `localType =>
      let context := argumentOr `context `directContext
      let some fvar := argument? `fvar
        | throwError "certilean_certificate: localType needs (fvar := x)"
      let some type := argument? `type
        | throwError "certilean_certificate: localType needs (type := t)"
      return #[← declare name (docOr s!"The emitter context `{text context}` types the local \
          `{text fvar}` as `{text type}`.") (← `(command|
        theorem $theoremName : ($context).localType $fvar = Option.some $type := by
          kernel_rfl))]
  | `parametersChecked =>
      let context := argumentOr `context `directContext
      let state := argumentOr `state `startState
      let declaration := argumentOr `declaration
      let lowered := argumentOr `lowered
      return #[← declare name (docOr s!"The parameters of `{text declaration}` have their types \
          in `{text context}`, and the lowering state `{text state}` binds their C names, as \
          variables, to the C parameters of `{text lowered}` of the same position; the kernel \
          decides it.") (← `(command|
        theorem $theoremName :
            $(named `parametersReady) $context ($state).locals ($declaration).params.toList
              ($lowered).function.parameters = true := by
          decide +kernel))]
  | `identifiersChecked =>
      let state := argumentOr `state `startState
      return #[← declare name (docOr s!"Each binding of the lowering state `{text state}` has \
          the LP64 identifier of its name; the kernel decides it.") (← `(command|
        theorem $theoremName : $(named `identifiersAgree) $state = true := by
          decide +kernel))]
  | `startState_identifiers =>
      let state := argumentOr `state `startState
      return #[← declare name (docOr s!"The source identifiers of the lowering state \
          `{text state}` agree.") (← `(command|
        theorem $theoremName :
            $(named `ToClight.State.SourceIdentifiersAgree) $(named `LP64ClightContext.context)
              $state :=
          $(named `sourceIdentifiersAgree_of_check) (by decide +kernel)))]
  | `compatibility =>
      let context := argumentOr `context `directContext
      let declaration := argumentOr `declaration
      return #[← declare name (docOr s!"The natural literals of `{text declaration}` are \
          compatible with the LP64 target of `programCertificate`.") (← `(command|
        theorem $theoremName :
            $(named `RuntimeRefinement.NatLiteralTargetCompatibility) $context
              $(named `LP64ClightContext.context) :=
          $(named `programNatLiteralTargetCompatibilityAtDeclaration)
            $(named `programCertificate) (declaration := $declaration) rfl rfl))]
  | `startState_locals =>
      let state := argumentOr `state `startState
      let binding := argumentOr `binding `parameterBinding
      return #[← declare name (docOr s!"The only local of the lowering state `{text state}` is \
          `{text binding}`.") (← `(command|
        theorem $theoremName : ($state).locals = [$binding] := by
          kernel_rfl))]
  | `parameterLookup =>
      let parameter := argumentOr `parameter `parameterName
      let state := argumentOr `state `startState
      let binding := argumentOr `binding `parameterBinding
      let locals := argumentOr `locals `startState_locals
      return #[← declare name (docOr s!"The lowering state `{text state}` finds the parameter \
          `{text parameter}` at `{text binding}`.") (← `(command|
        theorem $theoremName :
            $(named `ToClight.findLocal?) $parameter ($state).locals = Option.some $binding := by
          rw [$locals:term]
          simp [$(named `ToClight.findLocal?):ident, $binding:term]))]
  | `parameterTypeTranslation =>
      let some type := argument? `type
        | throwError "certilean_certificate: parameterTypeTranslation needs (type := t)"
      let binding := argumentOr `binding `parameterBinding
      return #[← declare name (docOr s!"The LP64 Clight type of `{text type}` is the type of \
          `{text binding}`.") (← `(command|
        theorem $theoremName :
            $(named `ToClight.ofType) $(named `LP64ClightContext.context) $type =
              Except.ok ($binding).type := by
          kernel_rfl))]
  | `lowered_variables =>
      let lowered := argumentOr `lowered
      let variables ← match argument? `variables with
        | some variables => pure variables
        | none => `([])
      return #[← declare name (docOr s!"The C locals of `{text lowered}` are \
          `{text variables}`.") (← `(command|
        theorem $theoremName : ($lowered).function.variables = $variables := by
          kernel_rfl))]
  | `params_eq =>
      let declaration := argumentOr `declaration `internalDeclaration
      let some parameters := argument? `parameters
        | throwError "certilean_certificate: params_eq needs (parameters := ps)"
      return #[← declare name (docOr s!"The parameters of `{text declaration}` are \
          `{text parameters}`.") (← `(command|
        theorem $theoremName : ($declaration).params = $parameters := by
          kernel_rfl))]
  | `lowered_parameters =>
      let lowered := argumentOr `lowered
      let some parameters := argument? `parameters
        | throwError "certilean_certificate: lowered_parameters needs (parameters := ps)"
      return #[← declare name (docOr s!"The C parameters of `{text lowered}` are \
          `{text parameters}`.") (← `(command|
        theorem $theoremName : ($lowered).function.parameters = $parameters := by
          kernel_rfl))]
  | _ => generateDefinition kind name doc? argument?

end Certificate

open Certificate in
/--
The elaborator of `certilean_certificate kind (key := value)*`: it requires `kind` to be a known kind
and each key to be `name` or an argument of `kind`, adds the lemma `kind` under the given `name` (by
default `kind`) with the given docstring (`generate`), and checks the axioms of the added theorems
against `Tactic.Axioms.defaultAllowed`.
-/
@[command_elab certileanCertificate]
def elabCertiLeanCertificate : CommandElab := fun stx => do
  match stx with
  | `($[$doc?:docComment]? certilean_certificate $kind:ident $arguments:certificateArgument*) =>
      let arguments ← arguments.mapM fun argument => match argument with
        | `(certificateArgument| ($key:ident := $value)) => pure (key, value)
        | _ => throwUnsupportedSyntax
      let kind := kind.getId
      let some (_, keys) := kinds.find? (·.1 == kind)
        | throwError "certilean_certificate: unknown kind {kind}; the kinds are \
            {kinds.map (·.1)}"
      let mut name := kind
      for (key, value) in arguments do
        if key.getId == `name then
          unless value.raw.isIdent do
            throwErrorAt value "certilean_certificate: the name must be an identifier"
          name := value.raw.getId
        else unless keys.contains key.getId do
          throwErrorAt key "certilean_certificate: {kind} takes no argument {key.getId}; it \
            takes {`name :: keys}"
      let doc? ← doc?.mapM fun doc => liftCoreM (getDocStringText doc)
      let argument? (key : Name) := arguments.findSome? fun (k, value) =>
        if k.getId == key then some value else none
      let theorems ← generate kind name doc? argument?
      Tactic.Axioms.assertAxioms theorems Tactic.Axioms.defaultAllowed
  | _ => throwUnsupportedSyntax

end CertiLean.EndToEnd
