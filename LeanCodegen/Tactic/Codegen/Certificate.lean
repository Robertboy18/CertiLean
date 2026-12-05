/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Evaluation
import LeanCodegen.Tactic.Axioms

/-!
# `codegen_certificate`: the certificate lemmas of an end-to-end example

Every example under `EndToEnd` states the same lemmas about the run of the pipeline on its
recorded module: the function section of `resolved` is `functionSection`, `Clight.build` gives
`sections`, the typed sections render to the initialization text, the checked program is the
assembled one, the emitter produces `definition`, and so on. `codegen_certificate kind`
generates one of them in the current namespace, under its usual name, from the names every
example defines (`resolved`, `runtime`, `functionSection`, `moduleName`, `environment`,
`initializationText`, `evaluation`, `recording`, `valid`, `checked`, `programCertificate`,
`internalDeclaration`, `definition`, `information`, `clightContext`, `lowered`, `identifier`).
Each statement is proved by the kernel: by `decide +kernel` on the success of one computation,
by `rfl` or `kernel_rfl`, or by `eq_okValue` / `eq_ok_some_get` when the right side is defined
as the value of a computation the kernel has shown to succeed (the generator reads the
definition to choose); `valid` and `function_mem` follow by `evaluate_valid` from
`evaluation_eq` (of `kernel_eval evaluation`) and by `mem_of_lookup` from a lookup. No proof
evaluates anything outside the kernel. The command ends with `#assert_axioms` on the theorems
it adds.

The kinds, with the declarations each one adds:

* `emit_eq`: `resolved.emit runtime = .ok functionSection`;
* `initializationText_eq`: `Initialization.initializationAndMainText moduleName environment
  resolved.localDeclarations = .ok initializationText`;
* `build_eq`: the definition `sections` (the checked value of `Clight.build moduleName
  environment resolved.localDeclarations`) and `Clight.build … = .ok sections`;
* `render_eq`: for an example with an `evaluation` (the run of `evaluate` on `recording`),
  `kernel_eval sections` of `Clight.build` on `recording` and `evaluation.sections.render =
  recording.initializationText`; otherwise `kernel_value initializationProgram`,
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
* `value_eq (declaration := d) (code := b)`: `d.value = .code b`, by `rfl`;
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
* `lowered_variables (lowered := l) (variables := v)`: `l.function.variables = v`.

With `(function := f)`, `lowered_eq` states instead `ToClight.lowerFunction clightContext
f.definition f.stringTable = .ok l`, from `valid.stages.definitions_emitted f`.

`d`, `c` and `i` default to `internalDeclaration`, `definition` and `information` (`c` to
`directContext` for `emitJoinPoints_eq`, `localType`, `parametersChecked` and `compatibility`,
`d` to `declaration` for `parametersChecked` and `compatibility`), and `f`, `x`, `l`, `h`, `b`
and `s` to `definition`, `identifier`, `lowered`, `lookup_identifier`, `code` and `startState`
(`x` to `parameterName` for `parameterLookup`), `p`, `e` and `v` to `parameterBinding`,
`startState_locals` and `[]`; `localType` needs `x` and `t`, `parameterTypeTranslation` needs
`t` and `definitions_length` needs `n`;
`(name := n)` renames the theorem, and a doc comment before the command replaces the generated
docstring of the theorem. The statements are elaborated in the namespace of the command, so each
name means the example's own declaration.
-/

namespace LeanCodegen.EndToEnd

open Lean Elab Command
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/--
A computation of an optional value that the kernel has shown to succeed with `some`: it
returns the value `Option.get` takes out of its `okValue`.
-/
theorem eq_ok_some_get {ε α : Type} (result : Except ε (Option α))
    (succeeds : result.isOk = true) (present : (okValue result succeeds).isSome = true) :
    result = .ok (some ((okValue result succeeds).get present)) := by
  rw [Option.some_get]
  exact eq_okValue result succeeds

/-- One named argument `(key := value)` of `codegen_certificate`. -/
syntax certificateArgument := "(" ident " := " term ")"

/--
`codegen_certificate kind (key := value)*` adds the certificate lemma `kind` of the example of
the current namespace; the module docstring of `LeanCodegen.Tactic.Codegen.Certificate` lists
the kinds, their statements and their arguments.
-/
syntax (name := codegenCertificate) (docComment)?
  "codegen_certificate " ident (ppSpace certificateArgument)* : command

namespace Certificate

/-- The value of the constant `term` names, when it is an identifier of a definition. -/
def definitionValue? (term : Term) : CommandElabM (Option Expr) := do
  unless term.raw.isIdent do return none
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
    throwErrorAt term "codegen_certificate: the function must be an identifier"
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

/-- The kinds of `codegen_certificate` and the argument keys each one takes. -/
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
    (`parameterTypeTranslation, [`type, `binding]), (`lowered_variables, [`lowered, `variables])]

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
            $(named `valid.render_eq_of_build) $(named `sections_eq) <| by
              simp only [$sections:ident, Clight.GeneratedSections.render,
                InitializationClight.Program.render, InitializationClight.Section.render,
                InitializationClight.importedDeclarationText,
                InitializationClight.renderStatements, InitializationClight.Statement.render,
                Surface.Expr.render, Surface.IntegerSuffix.render, List.map_cons,
                List.map_nil]
              decide +kernel))]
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
          kernel_rfl))]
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
        theorem $theoremName : ($declaration).value = .code $code := rfl))]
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
        | throwError "codegen_certificate: definitions_length needs (length := n)"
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
  | `localType =>
      let context := argumentOr `context `directContext
      let some fvar := argument? `fvar
        | throwError "codegen_certificate: localType needs (fvar := x)"
      let some type := argument? `type
        | throwError "codegen_certificate: localType needs (type := t)"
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
        | throwError "codegen_certificate: parameterTypeTranslation needs (type := t)"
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
  | _ => throwError "codegen_certificate: unknown kind {kind}; the kinds are \
      {kinds.map (·.1)}"

end Certificate

open Certificate in
/--
The elaborator of `codegen_certificate kind (key := value)*`: it requires `kind` to be a known kind
and each key to be `name` or an argument of `kind`, adds the lemma `kind` under the given `name` (by
default `kind`) with the given docstring (`generate`), and checks the axioms of the added theorems
against `Tactic.Axioms.defaultAllowed`.
-/
@[command_elab codegenCertificate]
def elabCodegenCertificate : CommandElab := fun stx => do
  match stx with
  | `($[$doc?:docComment]? codegen_certificate $kind:ident $arguments:certificateArgument*) =>
      let arguments ← arguments.mapM fun argument => match argument with
        | `(certificateArgument| ($key:ident := $value)) => pure (key, value)
        | _ => throwUnsupportedSyntax
      let kind := kind.getId
      let some (_, keys) := kinds.find? (·.1 == kind)
        | throwError "codegen_certificate: unknown kind {kind}; the kinds are \
            {kinds.map (·.1)}"
      let mut name := kind
      for (key, value) in arguments do
        if key.getId == `name then
          unless value.raw.isIdent do
            throwErrorAt value "codegen_certificate: the name must be an identifier"
          name := value.raw.getId
        else unless keys.contains key.getId do
          throwErrorAt key "codegen_certificate: {kind} takes no argument {key.getId}; it \
            takes {`name :: keys}"
      let doc? ← doc?.mapM fun doc => liftCoreM (getDocStringText doc)
      let argument? (key : Name) := arguments.findSome? fun (k, value) =>
        if k.getId == key then some value else none
      let theorems ← generate kind name doc? argument?
      Tactic.Axioms.assertAxioms theorems Tactic.Axioms.defaultAllowed
  | _ => throwUnsupportedSyntax

end LeanCodegen.EndToEnd
