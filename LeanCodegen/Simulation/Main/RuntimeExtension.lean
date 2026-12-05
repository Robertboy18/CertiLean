/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Inline
import LeanCodegen.CompCert.V318.Backend

/-!
# Clight executions under a larger global environment, more external calls and renamed identifiers

`Model.withGlobals model globals` is `model` with its global environment (`findSymbol`,
`findVariableInfo`, `findFunction`, `findFunctionPointer`) and its external-call relation replaced
by those of `globals` (`Model.Globals`). States, continuations and the evaluation, function-entry
and step relations of `model` carry over unchanged (`State.withGlobals`, `EvalExpr.withGlobals`,
`FunctionEntry1.withGlobals`): an evaluation reads the global environment only to find the block
of a global variable (`findSymbol`), a step only that and the function of a call (`findFunction`),
and only the external-call steps (`externalFunction`, `builtin`) consult the external calls. When
the symbols, functions and external calls of `globals` contain those of `model`, every Clight step
and every finite execution of `model` is one of the new model (`Step.withGlobals`,
`Steps.withGlobals`).

In the concrete model, `CheckedProgram.withInput program input` is the checked program of an
input with the composite types of `program`, with the composite environment of `program`, and its
model over `base.withGlobals globals` is, by definition, the model of `program` over `base` with
the global environment of `input` and the external calls `externalCall`.
`Steps.ofProgramExtension` moves a concrete execution of `program` over `base` to such a program
and runtime when the global environment of `input` contains the symbols and functions of that of
`program` and `externalCall` contains the calls of `base`. `Steps.ofRuntimeExtension` is the case
of the input of `program`: every runtime layer built by `extend` (the base calls or the layer's
rules) has the form `base.withGlobals globals`, and a runtime rule defined by a Clight
execution over `base`, such as the `lean_run_main` rule of `RunMainRuntimeLayer`, uses it to run
that execution in the extended runtime.

`Clight.Statement.rename names` maps the name of each variable (`Clight.Expr.variable`) of a
statement by `names`, and `Clight.Function.rename`, `Clight.Fundef.rename`, `Clight.GlobDef.rename`
and `Clight.ProgramInput.rename` extend it to functions, global definitions and programs (with the
names of the definitions); temporaries, field names and labels are unchanged. `Step.rename` moves a
step of `model` to a step of `model.withGlobals globals` between the renamed states
(`State.rename`) under the hypotheses `Model.Renaming`: each symbol of `model` is at the same block
under its new name in `globals`, each function of `model` is, renamed, the function at the same
value, the external calls of `globals` contain those of `model`, and the entry of each internal
function that `model` can call is that of the renamed function and binds no local that `names`
moves (`LocalEnvironment.Fixes`). The step keeps the invariant `State.Fixes` (the local
environments of the state and of its call frames are fixed by `names`, and a called internal
function is one of `model`); `Steps.rename` is the case of finite executions. The `withGlobals`
family (`EvalExpr.withGlobals`, `Step.withGlobals`, `Steps.withGlobals`)
is the identity renaming (`Model.Renaming.ofExtension`).

In the concrete model, `clightRenaming` is the `Model.Renaming` of the model of a checked program
to the global environment of `program.input.rename names` for an injective `names` that fixes the
parameters and local variables of the internal functions of the program
(`Global.ofProgram_rename_findSymbol`, `Global.ofProgram_rename_findFunction`): a run of the
program is a run of the renamed program (`Steps.ofRenaming`), which is how the private names of a
C file (`static` definitions such as `_G_initialized`) are renamed apart before a link.
`Clight.Ident.swapAll` exchanges the identifiers of a list of pairs, an injective renaming, and
`Clight.ProgramInput.localsFixed` is a test, sound by
`Clight.ProgramInput.fixesLocals_of_localsFixed`, that a renaming fixes the parameters and local
variables of every internal function of a program.
-/

namespace LeanCodegen.CompCert.V318.Clight

/-- `expression` with the name of each global or local variable (`Expr.variable`) mapped by
`names`; temporaries and field names are unchanged. -/
def Expr.rename (names : Ident → Ident) : Expr → Expr
  | .constInt bits type => .constInt bits type
  | .constFloat bits type => .constFloat bits type
  | .constSingle bits type => .constSingle bits type
  | .constLong bits type => .constLong bits type
  | .variable name type => .variable (names name) type
  | .tempVariable name type => .tempVariable name type
  | .dereference pointer type => .dereference (pointer.rename names) type
  | .addressOf value type => .addressOf (value.rename names) type
  | .unary operation value type => .unary operation (value.rename names) type
  | .binary operation left right type =>
      .binary operation (left.rename names) (right.rename names) type
  | .cast value type => .cast (value.rename names) type
  | .field value name type => .field (value.rename names) name type
  | .sizeOf measuredType resultType => .sizeOf measuredType resultType
  | .alignOf measuredType resultType => .alignOf measuredType resultType

/-- Renaming keeps the type of an expression. -/
@[simp] theorem Expr.typeOf_rename (names : Ident → Ident) (expression : Expr) :
    (expression.rename names).typeOf = expression.typeOf := by
  cases expression <;> rfl

/-- The identity renamed. -/
@[simp] theorem Expr.rename_id (expression : Expr) : expression.rename id = expression := by
  induction expression with
  | dereference _ _ ih => exact congrArg (· ) (by rw [Expr.rename, ih])
  | addressOf _ _ ih => rw [Expr.rename, ih]
  | unary _ _ _ ih => rw [Expr.rename, ih]
  | binary _ _ _ _ ihl ihr => rw [Expr.rename, ihl, ihr]
  | cast _ _ ih => rw [Expr.rename, ih]
  | field _ _ _ ih => rw [Expr.rename, ih]
  | _ => rfl

mutual

/-- `statement` with every expression renamed by `Expr.rename names`; labels, temporaries and
external functions are unchanged. -/
def Statement.rename (names : Ident → Ident) : Statement → Statement
  | .skip => .skip
  | .assign left right => .assign (left.rename names) (right.rename names)
  | .setTemp name value => .setTemp name (value.rename names)
  | .call result function arguments =>
      .call result (function.rename names) (arguments.map (Expr.rename names))
  | .builtin result function typeArguments arguments =>
      .builtin result function typeArguments (arguments.map (Expr.rename names))
  | .sequence first second => .sequence (first.rename names) (second.rename names)
  | .ifThenElse condition thenBranch elseBranch =>
      .ifThenElse (condition.rename names) (thenBranch.rename names) (elseBranch.rename names)
  | .loop body increment => .loop (body.rename names) (increment.rename names)
  | .break => .break
  | .continue => .continue
  | .return value => .return (value.map (Expr.rename names))
  | .switch discriminant cases => .switch (discriminant.rename names) (cases.rename names)
  | .label name body => .label name (body.rename names)
  | .goto name => .goto name

/-- `Statement.rename` for the alternatives of a `switch`. -/
def LabeledStatements.rename (names : Ident → Ident) : LabeledStatements → LabeledStatements
  | .nil => .nil
  | .cons value body tail => .cons value (body.rename names) (tail.rename names)

end

mutual

/-- The identity renamed. -/
theorem Statement.rename_id : (statement : Statement) → statement.rename id = statement
  | .skip => rfl
  | .assign _ _ => by simp [Statement.rename]
  | .setTemp _ _ => by simp [Statement.rename]
  | .call _ _ arguments => by
      simp only [Statement.rename, Expr.rename_id]
      rw [show (Expr.rename id) = fun expression => expression from
        funext Expr.rename_id, List.map_id']
  | .builtin _ _ _ arguments => by
      simp only [Statement.rename]
      rw [show (Expr.rename id) = fun expression => expression from
        funext Expr.rename_id, List.map_id']
  | .sequence first second => by
      rw [Statement.rename, Statement.rename_id first, Statement.rename_id second]
  | .ifThenElse _ thenBranch elseBranch => by
      rw [Statement.rename, Statement.rename_id thenBranch, Statement.rename_id elseBranch,
        Expr.rename_id]
  | .loop body increment => by
      rw [Statement.rename, Statement.rename_id body, Statement.rename_id increment]
  | .break => rfl
  | .continue => rfl
  | .return value => by
      cases value <;> simp [Statement.rename]
  | .switch _ cases => by
      rw [Statement.rename, LabeledStatements.rename_id cases, Expr.rename_id]
  | .label _ body => by rw [Statement.rename, Statement.rename_id body]
  | .goto _ => rfl

/-- The identity renamed. -/
theorem LabeledStatements.rename_id :
    (statements : LabeledStatements) → statements.rename id = statements
  | .nil => rfl
  | .cons _ body tail => by
      rw [LabeledStatements.rename, Statement.rename_id body, LabeledStatements.rename_id tail]

end

/-- `function` with its body renamed by `Statement.rename names`; its parameters, local
variables and temporaries are unchanged. -/
def Function.rename (names : Ident → Ident) (function : Function) : Function :=
  { function with body := function.body.rename names }

/-- The identity renamed. -/
@[simp] theorem Function.rename_id (function : Function) : function.rename id = function := by
  cases function
  simp [Function.rename, Statement.rename_id]

/-- `Function.rename` on internal functions; external functions are unchanged. -/
def Fundef.rename (names : Ident → Ident) : Fundef → Fundef
  | .internal function => .internal (function.rename names)
  | function@(.external ..) => function

/-- The identity renamed. -/
@[simp] theorem Fundef.rename_id (function : Fundef) : function.rename id = function := by
  cases function <;> simp [Fundef.rename]

/-- An initializer with the global it points to renamed by `names`. -/
def InitData.rename (names : Ident → Ident) : InitData → InitData
  | .addressOf name offset => .addressOf (names name) offset
  | data => data

/-- A global definition with its function renamed by `Fundef.rename names` and the initializers
of its variable by `InitData.rename names`. -/
def GlobDef.rename (names : Ident → Ident) : GlobDef → GlobDef
  | .function definition => .function (definition.rename names)
  | .variable definition =>
      .variable
        { definition with initializers := definition.initializers.map (InitData.rename names) }

/-- `input` with each definition named `names identifier` in place of `identifier` and renamed
by `GlobDef.rename names`, its public names and its main function renamed, and its composite
types unchanged. -/
def ProgramInput.rename (names : Ident → Ident) (input : ProgramInput) : ProgramInput where
  compositeTypes := input.compositeTypes
  definitions := input.definitions.map fun entry => (names entry.1, entry.2.rename names)
  publicNames := input.publicNames.map names
  main := names input.main

/-- A function whose parameters and local variables `names` fixes. -/
def Function.FixesLocals (names : Ident → Ident) (function : Function) : Prop :=
  ∀ local_ ∈ function.parameters ++ function.variables, names local_.1 = local_.1

/-- The identifier renaming that exchanges `left` and `right` and fixes every other
identifier. -/
def Ident.swap (left right identifier : Ident) : Ident :=
  if identifier = left then right else if identifier = right then left else identifier

/-- `Ident.swap left right` is its own inverse. -/
theorem Ident.swap_swap (left right identifier : Ident) :
    Ident.swap left right (Ident.swap left right identifier) = identifier := by
  unfold Ident.swap
  by_cases isLeft : identifier = left
  · subst isLeft
    by_cases same : right = identifier <;> simp [same]
  · by_cases isRight : identifier = right
    · subst isRight
      simp [isLeft]
    · simp [isLeft, isRight]

/-- `Ident.swap left right` is injective. -/
theorem Ident.swap_injective {left right first second : Ident}
    (equal : Ident.swap left right first = Ident.swap left right second) : first = second := by
  rw [← Ident.swap_swap left right first, equal, Ident.swap_swap]

/-- The composition of the exchanges `Ident.swap` of the pairs of `pairs`, the last pair
first. -/
def Ident.swapAll : List (Ident × Ident) → Ident → Ident
  | [] => id
  | (left, right) :: pairs => fun identifier =>
      Ident.swap left right (Ident.swapAll pairs identifier)

/-- `Ident.swapAll pairs` is injective. -/
theorem Ident.swapAll_injective : ∀ (pairs : List (Ident × Ident)) {first second : Ident},
    Ident.swapAll pairs first = Ident.swapAll pairs second → first = second
  | [], _, _, equal => equal
  | (_, _) :: pairs, _, _, equal =>
      Ident.swapAll_injective pairs (Ident.swap_injective equal)

/-- Whether `names` fixes the parameters and local variables of every internal function that
`input` defines (`Function.FixesLocals`, `fixesLocals_of_localsFixed`). -/
def ProgramInput.localsFixed (names : Ident → Ident) (input : ProgramInput) : Bool :=
  input.definitions.all fun entry =>
    match entry.2 with
    | .function (.internal function) =>
        (function.parameters ++ function.variables).all fun local_ =>
          decide (names local_.1 = local_.1)
    | _ => true

/-- When `ProgramInput.localsFixed names input` holds, `names` fixes the parameters and local
variables of every internal function that `input` defines. -/
theorem ProgramInput.fixesLocals_of_localsFixed {names : Ident → Ident} {input : ProgramInput}
    (fixed : input.localsFixed names = true) {identifier : Ident} {function : Function}
    (member : (identifier, .function (.internal function)) ∈ input.definitions) :
    function.FixesLocals names := by
  intro local_ localMember
  have entryFixed := List.all_eq_true.mp fixed _ member
  simp only at entryFixed
  exact of_decide_eq_true (List.all_eq_true.mp entryFixed local_ localMember)

end LeanCodegen.CompCert.V318.Clight

namespace LeanCodegen.CompCert.V318.ClightSemantics

open LeanCodegen.CompCert.V318

/-- The global environment and the external calls of a Clight model, the fields of the model
that `Model.withGlobals` replaces. -/
structure Model.Globals (model : Model) where
  /-- The block of each global symbol. -/
  findSymbol : Clight.Ident → Option model.Block
  /-- The global variable at each block. -/
  findVariableInfo : model.Block → Option (Clight.GlobVar Clight.CType)
  /-- The function that each value points to. -/
  findFunction : model.Value → Option Clight.Fundef
  /-- The function at each block. -/
  findFunctionPointer : model.Block → Option Clight.Fundef
  /-- The external calls. -/
  externalCall :
    Clight.ExternalFunction → List model.Value → model.Memory →
      model.Trace → model.Value → model.Memory → Prop

/-- `model` with the global environment and the external calls of `globals`. -/
def Model.withGlobals (model : Model) (globals : model.Globals) : Model :=
  { model with
    findSymbol := globals.findSymbol
    findVariableInfo := globals.findVariableInfo
    findFunction := globals.findFunction
    findFunctionPointer := globals.findFunctionPointer
    externalCall := globals.externalCall }

variable {model : Model} {globals : model.Globals}

/-- A continuation of `model` as a continuation of `model.withGlobals globals`. -/
def Continuation.withGlobals (globals : model.Globals) :
    Continuation model → Continuation (model.withGlobals globals)
  | .stop => .stop
  | .sequence next continuation => .sequence next (continuation.withGlobals globals)
  | .loopBody body increment continuation =>
      .loopBody body increment (continuation.withGlobals globals)
  | .loopIncrement body increment continuation =>
      .loopIncrement body increment (continuation.withGlobals globals)
  | .switch continuation => .switch (continuation.withGlobals globals)
  | .call result function locals temps continuation =>
      .call result function locals temps (continuation.withGlobals globals)

/-- A state of `model` as a state of `model.withGlobals globals`. -/
def State.withGlobals (globals : model.Globals) :
    State model → State (model.withGlobals globals)
  | .executing function statement continuation locals temps memory =>
      .executing function statement (continuation.withGlobals globals) locals temps
        memory
  | .calling function arguments continuation memory =>
      .calling function arguments (continuation.withGlobals globals) memory
  | .returning value continuation memory =>
      .returning value (continuation.withGlobals globals) memory

/-- A continuation of `model.withGlobals globals` as a continuation of `model`, which
`Continuation.withGlobals` maps back to it (`Continuation.withGlobals_restrict`). -/
def Continuation.restrict (globals : model.Globals) :
    Continuation (model.withGlobals globals) → Continuation model
  | .stop => .stop
  | .sequence next continuation => .sequence next (continuation.restrict globals)
  | .loopBody body increment continuation =>
      .loopBody body increment (continuation.restrict globals)
  | .loopIncrement body increment continuation =>
      .loopIncrement body increment (continuation.restrict globals)
  | .switch continuation => .switch (continuation.restrict globals)
  | .call result function locals temps continuation =>
      .call result function locals temps (continuation.restrict globals)

/-- `Continuation.withGlobals` maps the restriction of a continuation back to it. -/
theorem Continuation.withGlobals_restrict
    (continuation : Continuation (model.withGlobals globals)) :
    (continuation.restrict globals).withGlobals globals = continuation := by
  induction continuation with
  | stop => rfl
  | sequence _ _ ih => exact congrArg _ ih
  | loopBody _ _ _ ih => exact congrArg _ ih
  | loopIncrement _ _ _ ih => exact congrArg _ ih
  | switch _ ih => exact congrArg _ ih
  | call _ _ _ _ _ ih => exact congrArg _ ih

/-- Renaming keeps the type of a function. -/
@[simp] theorem fundefType_rename (names : Clight.Ident → Clight.Ident)
    (function : Clight.Fundef) : fundefType (function.rename names) = fundefType function := by
  cases function <;> rfl

/-- Renaming commutes with the statement of the alternatives of a `switch`. -/
theorem sequenceOfLabeledStatements_rename (names : Clight.Ident → Clight.Ident) :
    (statements : Clight.LabeledStatements) →
      sequenceOfLabeledStatements (statements.rename names) =
        (sequenceOfLabeledStatements statements).rename names
  | .nil => rfl
  | .cons _ _ tail => by
      rw [Clight.LabeledStatements.rename, sequenceOfLabeledStatements,
        sequenceOfLabeledStatements, Clight.Statement.rename,
        sequenceOfLabeledStatements_rename names tail]

/-- Renaming commutes with the default alternative of a `switch`. -/
theorem selectSwitchDefault_rename (names : Clight.Ident → Clight.Ident) :
    (statements : Clight.LabeledStatements) →
      selectSwitchDefault (statements.rename names) =
        (selectSwitchDefault statements).rename names
  | .nil => rfl
  | .cons none _ _ => rfl
  | .cons (some _) _ tail => by
      rw [Clight.LabeledStatements.rename, selectSwitchDefault, selectSwitchDefault,
        selectSwitchDefault_rename names tail]

/-- Renaming commutes with the case alternative of a `switch`. -/
theorem selectSwitchCase_rename (names : Clight.Ident → Clight.Ident) (value : Int) :
    (statements : Clight.LabeledStatements) →
      selectSwitchCase value (statements.rename names) =
        (selectSwitchCase value statements).map (Clight.LabeledStatements.rename names)
  | .nil => rfl
  | .cons none _ tail => by
      rw [Clight.LabeledStatements.rename, selectSwitchCase, selectSwitchCase,
        selectSwitchCase_rename names value tail]
  | .cons (some candidate) _ tail => by
      rw [Clight.LabeledStatements.rename, selectSwitchCase, selectSwitchCase]
      by_cases same : candidate = value
      · simp only [same, ↓reduceIte, Option.map_some, Clight.LabeledStatements.rename]
      · simp only [same, ↓reduceIte]
        exact selectSwitchCase_rename names value tail

/-- Renaming commutes with the selected alternatives of a `switch`. -/
theorem selectSwitch_rename (names : Clight.Ident → Clight.Ident) (value : Int)
    (statements : Clight.LabeledStatements) :
    selectSwitch value (statements.rename names) =
      (selectSwitch value statements).rename names := by
  unfold selectSwitch
  rw [selectSwitchCase_rename]
  cases selectSwitchCase value statements with
  | none => exact selectSwitchDefault_rename names statements
  | some _ => rfl

/-- A continuation of `model` as one of `model.withGlobals globals`, with its statements and the
functions of its call frames renamed by `names`. -/
def Continuation.rename (globals : model.Globals) (names : Clight.Ident → Clight.Ident) :
    Continuation model → Continuation (model.withGlobals globals)
  | .stop => .stop
  | .sequence next continuation =>
      .sequence (next.rename names) (continuation.rename globals names)
  | .loopBody body increment continuation =>
      .loopBody (body.rename names) (increment.rename names) (continuation.rename globals names)
  | .loopIncrement body increment continuation =>
      .loopIncrement (body.rename names) (increment.rename names)
        (continuation.rename globals names)
  | .switch continuation => .switch (continuation.rename globals names)
  | .call result function locals temps continuation =>
      .call result (function.rename names) locals temps (continuation.rename globals names)

/-- A state of `model` as one of `model.withGlobals globals`, with its statement, its functions
and its continuation renamed by `names`; values, memories and environments are unchanged. -/
def State.rename (globals : model.Globals) (names : Clight.Ident → Clight.Ident) :
    State model → State (model.withGlobals globals)
  | .executing function statement continuation locals temps memory =>
      .executing (function.rename names) (statement.rename names)
        (continuation.rename globals names) locals temps memory
  | .calling function arguments continuation memory =>
      .calling (function.rename names) arguments (continuation.rename globals names) memory
  | .returning value continuation memory =>
      .returning value (continuation.rename globals names) memory

/-- The identity renamed is `Continuation.withGlobals`. -/
theorem Continuation.rename_id (continuation : Continuation model) :
    continuation.rename globals id = continuation.withGlobals globals := by
  induction continuation with
  | stop => rfl
  | sequence _ _ ih =>
      simp only [Continuation.rename, Continuation.withGlobals, ih, Clight.Statement.rename_id]
  | loopBody _ _ _ ih =>
      simp only [Continuation.rename, Continuation.withGlobals, ih, Clight.Statement.rename_id]
  | loopIncrement _ _ _ ih =>
      simp only [Continuation.rename, Continuation.withGlobals, ih, Clight.Statement.rename_id]
  | switch _ ih => simp only [Continuation.rename, Continuation.withGlobals, ih]
  | call _ _ _ _ _ ih =>
      simp only [Continuation.rename, Continuation.withGlobals, ih, Clight.Function.rename_id]

/-- The identity renamed is `State.withGlobals`. -/
theorem State.rename_id (state : State model) :
    state.rename globals id = state.withGlobals globals := by
  cases state <;>
    simp only [State.rename, State.withGlobals, Continuation.rename_id,
      Clight.Statement.rename_id, Clight.Function.rename_id, Clight.Fundef.rename_id]

/-- Taking the call continuation commutes with `Continuation.rename`. -/
theorem Continuation.callContinuation_rename (names : Clight.Ident → Clight.Ident)
    (continuation : Continuation model) :
    (continuation.rename globals names).callContinuation =
      continuation.callContinuation.rename globals names := by
  induction continuation with
  | stop => rfl
  | sequence _ _ ih => exact ih
  | loopBody _ _ _ ih => exact ih
  | loopIncrement _ _ _ ih => exact ih
  | switch _ ih => exact ih
  | call => rfl

/-- A call continuation stays one. -/
theorem Continuation.IsCall.rename {names : Clight.Ident → Clight.Ident}
    {continuation : Continuation model}
    (call : continuation.IsCall) : (continuation.rename globals names).IsCall := by
  cases continuation <;> first | exact trivial | exact call.elim

/-- The result of a label search as one of `model.withGlobals globals`, renamed by `names`. -/
def foundRename (globals : model.Globals) (names : Clight.Ident → Clight.Ident) :
    Option (Clight.Statement × Continuation model) →
      Option (Clight.Statement × Continuation (model.withGlobals globals)) :=
  Option.map fun found => (found.1.rename names, found.2.rename globals names)

mutual

/-- A label search in a renamed statement finds the renamed statement, under the renamed
continuation. -/
theorem findLabel_rename (names : Clight.Ident → Clight.Ident) (label : Clight.Ident) :
    (statement : Clight.Statement) → (continuation : Continuation model) →
      findLabel label (statement.rename names) (continuation.rename globals names) =
        foundRename globals names (findLabel label statement continuation)
  | .sequence first second, continuation => by
      rw [Clight.Statement.rename, findLabel, findLabel]
      rw [show Continuation.sequence (second.rename names) (continuation.rename globals names) =
          (Continuation.sequence second continuation).rename globals names from rfl,
        findLabel_rename names label first, findLabel_rename names label second]
      cases findLabel label first (Continuation.sequence second continuation) <;> rfl
  | .ifThenElse _ thenBranch elseBranch, continuation => by
      rw [Clight.Statement.rename, findLabel, findLabel, findLabel_rename names label thenBranch,
        findLabel_rename names label elseBranch]
      cases findLabel label thenBranch continuation <;> rfl
  | .loop body increment, continuation => by
      rw [Clight.Statement.rename, findLabel, findLabel]
      rw [show Continuation.loopBody (body.rename names) (increment.rename names)
            (continuation.rename globals names) =
          (Continuation.loopBody body increment continuation).rename globals names from rfl,
        show Continuation.loopIncrement (body.rename names) (increment.rename names)
            (continuation.rename globals names) =
          (Continuation.loopIncrement body increment continuation).rename globals names
          from rfl,
        findLabel_rename names label body, findLabel_rename names label increment]
      cases findLabel label body (Continuation.loopBody body increment continuation) <;> rfl
  | .switch _ statements, continuation => by
      rw [Clight.Statement.rename, findLabel, findLabel]
      rw [show Continuation.switch (continuation.rename globals names) =
          (Continuation.switch continuation).rename globals names from rfl]
      exact findLabelInLabeled_rename names label statements _
  | .label candidate body, continuation => by
      rw [Clight.Statement.rename, findLabel, findLabel]
      by_cases same : candidate = label
      · simp only [same, ↓reduceIte]
        rfl
      · simp only [same, ↓reduceIte]
        exact findLabel_rename names label body continuation
  | .skip, _ => rfl
  | .assign _ _, _ => rfl
  | .setTemp _ _, _ => rfl
  | .call _ _ _, _ => rfl
  | .builtin _ _ _ _, _ => rfl
  | .break, _ => rfl
  | .continue, _ => rfl
  | .return _, _ => rfl
  | .goto _, _ => rfl

/-- `findLabel_rename` for the alternatives of a `switch`. -/
theorem findLabelInLabeled_rename (names : Clight.Ident → Clight.Ident) (label : Clight.Ident) :
    (statements : Clight.LabeledStatements) → (continuation : Continuation model) →
      findLabelInLabeled label (statements.rename names) (continuation.rename globals names) =
        foundRename globals names (findLabelInLabeled label statements continuation)
  | .nil, _ => rfl
  | .cons _ statement tail, continuation => by
      rw [Clight.LabeledStatements.rename, findLabelInLabeled, findLabelInLabeled]
      rw [show Continuation.sequence (sequenceOfLabeledStatements (tail.rename names))
            (continuation.rename globals names) =
          (Continuation.sequence (sequenceOfLabeledStatements tail)
            continuation).rename globals names by
          rw [Continuation.rename, sequenceOfLabeledStatements_rename],
        findLabel_rename names label statement,
        findLabelInLabeled_rename names label tail]
      cases findLabel label statement
        (Continuation.sequence (sequenceOfLabeledStatements tail) continuation) <;> rfl

end

/-- `names` maps no identifier into or out of the variables of `locals`: each identifier and its
image have the same binding. -/
def LocalEnvironment.Fixes (names : Clight.Ident → Clight.Ident)
    (locals : LocalEnvironment model) : Prop :=
  ∀ identifier, locals (names identifier) = locals identifier

/-- `LocalEnvironment.Fixes` for the local environment of every call frame of a continuation. -/
def Continuation.Fixes (names : Clight.Ident → Clight.Ident) : Continuation model → Prop
  | .stop => True
  | .sequence _ continuation => continuation.Fixes names
  | .loopBody _ _ continuation => continuation.Fixes names
  | .loopIncrement _ _ continuation => continuation.Fixes names
  | .switch continuation => continuation.Fixes names
  | .call _ _ locals _ continuation => locals.Fixes names ∧ continuation.Fixes names

/-- The call continuation of a continuation whose frames `names` fixes. -/
theorem Continuation.Fixes.callContinuation {names : Clight.Ident → Clight.Ident} :
    {continuation : Continuation model} → continuation.Fixes names →
      continuation.callContinuation.Fixes names
  | .stop, fixes => fixes
  | .sequence _ continuation, fixes =>
      Continuation.Fixes.callContinuation (continuation := continuation) fixes
  | .loopBody _ _ continuation, fixes =>
      Continuation.Fixes.callContinuation (continuation := continuation) fixes
  | .loopIncrement _ _ continuation, fixes =>
      Continuation.Fixes.callContinuation (continuation := continuation) fixes
  | .switch continuation, fixes =>
      Continuation.Fixes.callContinuation (continuation := continuation) fixes
  | .call .., fixes => fixes

mutual

/-- A label search keeps the call frames of the continuation. -/
theorem findLabel_fixes {names : Clight.Ident → Clight.Ident} (label : Clight.Ident) :
    (statement : Clight.Statement) → {continuation : Continuation model} →
      continuation.Fixes names → ∀ {found : Clight.Statement × Continuation model},
        findLabel label statement continuation = some found → found.2.Fixes names
  | .sequence first second, continuation, fixes, found, search => by
      rw [findLabel] at search
      cases first_search : findLabel label first (Continuation.sequence second continuation) with
      | some found' =>
          rw [first_search] at search
          cases search
          exact findLabel_fixes label first (continuation := .sequence second continuation)
            fixes first_search
      | none =>
          rw [first_search] at search
          exact findLabel_fixes label second fixes search
  | .ifThenElse _ thenBranch elseBranch, continuation, fixes, found, search => by
      rw [findLabel] at search
      cases then_search : findLabel label thenBranch continuation with
      | some found' =>
          rw [then_search] at search
          cases search
          exact findLabel_fixes label thenBranch fixes then_search
      | none =>
          rw [then_search] at search
          exact findLabel_fixes label elseBranch fixes search
  | .loop body increment, continuation, fixes, found, search => by
      rw [findLabel] at search
      cases body_search :
          findLabel label body (Continuation.loopBody body increment continuation) with
      | some found' =>
          rw [body_search] at search
          cases search
          exact findLabel_fixes label body (continuation := .loopBody body increment continuation)
            fixes body_search
      | none =>
          rw [body_search] at search
          exact findLabel_fixes label increment
            (continuation := .loopIncrement body increment continuation) fixes search
  | .switch _ statements, continuation, fixes, found, search => by
      rw [findLabel] at search
      exact findLabelInLabeled_fixes label statements (continuation := .switch continuation)
        fixes search
  | .label candidate body, continuation, fixes, found, search => by
      rw [findLabel] at search
      by_cases same : candidate = label
      · simp only [same, ↓reduceIte, Option.some.injEq] at search
        cases search
        exact fixes
      · simp only [same, ↓reduceIte] at search
        exact findLabel_fixes label body fixes search
  | .skip, _, _, _, search => by cases search
  | .assign _ _, _, _, _, search => by cases search
  | .setTemp _ _, _, _, _, search => by cases search
  | .call _ _ _, _, _, _, search => by cases search
  | .builtin _ _ _ _, _, _, _, search => by cases search
  | .break, _, _, _, search => by cases search
  | .continue, _, _, _, search => by cases search
  | .return _, _, _, _, search => by cases search
  | .goto _, _, _, _, search => by cases search

/-- `findLabel_fixes` for the alternatives of a `switch`. -/
theorem findLabelInLabeled_fixes {names : Clight.Ident → Clight.Ident} (label : Clight.Ident) :
    (statements : Clight.LabeledStatements) → {continuation : Continuation model} →
      continuation.Fixes names → ∀ {found : Clight.Statement × Continuation model},
        findLabelInLabeled label statements continuation = some found → found.2.Fixes names
  | .nil, _, _, _, search => by cases search
  | .cons _ statement tail, continuation, fixes, found, search => by
      rw [findLabelInLabeled] at search
      cases statement_search : findLabel label statement
          (Continuation.sequence (sequenceOfLabeledStatements tail) continuation) with
      | some found' =>
          rw [statement_search] at search
          cases search
          exact findLabel_fixes label statement
            (continuation := .sequence (sequenceOfLabeledStatements tail) continuation)
            fixes statement_search
      | none =>
          rw [statement_search] at search
          exact findLabelInLabeled_fixes label tail fixes search

end

mutual

/-- An r-value evaluation of `model` is one of the renamed expression in
`model.withGlobals globals` when each symbol of `model` is at the same block under its new name
in `globals` and `names` fixes the local environment. -/
theorem EvalExpr.rename {names : Clight.Ident → Clight.Ident} (symbols :
      ∀ {identifier block}, model.findSymbol identifier = some block →
        globals.findSymbol (names identifier) = some block) {locals : LocalEnvironment model}
    (fixes : locals.Fixes names) {temps : TempEnvironment model} {memory : model.Memory}
    {expression : Clight.Expr} {value : model.Value} :
    EvalExpr model locals temps memory expression value →
      EvalExpr (model.withGlobals globals) locals temps memory (expression.rename names) value
  | .constInt => .constInt
  | .constFloat => .constFloat
  | .constSingle => .constSingle
  | .constLong => .constLong
  | .temp lookup => .temp lookup
  | .addressOf lvalue => .addressOf (EvalLValue.rename symbols fixes lvalue)
  | .unary operand operation =>
      .unary (EvalExpr.rename symbols fixes operand)
        (by rw [Clight.Expr.typeOf_rename]; exact operation)
  | .binary left right operation =>
      .binary (EvalExpr.rename symbols fixes left) (EvalExpr.rename symbols fixes right)
        (by rw [Clight.Expr.typeOf_rename, Clight.Expr.typeOf_rename]; exact operation)
  | .cast operand cast =>
      .cast (EvalExpr.rename symbols fixes operand)
        (by rw [Clight.Expr.typeOf_rename]; exact cast)
  | .sizeOf => .sizeOf
  | .alignOf => .alignOf
  | .lvalue lvalue dereference =>
      .lvalue (EvalLValue.rename symbols fixes lvalue)
        (by rw [Clight.Expr.typeOf_rename]; exact dereference)

/-- `EvalExpr.rename` for l-values. -/
theorem EvalLValue.rename {names : Clight.Ident → Clight.Ident} (symbols :
      ∀ {identifier block}, model.findSymbol identifier = some block →
        globals.findSymbol (names identifier) = some block) {locals : LocalEnvironment model}
    (fixes : locals.Fixes names) {temps : TempEnvironment model} {memory : model.Memory}
    {expression : Clight.Expr} {block : model.Block} {offset : model.Offset}
    {bitfield : model.Bitfield} :
    EvalLValue model locals temps memory expression block offset bitfield →
      EvalLValue (model.withGlobals globals) locals temps memory (expression.rename names) block
        offset bitfield
  | .local lookup => .local ((fixes _).trans lookup)
  | .global absent symbol => .global ((fixes _).trans absent) (symbols symbol)
  | .dereference pointer => .dereference (EvalExpr.rename symbols fixes pointer)
  | .structField pointer type field =>
      .structField (EvalExpr.rename symbols fixes pointer)
        (by rw [Clight.Expr.typeOf_rename]; exact type) field
  | .unionField pointer type field =>
      .unionField (EvalExpr.rename symbols fixes pointer)
        (by rw [Clight.Expr.typeOf_rename]; exact type) field

end

/-- `EvalExpr.rename` for argument lists. -/
theorem EvalExprList.rename {names : Clight.Ident → Clight.Ident} (symbols :
      ∀ {identifier block}, model.findSymbol identifier = some block →
        globals.findSymbol (names identifier) = some block) {locals : LocalEnvironment model}
    (fixes : locals.Fixes names) {temps : TempEnvironment model} {memory : model.Memory}
    {expressions : List Clight.Expr} {types : List Clight.CType} {values : List model.Value}
    (evaluation : EvalExprList model locals temps memory expressions types values) :
    EvalExprList (model.withGlobals globals) locals temps memory
      (expressions.map (Clight.Expr.rename names)) types values := by
  induction evaluation with
  | nil => exact .nil
  | cons head cast _ ih =>
      exact .cons (head.rename symbols fixes) (by rw [Clight.Expr.typeOf_rename]; exact cast) ih

/--
The hypotheses under which every Clight step of `model` is a step of `model.withGlobals globals`
with its statements and functions renamed by `names` (`Step.rename`): the symbols and functions
of `globals` are those of `model` under their new names, and the entry of each function that
`model` can call is that of `model` and binds no local that `names` moves.
-/
structure Model.Renaming (model : Model) (globals : model.Globals)
    (functionEntry : FunctionEntry model)
    (functionEntry' : FunctionEntry (model.withGlobals globals)) where
  /-- The new name of each identifier. -/
  names : Clight.Ident → Clight.Ident
  /-- The functions whose entries `entry` and `entryFixes` describe. -/
  Renamable : Clight.Function → Prop
  /-- Each symbol of `model` is at the same block under its new name in `globals`. -/
  symbols : ∀ {identifier block}, model.findSymbol identifier = some block →
    globals.findSymbol (names identifier) = some block
  /-- Each function of `model` is, renamed, the function of `globals` at the same value. -/
  functions : ∀ {value function}, model.findFunction value = some function →
    globals.findFunction value = some (function.rename names)
  /-- Each internal function of `model` is renamable. -/
  renamable : ∀ {value function}, model.findFunction value = some (.internal function) →
    Renamable function
  /-- The external calls of `globals` contain those of `model`. -/
  includes : ∀ {external arguments memory trace result memory'},
    model.externalCall external arguments memory trace result memory' →
      globals.externalCall external arguments memory trace result memory'
  /-- The entry of a renamable function is that of the renamed function. -/
  entry : ∀ {function arguments memory locals temps memory'}, Renamable function →
    functionEntry function arguments memory locals temps memory' →
      functionEntry' (function.rename names) arguments memory locals temps memory'
  /-- The entry of a renamable function binds no local that `names` moves. -/
  entryFixes : ∀ {function arguments memory locals temps memory'}, Renamable function →
    functionEntry function arguments memory locals temps memory' → locals.Fixes names

/-- The invariant of `Step.rename`: `names` fixes the local environments of the state and of its
call frames, and a called internal function satisfies `renamable`. -/
def State.Fixes (names : Clight.Ident → Clight.Ident) (renamable : Clight.Function → Prop) :
    State model → Prop
  | .executing _ _ continuation locals _ _ => locals.Fixes names ∧ continuation.Fixes names
  | .calling function _ continuation _ =>
      (∀ internal, function = .internal internal → renamable internal) ∧
        continuation.Fixes names
  | .returning _ continuation _ => continuation.Fixes names

/--
The lists of step traces `traces` and `traces'` of two runs record the same events: they are
equal once the empty traces (`Model.emptyTrace`, CompCert's `E0`) of each are removed. A run that
keeps the trace of each step of another and adds or drops steps with the empty trace has its
events (`Steps.resolve`), and for every trace algebra of the model whose identity is the empty
trace the two lists have the same concatenation, the trace of CompCert's `star`
(`Model.EventsEq.concat_eq`).
-/
inductive Model.EventsEq (model : Model) : List model.Trace → List model.Trace → Prop
  /-- Two empty lists. -/
  | nil : model.EventsEq [] []
  /-- The same trace in front of two lists with the same events. -/
  | cons (trace : model.Trace) {traces traces' : List model.Trace} :
      model.EventsEq traces traces' → model.EventsEq (trace :: traces) (trace :: traces')
  /-- An empty trace in front of the first list. -/
  | emptyLeft {traces traces' : List model.Trace} :
      model.EventsEq traces traces' → model.EventsEq (model.emptyTrace :: traces) traces'
  /-- An empty trace in front of the second list. -/
  | emptyRight {traces traces' : List model.Trace} :
      model.EventsEq traces traces' → model.EventsEq traces (model.emptyTrace :: traces')

/-- Every list of step traces has its own events. -/
theorem Model.EventsEq.refl (traces : List model.Trace) : model.EventsEq traces traces := by
  induction traces with
  | nil => exact .nil
  | cons trace _ ih => exact .cons trace ih

/-- Lists with the same events, concatenated, have the same events. -/
theorem Model.EventsEq.append {first first' second second' : List model.Trace}
    (head : model.EventsEq first first') (tail : model.EventsEq second second') :
    model.EventsEq (first ++ second) (first' ++ second') := by
  induction head with
  | nil => simpa only [List.nil_append] using tail
  | cons trace _ ih => simpa only [List.cons_append] using Model.EventsEq.cons trace ih
  | emptyLeft _ ih => simpa only [List.cons_append] using Model.EventsEq.emptyLeft ih
  | emptyRight _ ih => simpa only [List.cons_append] using Model.EventsEq.emptyRight ih

/-- Two lists of empty traces have the same events. -/
theorem Model.EventsEq.of_silent {traces traces' : List model.Trace}
    (silent : ∀ trace ∈ traces, trace = model.emptyTrace)
    (silent' : ∀ trace ∈ traces', trace = model.emptyTrace) : model.EventsEq traces traces' := by
  induction traces with
  | nil =>
      induction traces' with
      | nil => exact .nil
      | cons trace _ ih =>
          rw [silent' trace (by simp)]
          exact .emptyRight (ih fun other member => silent' other (List.mem_cons_of_mem _ member))
  | cons trace _ ih =>
      rw [silent trace (by simp)]
      exact .emptyLeft (ih fun other member => silent other (List.mem_cons_of_mem _ member))

/-- Lists with the same events have the same concatenation in every trace algebra of the model
whose identity is the empty trace (`BackendBridge.ClightTraceAlgebra`), the trace that CompCert's
`star` gives a run. -/
theorem Model.EventsEq.concat_eq (algebra : BackendBridge.ClightTraceAlgebra model)
    {traces traces' : List model.Trace} (same : model.EventsEq traces traces') :
    algebra.concat traces = algebra.concat traces' := by
  induction same with
  | nil => rfl
  | cons trace _ ih => simp only [BackendBridge.TraceAlgebra.concat, ih]
  | emptyLeft _ ih =>
      simp only [BackendBridge.TraceAlgebra.concat, ← algebra.empty_eq, algebra.empty_append, ih]
  | emptyRight _ ih =>
      simp only [BackendBridge.TraceAlgebra.concat, ← algebra.empty_eq, algebra.empty_append, ih]

/--
The hypotheses under which every Clight run of `model` is one of `model.withGlobals globals` with
its statements and functions renamed by `names` and the function of each calling state replaced
by its resolution `resolve` (`Steps.resolve`): those of `Model.Renaming`, with the function of
`globals` at the value of each function of `model` its resolution. The resolution of an internal
function is the function renamed; that of an external function is the external function or an
internal function, as a link of two programs defines a function that one of them declares
external (CompCert's `link_prog`). Each external call of `model` to an external function that
`resolve` makes internal is a run of the internal function in `model.withGlobals globals`, from its
call to the return of the result of the external call in its final memory, at every call
continuation, with the events of the call (`realizes`): one step of the run has the trace of the
external call and every other step the empty trace (`Model.EventsEq [trace] traces`). The model's
trace type has no concatenation, so a run that spreads the events of one external call over
several steps is not a replacement that `realizes` admits; a run without events replaces a call
with the empty trace (`Model.EventsEq.of_silent`). `Model.Renaming.toResolution` is the resolution
that renames internal functions and keeps external functions.
-/
structure Model.Resolution (model : Model) (globals : model.Globals)
    (functionEntry : FunctionEntry model)
    (functionEntry' : FunctionEntry (model.withGlobals globals)) where
  /-- The new name of each identifier. -/
  names : Clight.Ident → Clight.Ident
  /-- The functions whose entries `entry` and `entryFixes` describe. -/
  Renamable : Clight.Function → Prop
  /-- Each symbol of `model` is at the same block under its new name in `globals`. -/
  symbols : ∀ {identifier block}, model.findSymbol identifier = some block →
    globals.findSymbol (names identifier) = some block
  /-- The function of `globals` that each function of `model` runs as. -/
  resolve : Clight.Fundef → Clight.Fundef
  /-- Each function of `model` is, resolved, the function of `globals` at the same value. -/
  functions : ∀ {value function}, model.findFunction value = some function →
    globals.findFunction value = some (resolve function)
  /-- The resolution of an internal function is the function renamed. -/
  resolve_internal : ∀ function, resolve (.internal function) = .internal (function.rename names)
  /-- The resolution of an external function is the external function or an internal
  function. -/
  resolve_external : ∀ external argumentTypes resultType convention,
    resolve (.external external argumentTypes resultType convention) =
        .external external argumentTypes resultType convention ∨
      ∃ function,
        resolve (.external external argumentTypes resultType convention) = .internal function
  /-- The resolution of a function has its type. -/
  resolve_type : ∀ function, fundefType (resolve function) = fundefType function
  /-- Each internal function of `model` is renamable. -/
  renamable : ∀ {value function}, model.findFunction value = some (.internal function) →
    Renamable function
  /-- The external calls of `globals` contain those of `model`. -/
  includes : ∀ {external arguments memory trace result memory'},
    model.externalCall external arguments memory trace result memory' →
      globals.externalCall external arguments memory trace result memory'
  /-- An external call of `model` to an external function whose resolution is an internal
  function is a run of the internal function, at every call continuation, from its call to the
  return of the result of the external call in its final memory, whose step traces are the trace
  of the external call and empty traces. -/
  realizes : ∀ {external argumentTypes resultType convention function arguments memory trace result
      memory'},
    resolve (.external external argumentTypes resultType convention) = .internal function →
    model.externalCall external arguments memory trace result memory' →
    ∀ {continuation : Continuation (model.withGlobals globals)}, continuation.IsCall →
      ∃ traces, Steps (model.withGlobals globals) functionEntry'
        (.calling (.internal function) arguments continuation memory) traces
        (.returning result continuation memory') ∧ model.EventsEq [trace] traces
  /-- The entry of a renamable function is that of the renamed function. -/
  entry : ∀ {function arguments memory locals temps memory'}, Renamable function →
    functionEntry function arguments memory locals temps memory' →
      functionEntry' (function.rename names) arguments memory locals temps memory'
  /-- The entry of a renamable function binds no local that `names` moves. -/
  entryFixes : ∀ {function arguments memory locals temps memory'}, Renamable function →
    functionEntry function arguments memory locals temps memory' → locals.Fixes names

/-- The renaming as the resolution that renames internal functions and keeps external
functions (`Clight.Fundef.rename`). -/
def Model.Renaming.toResolution {functionEntry : FunctionEntry model}
    {functionEntry' : FunctionEntry (model.withGlobals globals)}
    (renamed : model.Renaming globals functionEntry functionEntry') :
    model.Resolution globals functionEntry functionEntry' where
  names := renamed.names
  Renamable := renamed.Renamable
  symbols := renamed.symbols
  resolve := Clight.Fundef.rename renamed.names
  functions found := renamed.functions found
  resolve_internal _ := rfl
  resolve_external _ _ _ _ := .inl rfl
  resolve_type := fundefType_rename renamed.names
  renamable found := renamed.renamable found
  includes call := renamed.includes call
  realizes resolved := nomatch resolved
  entry renamable entered := renamed.entry renamable entered
  entryFixes renamable entered := renamed.entryFixes renamable entered

/-- `State.rename` with the function of a calling state replaced by `resolve` of it: the state
of `model.withGlobals globals` that a state of `model` runs as under a resolution
(`Model.Resolution`). -/
def State.resolve (globals : model.Globals) (names : Clight.Ident → Clight.Ident)
    (resolve : Clight.Fundef → Clight.Fundef) : State model → State (model.withGlobals globals)
  | .executing function statement continuation locals temps memory =>
      .executing (function.rename names) (statement.rename names)
        (continuation.rename globals names) locals temps memory
  | .calling function arguments continuation memory =>
      .calling (resolve function) arguments (continuation.rename globals names) memory
  | .returning value continuation memory =>
      .returning value (continuation.rename globals names) memory

/-- The states of the resolution of a renaming are the renamed states. -/
theorem Model.Renaming.resolve_eq {functionEntry : FunctionEntry model}
    {functionEntry' : FunctionEntry (model.withGlobals globals)}
    (renamed : model.Renaming globals functionEntry functionEntry') (state : State model) :
    state.resolve globals renamed.toResolution.names renamed.toResolution.resolve =
      state.rename globals renamed.names := by
  cases state <;> rfl

/-- A state is not the call of an external function whose resolution by `resolve` is not the
external function. -/
def State.Unresolved (resolve : Clight.Fundef → Clight.Fundef) : State model → Prop
  | .calling (.external external argumentTypes resultType convention) _ _ _ =>
      resolve (.external external argumentTypes resultType convention) =
        .external external argumentTypes resultType convention
  | _ => True

/-- The resolution of a renaming leaves every state unresolved. -/
theorem Model.Renaming.unresolved {functionEntry : FunctionEntry model}
    {functionEntry' : FunctionEntry (model.withGlobals globals)}
    (renamed : model.Renaming globals functionEntry functionEntry') (state : State model) :
    state.Unresolved renamed.toResolution.resolve := by
  cases state with
  | calling function => cases function <;> first | rfl | trivial
  | _ => trivial

/-- The continuation of a calling state is a call continuation. -/
def State.CallingIsCall : State model → Prop
  | .calling _ _ continuation _ => continuation.IsCall
  | _ => True

/-- The target of a Clight step satisfies `State.CallingIsCall`. -/
theorem Step.callingIsCall {functionEntry : FunctionEntry model} {source target : State model}
    {trace : model.Trace} (step : Step model functionEntry source trace target) :
    target.CallingIsCall := by
  cases step <;> trivial

/--
Every Clight step of `model` from a state satisfying `State.Fixes` that is not the call of an
external function made internal by the resolution (`State.Unresolved`) is a step of
`model.withGlobals globals` between the states resolved by `resolved` (`State.resolve`), and its
target satisfies `State.Fixes`.
-/
theorem Step.resolve {functionEntry : FunctionEntry model}
    {functionEntry' : FunctionEntry (model.withGlobals globals)}
    (resolved : model.Resolution globals functionEntry functionEntry')
    {source target : State model} {trace : model.Trace}
    (fixes : source.Fixes resolved.names resolved.Renamable)
    (kept : source.Unresolved resolved.resolve)
    (step : Step model functionEntry source trace target) :
    Step (model.withGlobals globals) functionEntry'
        (source.resolve globals resolved.names resolved.resolve) trace
        (target.resolve globals resolved.names resolved.resolve) ∧
      target.Fixes resolved.names resolved.Renamable := by
  have symbols := @resolved.symbols
  cases step with
  | assign hlvalue hrvalue hcast hassign =>
      exact ⟨.assign (hlvalue.rename symbols fixes.1) (hrvalue.rename symbols fixes.1)
        (by rw [Clight.Expr.typeOf_rename, Clight.Expr.typeOf_rename]; exact hcast)
        (by rw [Clight.Expr.typeOf_rename]; exact hassign), fixes⟩
  | setTemp heval => exact ⟨.setTemp (heval.rename symbols fixes.1), fixes⟩
  | call hclassify hfunction harguments hfind htype =>
      exact ⟨.call (by rw [Clight.Expr.typeOf_rename]; exact hclassify)
        (hfunction.rename symbols fixes.1) (harguments.rename symbols fixes.1)
        (resolved.functions hfind) (by rw [resolved.resolve_type]; exact htype),
        ⟨fun _ internal => resolved.renamable (internal ▸ hfind), fixes⟩⟩
  | builtin harguments hexternal =>
      exact ⟨.builtin (harguments.rename symbols fixes.1) (resolved.includes hexternal), fixes⟩
  | sequence => exact ⟨.sequence, fixes⟩
  | skipSequence => exact ⟨.skipSequence, fixes⟩
  | continueSequence => exact ⟨.continueSequence, fixes⟩
  | breakSequence => exact ⟨.breakSequence, fixes⟩
  | ifThenElse heval hbool =>
      refine ⟨?_, fixes⟩
      simp only [State.resolve]
      rw [show ∀ (decision : Bool) (thenBranch elseBranch : Clight.Statement),
          (if decision then thenBranch else elseBranch).rename resolved.names =
            if decision then thenBranch.rename resolved.names
            else elseBranch.rename resolved.names from
          fun decision _ _ => by cases decision <;> rfl]
      exact .ifThenElse (heval.rename symbols fixes.1)
        (by rw [Clight.Expr.typeOf_rename]; exact hbool)
  | loop => exact ⟨.loop, fixes⟩
  | skipLoopBody => exact ⟨.skipLoopBody, fixes⟩
  | continueLoopBody => exact ⟨.continueLoopBody, fixes⟩
  | breakLoopBody => exact ⟨.breakLoopBody, fixes⟩
  | skipLoopIncrement => exact ⟨.skipLoopIncrement, fixes⟩
  | breakLoopIncrement => exact ⟨.breakLoopIncrement, fixes⟩
  | returnNone hfree =>
      refine ⟨?_, fixes.2.callContinuation⟩
      simp only [State.resolve]
      rw [← Continuation.callContinuation_rename]
      exact .returnNone hfree
  | returnSome heval hcast hfree =>
      refine ⟨?_, fixes.2.callContinuation⟩
      simp only [State.resolve]
      rw [← Continuation.callContinuation_rename]
      exact .returnSome (heval.rename symbols fixes.1)
        (by rw [Clight.Expr.typeOf_rename]; exact hcast) hfree
  | skipCall hcall hfree => exact ⟨.skipCall hcall.rename hfree, fixes.2⟩
  | switch heval hargument =>
      refine ⟨?_, fixes⟩
      simp only [State.resolve]
      rw [← sequenceOfLabeledStatements_rename, ← selectSwitch_rename]
      exact .switch (heval.rename symbols fixes.1)
        (by rw [Clight.Expr.typeOf_rename]; exact hargument)
  | skipSwitch => exact ⟨.skipSwitch, fixes⟩
  | breakSwitch => exact ⟨.breakSwitch, fixes⟩
  | continueSwitch => exact ⟨.continueSwitch, fixes⟩
  | label => exact ⟨.label, fixes⟩
  | goto hfind =>
      refine ⟨.goto ?_, fixes.1, findLabel_fixes _ _ fixes.2.callContinuation hfind⟩
      rw [Continuation.callContinuation_rename]
      exact (findLabel_rename _ _ _ _).trans (by rw [hfind]; rfl)
  | internalFunction hentry =>
      simp only [State.Fixes] at fixes
      refine ⟨?_, resolved.entryFixes (fixes.1 _ rfl) hentry, fixes.2⟩
      simp only [State.resolve, resolved.resolve_internal]
      exact .internalFunction (resolved.entry (fixes.1 _ rfl) hentry)
  | externalFunction hexternal =>
      refine ⟨?_, fixes.2⟩
      simp only [State.Unresolved] at kept
      simp only [State.resolve, kept]
      exact .externalFunction (resolved.includes hexternal)
  | returnState => exact ⟨.returnState, fixes⟩

/--
Every Clight step of `model` from a state satisfying `State.Fixes` is a step of
`model.withGlobals globals` between the states renamed by `renamed.names` (`State.rename`), and
its target satisfies `State.Fixes`: `Step.resolve` for `Model.Renaming.toResolution`.
-/
theorem Step.rename {functionEntry : FunctionEntry model}
    {functionEntry' : FunctionEntry (model.withGlobals globals)}
    (renamed : model.Renaming globals functionEntry functionEntry')
    {source target : State model} {trace : model.Trace}
    (fixes : source.Fixes renamed.names renamed.Renamable)
    (step : Step model functionEntry source trace target) :
    Step (model.withGlobals globals) functionEntry'
        (source.rename globals renamed.names) trace (target.rename globals renamed.names) ∧
      target.Fixes renamed.names renamed.Renamable := by
  have resolved := step.resolve renamed.toResolution fixes (renamed.unresolved source)
  rw [renamed.resolve_eq, renamed.resolve_eq] at resolved
  exact resolved

/-- One step of `Steps.resolve`: a Clight step of `model` from a state satisfying `State.Fixes`
and `State.CallingIsCall` is a run of `model.withGlobals globals` between the resolved states (one
step with its trace, or the run of `Model.Resolution.realizes` for an external call made internal)
with the events of the step (`Model.EventsEq`), and its target satisfies both. -/
theorem Step.resolveSteps {functionEntry : FunctionEntry model}
    {functionEntry' : FunctionEntry (model.withGlobals globals)}
    (resolved : model.Resolution globals functionEntry functionEntry')
    {source target : State model} {trace : model.Trace}
    (fixes : source.Fixes resolved.names resolved.Renamable) (calls : source.CallingIsCall)
    (step : Step model functionEntry source trace target) :
    ∃ traces, Steps (model.withGlobals globals) functionEntry'
        (source.resolve globals resolved.names resolved.resolve) traces
        (target.resolve globals resolved.names resolved.resolve) ∧
      model.EventsEq [trace] traces ∧
      target.Fixes resolved.names resolved.Renamable ∧ target.CallingIsCall := by
  by_cases kept : source.Unresolved resolved.resolve
  · obtain ⟨step', fixes'⟩ := step.resolve resolved fixes kept
    exact ⟨[trace], .single step', .refl _, fixes', step.callingIsCall⟩
  · cases step with
    | externalFunction hexternal =>
        simp only [State.Unresolved] at kept
        obtain ⟨function, internal⟩ := (resolved.resolve_external _ _ _ _).resolve_left kept
        obtain ⟨traces, run, same⟩ := resolved.realizes internal hexternal
          (Continuation.IsCall.rename (globals := globals) (names := resolved.names) calls)
        refine ⟨traces, ?_, same, fixes.2, trivial⟩
        simp only [State.resolve, internal]
        exact run
    | _ => exact absurd trivial kept

/--
**Every Clight run of `model` is a run of `model.withGlobals globals` with the same events under a
resolution**: from a state satisfying `State.Fixes` and `State.CallingIsCall`, every finite
execution of `model` is one of `model.withGlobals globals` between the states resolved by
`resolved` (`State.resolve`), in which each external call of a function that the resolution makes
internal is the run of the internal function (`Model.Resolution.realizes`), and its last state
satisfies both. The two runs record the same events: their lists of step traces are equal once
the empty traces are removed (`Model.EventsEq`), so they have the same concatenation in every
trace algebra of the model (`Model.EventsEq.concat_eq`). The limit is that of `realizes`: each
external call made internal is replaced by a run that has the trace of the call in one step and
the empty trace in every other, so a resolution whose replacement runs spread the events of one
call over several steps is outside this theorem.
-/
theorem Steps.resolve {functionEntry : FunctionEntry model}
    {functionEntry' : FunctionEntry (model.withGlobals globals)}
    (resolved : model.Resolution globals functionEntry functionEntry')
    {source target : State model} {traces : List model.Trace}
    (fixes : source.Fixes resolved.names resolved.Renamable) (calls : source.CallingIsCall)
    (steps : Steps model functionEntry source traces target) :
    ∃ traces', Steps (model.withGlobals globals) functionEntry'
        (source.resolve globals resolved.names resolved.resolve) traces'
        (target.resolve globals resolved.names resolved.resolve) ∧
      model.EventsEq traces traces' ∧
      target.Fixes resolved.names resolved.Renamable ∧ target.CallingIsCall := by
  induction steps with
  | refl => exact ⟨[], .refl _, .nil, fixes, calls⟩
  | cons step _ ih =>
      obtain ⟨first, steps₁, same₁, fixes₁, calls₁⟩ := step.resolveSteps resolved fixes calls
      obtain ⟨rest, steps₂, same₂, fixes₂, calls₂⟩ := ih fixes₁ calls₁
      exact ⟨first ++ rest, steps₁.trans steps₂, same₁.append same₂, fixes₂, calls₂⟩

/-- `Step.rename` for finite executions. -/
theorem Steps.rename {functionEntry : FunctionEntry model}
    {functionEntry' : FunctionEntry (model.withGlobals globals)}
    (renamed : model.Renaming globals functionEntry functionEntry')
    {source target : State model} {traces : List model.Trace}
    (fixes : source.Fixes renamed.names renamed.Renamable)
    (steps : Steps model functionEntry source traces target) :
    Steps (model.withGlobals globals) functionEntry'
        (source.rename globals renamed.names) traces (target.rename globals renamed.names) ∧
      target.Fixes renamed.names renamed.Renamable := by
  induction steps with
  | refl => exact ⟨.refl _, fixes⟩
  | cons step _ ih =>
      obtain ⟨step', fixes'⟩ := step.rename renamed fixes
      obtain ⟨steps', fixes''⟩ := ih fixes'
      exact ⟨.cons step' steps', fixes''⟩

/-- `names` fixes no local environment and call frame but those of the identity. -/
theorem Continuation.fixes_id (continuation : Continuation model) : continuation.Fixes id := by
  induction continuation with
  | stop => trivial
  | sequence _ _ ih => exact ih
  | loopBody _ _ _ ih => exact ih
  | loopIncrement _ _ _ ih => exact ih
  | switch _ ih => exact ih
  | call _ _ _ _ _ ih => exact ⟨fun _ => rfl, ih⟩

/-- Every state satisfies `State.Fixes` for the identity renaming and all functions. -/
theorem State.fixes_id (state : State model) : state.Fixes id fun _ => True := by
  cases state with
  | executing _ _ continuation => exact ⟨fun _ => rfl, continuation.fixes_id⟩
  | calling _ _ continuation => exact ⟨fun _ _ => trivial, continuation.fixes_id⟩
  | returning _ continuation => exact continuation.fixes_id

/-- The identity renaming, when the symbols, the functions and the external calls of `globals`
contain those of `model` and the function entry of the second model contains that of the
first. -/
def Model.Renaming.ofExtension {functionEntry : FunctionEntry model}
    {functionEntry' : FunctionEntry (model.withGlobals globals)}
    (symbols :
      ∀ {identifier block}, model.findSymbol identifier = some block →
        globals.findSymbol identifier = some block)
    (functions :
      ∀ {value function}, model.findFunction value = some function →
        globals.findFunction value = some function)
    (includes :
      ∀ {external arguments memory trace result memory'},
        model.externalCall external arguments memory trace result memory' →
          globals.externalCall external arguments memory trace result memory')
    (entry :
      ∀ {function arguments memory locals temps memory'},
        functionEntry function arguments memory locals temps memory' →
          functionEntry' function arguments memory locals temps memory') :
    model.Renaming globals functionEntry functionEntry' where
  names := id
  Renamable _ := True
  symbols := symbols
  functions found := (functions found).trans (congrArg some (Clight.Fundef.rename_id _).symm)
  renamable _ := trivial
  includes := includes
  entry _ entered := (Clight.Function.rename_id _).symm ▸ entry entered
  entryFixes _ _ _ := rfl

/-- An r-value evaluation of `model` is one of `model.withGlobals globals` when the symbols of
`globals` contain those of `model` (`EvalExpr.rename` for the identity renaming). -/
theorem EvalExpr.withGlobals (symbols :
      ∀ {identifier block}, model.findSymbol identifier = some block →
        globals.findSymbol identifier = some block) {locals : LocalEnvironment model}
    {temps : TempEnvironment model} {memory : model.Memory} {expression : Clight.Expr}
    {value : model.Value}
    (evaluation : EvalExpr model locals temps memory expression value) :
    EvalExpr (model.withGlobals globals) locals temps memory expression value :=
  Clight.Expr.rename_id expression ▸
    evaluation.rename (names := id) symbols (fun _ => rfl)

/-- An l-value evaluation of `model` is one of `model.withGlobals globals` when the symbols of
`globals` contain those of `model` (`EvalLValue.rename` for the identity renaming). -/
theorem EvalLValue.withGlobals (symbols :
      ∀ {identifier block}, model.findSymbol identifier = some block →
        globals.findSymbol identifier = some block) {locals : LocalEnvironment model}
    {temps : TempEnvironment model} {memory : model.Memory} {expression : Clight.Expr}
    {block : model.Block} {offset : model.Offset} {bitfield : model.Bitfield}
    (evaluation : EvalLValue model locals temps memory expression block offset bitfield) :
    EvalLValue (model.withGlobals globals) locals temps memory expression block
        offset bitfield :=
  Clight.Expr.rename_id expression ▸
    evaluation.rename (names := id) symbols (fun _ => rfl)

/-- An argument evaluation of `model` is one of `model.withGlobals globals` when the symbols of
`globals` contain those of `model` (`EvalExprList.rename` for the identity renaming). -/
theorem EvalExprList.withGlobals (symbols :
      ∀ {identifier block}, model.findSymbol identifier = some block →
        globals.findSymbol identifier = some block) {locals : LocalEnvironment model}
    {temps : TempEnvironment model} {memory : model.Memory} {expressions : List Clight.Expr}
    {types : List Clight.CType} {values : List model.Value}
    (evaluation : EvalExprList model locals temps memory expressions types values) :
    EvalExprList (model.withGlobals globals) locals temps memory expressions types
      values := by
  have moved := evaluation.rename (names := id) symbols (fun _ => rfl)
  rwa [show Clight.Expr.rename id = fun expression => expression from
    funext Clight.Expr.rename_id, List.map_id'] at moved

/-- Local allocation does not use the global environment or the external calls. -/
theorem AllocateVariables.withGlobals {allocator : LocalAllocator model}
    {locals : LocalEnvironment model} {memory : model.Memory}
    {variables : List (Clight.Ident × Clight.CType)} {finalLocals : LocalEnvironment model}
    {finalMemory : model.Memory}
    (allocation :
      AllocateVariables model allocator locals memory variables finalLocals finalMemory) :
    AllocateVariables (model.withGlobals globals) allocator locals memory variables
      finalLocals finalMemory := by
  induction allocation with
  | nil locals memory =>
      exact AllocateVariables.nil (model := model.withGlobals globals) locals memory
  | cons locals memory identifier type variables allocatedMemory finalMemory block finalLocals
      allocate _ ih =>
      exact AllocateVariables.cons (model := model.withGlobals globals) locals memory
        identifier type variables allocatedMemory finalMemory block finalLocals allocate ih

/-- Parameter binding does not use the global environment or the external calls. -/
theorem BindParameters.withGlobals {locals : LocalEnvironment model}
    {memory : model.Memory} {parameters : List (Clight.Ident × Clight.CType)}
    {values : List model.Value} {finalMemory : model.Memory}
    (binding : BindParameters model locals memory parameters values finalMemory) :
    BindParameters (model.withGlobals globals) locals memory parameters values
      finalMemory := by
  induction binding with
  | nil memory =>
      exact BindParameters.nil (model := model.withGlobals globals) memory
  | cons memory identifier type parameters value values block assignedMemory finalMemory
      lookup assign _ ih =>
      exact BindParameters.cons (model := model.withGlobals globals) memory
        identifier type parameters value values block assignedMemory finalMemory lookup
        assign ih

/-- The undefined temporaries are those of `model`. -/
theorem createUndefinedTemps_withGlobals (temporaries : List (Clight.Ident × Clight.CType)) :
    createUndefinedTemps (model.withGlobals globals) temporaries =
      createUndefinedTemps model temporaries := by
  induction temporaries with
  | nil => rfl
  | cons head tail ih =>
      obtain ⟨identifier, type⟩ := head
      simp only [createUndefinedTemps, ih]
      rfl

/-- CompCert's `function_entry1` does not use the global environment or the external calls. -/
theorem FunctionEntry1.withGlobals {allocator : LocalAllocator model}
    {function : Clight.Function} {arguments : List model.Value} {initialMemory : model.Memory}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {finalMemory : model.Memory}
    (entry :
      FunctionEntry1 model allocator function arguments initialMemory locals temps
        finalMemory) :
    FunctionEntry1 (model.withGlobals globals) allocator function arguments
      initialMemory locals temps finalMemory := by
  cases entry with
  | intro allocatedMemory namesNodup allocation parameters temporaries =>
      exact .intro allocatedMemory namesNodup allocation.withGlobals parameters.withGlobals
        (temporaries.trans (createUndefinedTemps_withGlobals _).symm)

/--
Every Clight step of `model` is a step of `model.withGlobals globals` when the symbols, the
functions and the external calls of `globals` contain those of `model` and the function entry of
the second model contains that of the first: `Step.rename` for the identity renaming
(`Model.Renaming.ofExtension`).
-/
theorem Step.withGlobals {functionEntry : FunctionEntry model}
    {functionEntry' : FunctionEntry (model.withGlobals globals)}
    (symbols :
      ∀ {identifier block}, model.findSymbol identifier = some block →
        globals.findSymbol identifier = some block)
    (functions :
      ∀ {value function}, model.findFunction value = some function →
        globals.findFunction value = some function)
    (includes :
      ∀ {external arguments memory trace result memory'},
        model.externalCall external arguments memory trace result memory' →
          globals.externalCall external arguments memory trace result memory')
    (entry :
      ∀ {function arguments memory locals temps memory'},
        functionEntry function arguments memory locals temps memory' →
          functionEntry' function arguments memory locals temps memory')
    {source target : State model} {trace : model.Trace}
    (step : Step model functionEntry source trace target) :
    Step (model.withGlobals globals) functionEntry'
      (source.withGlobals globals) trace (target.withGlobals globals) := by
  have moved : Step (model.withGlobals globals) functionEntry' (source.rename globals id) trace
      (target.rename globals id) :=
    (step.rename (Model.Renaming.ofExtension symbols functions includes entry)
      source.fixes_id).1
  rwa [State.rename_id, State.rename_id] at moved

/-- `Step.withGlobals` for finite executions. -/
theorem Steps.withGlobals {functionEntry : FunctionEntry model}
    {functionEntry' : FunctionEntry (model.withGlobals globals)}
    (symbols :
      ∀ {identifier block}, model.findSymbol identifier = some block →
        globals.findSymbol identifier = some block)
    (functions :
      ∀ {value function}, model.findFunction value = some function →
        globals.findFunction value = some function)
    (includes :
      ∀ {external arguments memory trace result memory'},
        model.externalCall external arguments memory trace result memory' →
          globals.externalCall external arguments memory trace result memory')
    (entry :
      ∀ {function arguments memory locals temps memory'},
        functionEntry function arguments memory locals temps memory' →
          functionEntry' function arguments memory locals temps memory')
    {source target : State model} {traces : List model.Trace}
    (steps : Steps model functionEntry source traces target) :
    Steps (model.withGlobals globals) functionEntry'
      (source.withGlobals globals) traces (target.withGlobals globals) := by
  have moved : Steps (model.withGlobals globals) functionEntry' (source.rename globals id) traces
      (target.rename globals id) :=
    (steps.rename (Model.Renaming.ofExtension symbols functions includes entry)
      source.fixes_id).1
  rwa [State.rename_id, State.rename_id] at moved

end LeanCodegen.CompCert.V318.ClightSemantics

namespace LeanCodegen.CompCert.V318.Concrete

open LeanCodegen.CompCert.V318

/-- `base` with the external-call relation `externalCall`, over the traces of `base`. -/
def Runtime.Interface.withExternalCall (base : Runtime.Interface)
    (externalCall :
      Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
        Memory.State → Prop) : Runtime.Interface where
  Trace := base.Trace
  emptyTrace := base.emptyTrace
  externalCall := externalCall

/-- The checked program of `input`, whose composite types are those of the input of `program`,
with the composite environment of `program`. -/
def CheckedProgram.withInput (program : CheckedProgram) (input : Clight.ProgramInput)
    (compositeTypes : input.compositeTypes = program.input.compositeTypes) : CheckedProgram where
  input := input
  composites := program.composites
  compositeCheck := compositeTypes ▸ program.compositeCheck

/-- The checked program of `input` (`checkProgram`) is `program.withInput input compositeTypes`
when the composite types of `input` are those of the input of `program`. -/
theorem checkProgram_withInput (program : CheckedProgram) (input : Clight.ProgramInput)
    (compositeTypes : input.compositeTypes = program.input.compositeTypes) :
    checkProgram input = .ok (program.withInput input compositeTypes) := by
  unfold checkProgram
  split
  · next built =>
      have checked := program.compositeCheck
      rw [← compositeTypes, built] at checked
      cases checked
  · next composites built =>
      have checked := program.compositeCheck
      rw [← compositeTypes, built] at checked
      cases checked
      rfl

/-- The global environment of `input` (`Global.ofProgram`) and the external calls
`externalCall`, as those of the concrete model of `program` over `base`. -/
def clightGlobals (program : CheckedProgram) (base : Runtime.Interface)
    (input : Clight.ProgramInput)
    (externalCall :
      Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
        Memory.State → Prop) :
    (clightModel program base).Globals where
  findSymbol := (Global.ofProgram input).findSymbol
  findVariableInfo := (Global.ofProgram input).findVariableInfo
  findFunction := (Global.ofProgram input).findFunction
  findFunctionPointer := (Global.ofProgram input).findFunctionPointer
  externalCall := externalCall

/--
A finite Clight execution of `program` over `base` is an execution of
`program.withInput input compositeTypes` over `base.withExternalCall externalCall` when the
global environment of `input` has the symbols and the functions of that of the input of
`program`, each at the same block and value, and `externalCall` contains the external calls of
`base`.
-/
theorem Steps.ofProgramExtension {program : CheckedProgram} {base : Runtime.Interface}
    {input : Clight.ProgramInput}
    {compositeTypes : input.compositeTypes = program.input.compositeTypes}
    {externalCall :
      Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
        Memory.State → Prop}
    (symbols :
      ∀ {identifier block}, (Global.ofProgram program.input).findSymbol identifier = some block →
        (Global.ofProgram input).findSymbol identifier = some block)
    (functions :
      ∀ {value function},
        (Global.ofProgram program.input).findFunction value = some function →
          (Global.ofProgram input).findFunction value = some function)
    (includes :
      ∀ {external arguments memory trace result memory'},
        base.externalCall external arguments memory trace result memory' →
          externalCall external arguments memory trace result memory')
    {source target : ClightSemantics.State (clightModel program base)}
    {traces : List base.Trace}
    (steps :
      ClightSemantics.Steps (clightModel program base) (Laws.Clight1FunctionEntry program base)
        source traces target) :
    ClightSemantics.Steps
      (clightModel (program.withInput input compositeTypes) (base.withExternalCall externalCall))
      (Laws.Clight1FunctionEntry (program.withInput input compositeTypes)
        (base.withExternalCall externalCall))
      (source.withGlobals (clightGlobals program base input externalCall)) traces
      (target.withGlobals (clightGlobals program base input externalCall)) :=
  let globals := clightGlobals program base input externalCall
  ClightSemantics.Steps.withGlobals (globals := globals) symbols functions includes
    (fun entry => ClightSemantics.FunctionEntry1.withGlobals (globals := globals) entry) steps

/--
A finite Clight execution of `program` over `base` is an execution over every runtime with the
traces of `base` whose external calls contain those of `base`: `Steps.ofProgramExtension` for the
input of `program`.
-/
theorem Steps.ofRuntimeExtension {program : CheckedProgram} {base : Runtime.Interface}
    {externalCall :
      Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
        Memory.State → Prop}
    (includes :
      ∀ {external arguments memory trace result memory'},
        base.externalCall external arguments memory trace result memory' →
          externalCall external arguments memory trace result memory')
    {source target : ClightSemantics.State (clightModel program base)}
    {traces : List base.Trace}
    (steps :
      ClightSemantics.Steps (clightModel program base) (Laws.Clight1FunctionEntry program base)
        source traces target) :
    ClightSemantics.Steps (clightModel program (base.withExternalCall externalCall))
      (Laws.Clight1FunctionEntry program (base.withExternalCall externalCall))
      (source.withGlobals (clightGlobals program base program.input externalCall)) traces
      (target.withGlobals (clightGlobals program base program.input externalCall)) :=
  Steps.ofProgramExtension (compositeTypes := rfl) (fun found => found) (fun found => found)
    includes steps

end LeanCodegen.CompCert.V318.Concrete

namespace LeanCodegen.CompCert.V318.Concrete.Global

open LeanCodegen.CompCert.V318

/-- The relation between a global environment and the one of the renamed definitions:
the same next block, each symbol at the same block under its new name, and each definition
renamed (`Clight.GlobDef.rename`). -/
private def Renamed (names : Clight.Ident → Clight.Ident) (environment renamed : Environment) :
    Prop :=
  renamed.nextBlock = environment.nextBlock ∧
    (∀ identifier, renamed.findSymbol (names identifier) = environment.findSymbol identifier) ∧
    ∀ block, renamed.findDefinition block =
      (environment.findDefinition block).map (Clight.GlobDef.rename names)

private theorem Renamed.add {names : Clight.Ident → Clight.Ident}
    (injective : ∀ {left right}, names left = names right → left = right)
    {environment renamed : Environment} (related : Renamed names environment renamed)
    (entry : Clight.Ident × Clight.GlobDef) :
    Renamed names (environment.add entry)
      (renamed.add (names entry.1, entry.2.rename names)) := by
  obtain ⟨next, symbols, definitions⟩ := related
  refine ⟨by rw [add_nextBlock, add_nextBlock, next], fun identifier => ?_, fun block => ?_⟩
  · by_cases same : identifier = entry.1
    · subst same
      rw [add_findSymbol_self, add_findSymbol_self, next]
    · rw [add_findSymbol_of_ne _ _ _ (fun equal => same (injective equal)),
        add_findSymbol_of_ne _ _ _ same, symbols]
  · by_cases same : block = environment.nextBlock
    · subst same
      rw [← next, add_findDefinition_self]
      conv => rhs; rw [next, add_findDefinition_self]
      rfl
    · rw [add_findDefinition_of_ne _ _ _ (next ▸ same), add_findDefinition_of_ne _ _ _ same,
        definitions]

private theorem Renamed.foldl {names : Clight.Ident → Clight.Ident}
    (injective : ∀ {left right}, names left = names right → left = right)
    (definitions : List (Clight.Ident × Clight.GlobDef)) :
    ∀ {environment renamed : Environment}, Renamed names environment renamed →
      Renamed names (definitions.foldl Environment.add environment)
        ((definitions.map fun entry => (names entry.1, entry.2.rename names)).foldl
          Environment.add renamed) := by
  induction definitions with
  | nil => exact fun related => related
  | cons entry rest ih => exact fun related => ih (related.add injective entry)

private theorem renamed_ofProgram {names : Clight.Ident → Clight.Ident}
    (injective : ∀ {left right}, names left = names right → left = right)
    (input : Clight.ProgramInput) :
    Renamed names (ofProgram input) (ofProgram (input.rename names)) :=
  Renamed.foldl injective input.definitions ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- Each symbol of a program is, under its new name, at the same block in the program renamed
by an injective `names`. -/
theorem ofProgram_rename_findSymbol {names : Clight.Ident → Clight.Ident}
    (injective : ∀ {left right}, names left = names right → left = right)
    (input : Clight.ProgramInput) (identifier : Clight.Ident) :
    (ofProgram (input.rename names)).findSymbol (names identifier) =
      (ofProgram input).findSymbol identifier :=
  (renamed_ofProgram injective input).2.1 identifier

/-- The function at each value of the program renamed by an injective `names` is the renamed
function of the program (`Clight.Fundef.rename`). -/
theorem ofProgram_rename_findFunction {names : Clight.Ident → Clight.Ident}
    (injective : ∀ {left right}, names left = names right → left = right)
    (input : Clight.ProgramInput) (value : Value) :
    (ofProgram (input.rename names)).findFunction value =
      ((ofProgram input).findFunction value).map (Clight.Fundef.rename names) := by
  cases value <;> try rfl
  case pointer block offset =>
    simp only [Environment.findFunction]
    split
    · simp only [Environment.findFunctionPointer,
        (renamed_ofProgram injective input).2.2 block]
      cases (ofProgram input).findDefinition block with
      | none => rfl
      | some definition =>
          cases definition with
          | function _ => rfl
          | «variable» _ => rfl
    · rfl

/-- A definition of the global environment of a definition list is a member of the list. -/
theorem foldl_findDefinition_mem (definitions : List (Clight.Ident × Clight.GlobDef)) :
    ∀ {environment : Environment} {block definition},
      (definitions.foldl Environment.add environment).findDefinition block = some definition →
        environment.findDefinition block = some definition ∨
          ∃ identifier, (identifier, definition) ∈ definitions := by
  induction definitions with
  | nil => exact fun found => .inl found
  | cons entry rest ih =>
      intro environment block definition found
      rcases ih found with found | ⟨identifier, member⟩
      · by_cases same : block = environment.nextBlock
        · subst same
          rw [add_findDefinition_self] at found
          cases found
          exact .inr ⟨entry.1, List.mem_cons_self⟩
        · rw [add_findDefinition_of_ne _ _ _ same] at found
          exact .inl found
      · exact .inr ⟨identifier, List.mem_cons_of_mem _ member⟩

/-- The function at each value of the global environment of a program is a definition of the
program. -/
theorem ofProgram_findFunction_mem {input : Clight.ProgramInput} {value : Value}
    {function : Clight.Fundef} (found : (ofProgram input).findFunction value = some function) :
    ∃ identifier, (identifier, .function function) ∈ input.definitions := by
  cases value <;> try cases found
  case pointer block offset =>
    simp only [Environment.findFunction] at found
    split at found
    · simp only [Environment.findFunctionPointer] at found
      split at found
      · next definition =>
          cases found
          rcases foldl_findDefinition_mem input.definitions definition with absent | member
          · cases absent
          · exact member
      · cases found
    · cases found

end LeanCodegen.CompCert.V318.Concrete.Global

namespace LeanCodegen.CompCert.V318.Concrete

open LeanCodegen.CompCert.V318

/-- The entry of a function in the concrete model of `program` over `base` is that of the function
renamed by `names` (`Clight.Function.rename`, which keeps its parameters and local variables) in
the concrete model of `program.withInput input compositeTypes` over
`base.withExternalCall externalCall`. -/
theorem Laws.Clight1FunctionEntry.rename {program : CheckedProgram} {base : Runtime.Interface}
    {input : Clight.ProgramInput}
    {compositeTypes : input.compositeTypes = program.input.compositeTypes}
    {externalCall :
      Clight.ExternalFunction → List Value → Memory.State → base.Trace → Value →
        Memory.State → Prop}
    (names : Clight.Ident → Clight.Ident) {function : Clight.Function}
    {arguments memory locals temps memory'}
    (entered : Laws.Clight1FunctionEntry program base function arguments memory locals temps
      memory') :
    Laws.Clight1FunctionEntry (program.withInput input compositeTypes)
      (base.withExternalCall externalCall) (function.rename names) arguments memory locals temps
      memory' := by
  cases entered with
  | intro allocatedMemory namesNodup allocation parameters temporaries =>
      exact .intro allocatedMemory namesNodup
        (allocation.withGlobals (globals := clightGlobals program base input externalCall))
        (parameters.withGlobals (globals := clightGlobals program base input externalCall))
        (temporaries.trans (ClightSemantics.createUndefinedTemps_withGlobals
          (globals := clightGlobals program base input externalCall) _).symm)

/-- The entry of a function whose parameters and local variables an injective `names` fixes
(`Clight.Function.FixesLocals`) binds no local that `names` moves. -/
theorem Laws.Clight1FunctionEntry.fixes {program : CheckedProgram} {base : Runtime.Interface}
    {names : Clight.Ident → Clight.Ident}
    (injective : ∀ {left right}, names left = names right → left = right)
    {function : Clight.Function} {arguments memory locals temps memory'}
    (fixesLocals : function.FixesLocals names)
    (entered : Laws.Clight1FunctionEntry program base function arguments memory locals temps
      memory') :
    ClightSemantics.LocalEnvironment.Fixes names locals := fun identifier => by
  by_cases member : identifier ∈ (function.parameters ++ function.variables).map Prod.fst
  · obtain ⟨local_, localMember, equal⟩ := List.mem_map.mp member
    rw [← equal, fixesLocals local_ localMember]
  · have image : names identifier ∉
        (function.parameters ++ function.variables).map Prod.fst := fun image => by
      obtain ⟨local_, localMember, equal⟩ := List.mem_map.mp image
      have fixed := fixesLocals local_ localMember
      rw [equal] at fixed
      rw [injective fixed] at image
      exact member image
    rw [entered.localAbsent image, entered.localAbsent member]

/--
The renaming of the concrete model of `program` over `base` to the global environment of
`program.input.rename names` (`ClightSemantics.Steps.rename`), for an injective `names` that fixes
the parameters and local variables of each internal function of the program.
-/
def clightRenaming (program : CheckedProgram) (base : Runtime.Interface)
    {names : Clight.Ident → Clight.Ident}
    (injective : ∀ {left right}, names left = names right → left = right)
    (fixes : ∀ identifier function,
      (identifier, .function (.internal function)) ∈ program.input.definitions →
        function.FixesLocals names) :
    (clightModel program base).Renaming
      (clightGlobals program base (program.input.rename names) base.externalCall)
      (Laws.Clight1FunctionEntry program base)
      (Laws.Clight1FunctionEntry (program.withInput (program.input.rename names) rfl)
        (base.withExternalCall base.externalCall)) where
  names := names
  Renamable := Clight.Function.FixesLocals names
  symbols found := (Global.ofProgram_rename_findSymbol injective _ _).trans found
  functions found :=
    (Global.ofProgram_rename_findFunction injective _ _).trans (congrArg (Option.map _) found)
  renamable found := by
    obtain ⟨identifier, member⟩ := Global.ofProgram_findFunction_mem found
    exact fixes identifier _ member
  includes call := call
  entry _ entered := Laws.Clight1FunctionEntry.rename names entered
  entryFixes fixesLocals entered := Laws.Clight1FunctionEntry.fixes injective fixesLocals entered

/--
A finite Clight execution of `program` over `base`, from a state whose local environments and
call frames an injective `names` fixes (`ClightSemantics.State.Fixes`), is an execution of the
checked program of `program.input.rename names` over the external calls of `base`, from and to the
states renamed by `names` (`ClightSemantics.State.rename`), when `names` fixes the parameters and
local variables of every internal function of the program: `ClightSemantics.Steps.rename` for
`clightRenaming`.
-/
theorem Steps.ofRenaming {program : CheckedProgram} {base : Runtime.Interface}
    {names : Clight.Ident → Clight.Ident}
    (injective : ∀ {left right}, names left = names right → left = right)
    (fixesLocals : ∀ identifier function,
      (identifier, .function (.internal function)) ∈ program.input.definitions →
        function.FixesLocals names)
    {source target : ClightSemantics.State (clightModel program base)}
    {traces : List base.Trace}
    (fixes : source.Fixes names (Clight.Function.FixesLocals names))
    (steps :
      ClightSemantics.Steps (clightModel program base) (Laws.Clight1FunctionEntry program base)
        source traces target) :
    ClightSemantics.Steps
        (clightModel (program.withInput (program.input.rename names) rfl)
          (base.withExternalCall base.externalCall))
        (Laws.Clight1FunctionEntry (program.withInput (program.input.rename names) rfl)
          (base.withExternalCall base.externalCall))
        (source.rename (clightGlobals program base (program.input.rename names) base.externalCall)
          names) traces
        (target.rename (clightGlobals program base (program.input.rename names) base.externalCall)
          names) ∧
      target.Fixes names (Clight.Function.FixesLocals names) :=
  ClightSemantics.Steps.rename (clightRenaming program base injective fixesLocals) fixes steps

end LeanCodegen.CompCert.V318.Concrete
