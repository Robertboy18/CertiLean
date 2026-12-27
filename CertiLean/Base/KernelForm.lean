/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import Lean

public import Lean

/-!
# Cheaper forms of definitions, for the kernel

A definition that is easy to read and to reason about can be expensive when the kernel evaluates it. The two commands of
this module give such a definition a second form, which the kernel evaluates with less work, and prove that the two are
equal. The definition itself does not change, no statement about it changes, and nothing is trusted: a check of the form
by the kernel gives the statement about the definition by the equation.

* `structural_form f₁ … fₙ` is for the definitions of one mutual block that recurse by a measure. It defines
  `fᵢ.structural` with the unfolding equation of `fᵢ`, by structural recursion on the last argument, and proves
  `fᵢ.structural_eq : fᵢ.structural = fᵢ`. In a recursion by a measure the kernel evaluates the measure of the argument
  first, and `sizeOf` reads every string literal below it byte by byte.
* `kernel_form g : f using e₁, …, eₙ` takes theorems `eᵢ : new = old` between closed terms. It defines `g`, which is `f`
  with `new` in the place of `old`, in `f` and in every definition that `f` reaches, and proves `g_eq : g = f` by
  congruence. So one equation about a small definition makes everything above it cheaper, without a second text of the
  definitions in between. A definition in which a type depends on the old term keeps it.

`@[csimp]` does for compiled code what `kernel_form` does for the kernel. The new definitions are noncomputable.
-/

public meta section

namespace CertiLean.KernelForm

open Lean Meta Elab

/-! ## Structural recursion in the place of a measure -/

/-- The name of the structural form of `f`. -/
def structuralName (f : Name) : Name :=
  f ++ `structural

/-- The name of the theorem that the structural form of `f` is `f`. -/
def structuralEquation (f : Name) : Name :=
  (structuralName f).appendAfter "_eq"

/-- The right side of the unfolding equation of the recursive definition `f`, as a function of its parameters. -/
def unfolded (f : Name) : MetaM Expr := do
  let some equation ← getUnfoldEqnFor? f | throwError "{.ofConstName f} is not recursive"
  forallTelescope (← getConstInfo equation).type fun parameters type => do
    let some (_, _, value) := type.eq? | throwError "{.ofConstName equation} is not an equation"
    mkLambdaFVars parameters value

/-- Define the structural forms of the definitions `fs` of one block: the right sides of their unfolding equations,
with the forms in the recursive calls, by structural recursion on the last argument. -/
def defineStructural (refs : Array Syntax) (fs : Array Name) : TermElabM Unit := do
  let definitions ← (refs.zip fs).mapM fun (ref, f) => do
    let info ← getConstInfo f
    let value := (← unfolded f).replace fun
      | .const g levels => if fs.contains g then some (.const (structuralName g) levels) else none
      | _ => none
    return {
      ref, value, kind := .def, levelParams := info.levelParams, modifiers := { computeKind := .noncomputable }
      declName := structuralName f, binders := .missing, type := info.type, termination := .none : PreDefinition }
  let measures ← definitions.mapM fun definition => lambdaTelescope definition.value fun parameters _ => do
    let some last := parameters.back? | throwError "{.ofConstName definition.declName} has no argument"
    let fn ← mkLambdaFVars parameters last
    return some { ref := definition.ref, structural := true, fn := fn : TerminationMeasure }
  structuralRecursion ({}, {}) definitions measures
  for f in fs do
    addDocStringCore (structuralName f)
      s!"`{f}` by structural recursion on its last argument, for the kernel (`structural_form`)."

/-- The unfolding equation of the recursive definition that `e` applies, at the arguments of `e`: the proof and the
right side. -/
def unfoldAt (e : Expr) : MetaM (Expr × Expr) := do
  let some equation ← getUnfoldEqnFor? e.getAppFn.constName! | throwError "{e} is no recursive call"
  let proof := mkAppN (.const equation e.getAppFn.constLevels!) e.getAppArgs
  let some (_, _, value) := (← instantiateMVars (← inferType proof)).eq? | throwError "{proof} is no equation"
  return (proof, value)

/-- Close one case `form arguments = f arguments` of the induction. Both sides unfold to the same text, with the forms
in the recursive calls on the left, and the induction hypotheses rewrite these. -/
def proveCase (goal : MVarId) : TermElabM Unit := do
  let (_, goal) ← goal.intros
  goal.withContext do
    let some (_, form, original) := (← instantiateMVars (← goal.getType)).eq? | throwError "unexpected case{goal}"
    let (formUnfolds, left) ← unfoldAt form
    let (originalUnfolds, right) ← unfoldAt original
    let same ← mkFreshExprSyntheticOpaqueMVar (← mkEq left right)
    goal.assign (← mkEqTrans formUnfolds (← mkEqTrans same (← mkEqSymm originalUnfolds)))
    let tactic ← `(tactic| first | (simp only [*]; done) | (split <;> simp_all only; done))
    let remaining ← Tactic.run same.mvarId! (Tactic.evalTactic tactic)
    unless remaining.isEmpty do throwError "the two forms differ in the case{goalsToMessageData remaining}"

/-- The definitions of the block of `fs`, in the order of its induction principle; an error when they do not recurse by
a measure or when `fs` is not the whole block. -/
def measuredBlock (fs : Array Name) : MetaM (Array Name) := do
  let some block := WF.eqnInfoExt.find? (← getEnv) fs[0]!
    | throwError "{.ofConstName fs[0]!} does not recurse by a measure"
  unless block.declNames.size == fs.size && block.declNames.all fs.contains do
    throwError "the block of {.ofConstName fs[0]!} consists of {block.declNames.toList.map MessageData.ofConstName}"
  return block.declNames

/-- The binder `name : domain` of an induction principle is a motive: `motive`, or `motive1`, `motive2`, … for a block.
A predicate among the parameters of the block has another name. -/
def isMotive (name : Name) (domain : Expr) : MetaM Bool := do
  let .str .anonymous word := name.eraseMacroScopes | return false
  return word.startsWith "motive" && (← forallTelescope domain fun _ target => return target.isProp)

/-- Prove that the structural forms of the definitions `fs` are the definitions, for a whole block in the order of its
induction principle (`f.induct`, `f.mutual_induct`). -/
def proveStructural (fs : Array Name) : TermElabM Unit := do
  let single := fs.size == 1
  let principle ← realizeGlobalConstNoOverloadCore <|
    if single then getFunInductName fs[0]! else getMutualInductName fs[0]!
  let info ← getConstInfo fs[0]!
  let levels := info.levelParams.map mkLevelParam
  let arity ← lambdaTelescope (← unfolded fs[0]!) fun parameters _ => return parameters.size
  -- The parameters other than the last one are those of the whole block.
  forallBoundedTelescope info.type (some (arity - 1)) fun parameters _ => do
    let sides (f : Name) (x : Expr) : MetaM Expr :=
      let at_ (g : Name) := mkAppN (.const g levels) (parameters.push x)
      mkEq (at_ (structuralName f)) (at_ f)
    let domains ← fs.mapM fun f => do
      let .forallE _ domain _ _ ← whnf (← inferType (mkAppN (.const f levels) parameters))
        | throwError "{.ofConstName f} has not the parameters of its block"
      return domain
    let motives ← (fs.zip domains).mapM fun (f, domain) =>
      withLocalDeclD `x domain fun x => do mkLambdaFVars #[x] (← sides f x)
    let mut proof := mkConst principle ((← getConstInfo principle).levelParams.map mkLevelParam)
    let mut type ← inferType proof
    let arguments ← forallTelescope type fun xs _ => return xs.size
    let mut goals := #[]
    let mut given := 0
    -- The principle takes the parameters of the block, one motive for each definition and the cases; that of a single
    -- definition ends with the argument.
    for _ in [0 : if single then arguments - 1 else arguments] do
      let .forallE name domain body _ := type | throwError "unexpected type of {.ofConstName principle}"
      let argument ← if given < fs.size && (← isMotive name domain) then
          given := given + 1
          pure motives[given - 1]!
        else if given == 0 then
          let some parameter ← parameters.findM? fun parameter => return (← parameter.fvarId!.getUserName) == name
            | throwError "{.ofConstName principle} has the parameter {name}, the block has none of this name"
          pure parameter
        else
          let goal ← mkFreshExprSyntheticOpaqueMVar (← Core.betaReduce domain) name
          goals := goals.push goal.mvarId!
          pure goal
      proof := .app proof argument
      type := body.instantiate1 argument
    for goal in goals do proveCase goal
    proof ← instantiateMVars proof
    for f in fs, domain in domains, i in [0 : fs.size] do
      let value ← withLocalDeclD `x domain fun x => do
        let each ← if single then pure proof else PProdN.projM fs.size i proof
        let mut value ← mkExpectedTypeHint (.app each x) (← sides f x)
        for parameter in (parameters.push x).reverse do value ← mkFunExt (← mkLambdaFVars #[parameter] value)
        return value
      addDecl <| .thmDecl {
        name := structuralEquation f, levelParams := info.levelParams, value
        type := ← mkEq (.const (structuralName f) levels) (.const f levels) }
      addDocStringCore (structuralEquation f) s!"The structural form of `{f}` is `{f}`."

/-- `structural_form f₁ … fₙ`, for all definitions of a mutual block that recurse by a measure and have the same
parameters up to the last one: `fᵢ.structural`, with the unfolding equation of `fᵢ`, by structural recursion on the last
argument, and the theorem `fᵢ.structural_eq : fᵢ.structural = fᵢ`. -/
syntax (name := structuralForm) "structural_form " ident+ : command

@[command_elab structuralForm, inherit_doc structuralForm]
def elabStructuralForm : Command.CommandElab
  | `(structural_form $ids*) => Command.liftTermElabM do
      let fs ← ids.mapM fun id => realizeGlobalConstNoOverloadWithInfo id
      let block ← measuredBlock fs
      defineStructural (ids.map (·.raw)) fs
      proveStructural block
      for id in ids, f in fs do
        for name in [structuralName f, structuralEquation f] do
          addDeclarationRangesFromSyntax name (← getRef) id
  | _ => throwUnsupportedSyntax

/-! ## Replacement below a definition -/

/-- A theorem `new = old` between closed terms, as a rule that puts `new` in the place of `old`. -/
structure Rule where
  old : Expr
  new : Expr
  proof : Expr

/-- The definition `root` whose form gets the name `name`, and the rules. -/
structure Context where
  root : Name
  name : Name
  rules : Array Rule

/-- What was replaced so far. -/
structure State where
  /-- The definitions that were seen: the names of the form and of its equation, or `none` when nothing in the
  definition is replaced, and as long as its form is being made. -/
  definitions : Std.HashMap Name (Option (Name × Name)) := {}
  /-- The old sides of the rules that were used: the new term and the proof that it is equal to the old one, or `none`
  as long as the new side is being made. -/
  used : Std.HashMap Expr (Option (Expr × Expr)) := {}
  /-- The terms that have a new one in their place in some form. -/
  replaced : Std.HashSet Expr := {}

/-- The state and the rules of one `kernel_form`. -/
abbrev FormM := ReaderT Context (StateRefT State MetaM)

/-- The constants of `value`, each with its levels, and the old sides of `rules` that occur in it, in the order in
which they occur. -/
def occurrences (rules : Array Rule) (value : Expr) : MetaM (Array Expr) := do
  let found ← IO.mkRef ((#[], {}) : Array Expr × Std.HashSet Expr)
  value.forEach fun e => do
    if e.isConst || (e.isApp && rules.any (·.old == e)) then
      found.modify fun (order, seen) => if seen.contains e then (order, seen) else (order.push e, seen.insert e)
  return (← found.get).1

/-- `value` as a function of the closed terms `olds` in it. -/
def abstracted (value : Expr) (olds : Array Expr) : MetaM Expr := do
  let types ← olds.mapM inferType
  withLocalDeclsDND (types.map fun type => (`form, type)) fun forms =>
    mkLambdaFVars forms <| value.replace fun e =>
      if e.isConst || e.isApp then (olds.idxOf? e).map (forms[·]!) else none

/-- No type in `value` depends on the closed terms `olds` in it, so other terms of the same types may stand in their
place. -/
def independent (value : Expr) (olds : Array Expr) : MetaM Bool := do
  let function ← abstracted value olds
  unless ← isTypeCorrect function do return false
  forallBoundedTelescope (← inferType function) (some olds.size) fun forms type =>
    return !forms.any (type.containsFVar ·.fvarId!)

/-- Add `name`, the definition `d` with new closed terms in the place of old ones, and the theorem `name_eq : name = d`,
by congruence: `parts` lists the old term, the new term and the proof that the new one is equal to the old one. -/
def addForm (name : Name) (d : DefinitionVal) (parts : Array (Expr × Expr × Expr)) : MetaM Name := do
  let function ← abstracted d.value (parts.map (·.1))
  let mut proof ← mkEqRefl function
  for (_, _, part) in parts do proof ← mkCongr proof part
  let value := function.beta (parts.map (·.2.1))
  let height := getMaxHeight (← getEnv) value
  let hints := match d.hints with
    | .regular _ => .regular (height + 1)
    | hints => hints
  addDecl <| .defnDecl { name, levelParams := d.levelParams, type := d.type, value, hints, safety := .safe }
  modifyEnv (addNoncomputable · name)
  let levels := d.levelParams.map mkLevelParam
  let equation := name.appendAfter "_eq"
  addDecl <| .thmDecl {
    name := equation, levelParams := d.levelParams, type := ← mkEq (.const name levels) (.const d.name levels)
    value := proof }
  return equation

/-- A new name for the form of the definition `c`: the given one for the root, and `name._form.c` for a definition
below it. -/
def formName (c : Name) : FormM Name := do
  let { root, name, .. } ← read
  if c == root then return name
  let base := name ++ `_form ++ privateToUserName c.eraseMacroScopes
  let mut form := base
  let mut index := 1
  while (← getEnv).contains form do
    form := base.appendIndexAfter index
    index := index + 1
  return form

mutual

/-- The new term for `e`, a constant or the old side of a rule, and the proof that it is equal to `e`. The rules are
used inside the new side of a rule as well, except for the rule itself: there, and in the definitions that are first
reached there, its old side stays. -/
partial def replacement? (e : Expr) : FormM (Option (Expr × Expr)) := do
  if let some result := (← get).used[e]? then return result
  if let some rule := (← read).rules.find? (·.old == e) then
    modify fun s => { s with used := s.used.insert e none }
    let result ← match ← replacement? rule.new with
      | some (new, proof) => pure (new, ← mkEqTrans proof rule.proof)
      | none => pure (rule.new, rule.proof)
    modify fun s => { s with used := s.used.insert e (some result) }
    return some result
  let .const c levels := e | return none
  let some (form, equation) ← definitionForm? c | return none
  return some (.const form levels, .const equation levels)

/-- The form of the definition `c` and its equation, when something in its value is replaced. A term on which a type in
the value depends stays there: with another term the value would have another type, or none. -/
partial def definitionForm? (c : Name) : FormM (Option (Name × Name)) := do
  if let some result := (← get).definitions[c]? then return result
  modify fun s => { s with definitions := s.definitions.insert c none }
  let some (.defnInfo d) := (← getEnv).find? c | return none
  let mut parts := #[]
  for e in ← occurrences (← read).rules d.value do
    if let some (new, proof) ← replacement? e then parts := parts.push (e, new, proof)
  unless ← independent d.value (parts.map (·.1)) do
    parts ← parts.filterM fun (e, _) => independent d.value #[e]
  if parts.isEmpty then return none
  -- An application can hide a second candidate inside it. Keep only the arguments
  -- that occur in the abstraction used by addForm.
  if parts.size > 1 && parts.any (·.1.isApp) then
    let fn ← abstracted d.value (parts.map (·.1))
    parts ← lambdaBoundedTelescope fn parts.size fun args body =>
      pure <| parts.zip args |>.filterMap fun (part, arg) =>
        if body.containsFVar arg.fvarId! then some part else none
  let form ← formName c
  let result := some (form, ← prependError m!"the form of {.ofConstName c}:" <| addForm form d parts)
  modify fun s => {
    s with definitions := s.definitions.insert c result, replaced := s.replaced.insertMany (parts.map (·.1)) }
  return result

end

/-- Follow the generated equations from the root. A candidate discarded by a
parent must not earn credit, even if it already has an equation of its own. -/
private def contributors (state : State) (root : Name) : MetaM NameSet := do
  let equations := state.definitions.fold (init := ({} : NameSet)) fun names _ result =>
    match result with
    | none => names
    | some (_, eq) => names.insert eq
  -- Inspect only proof arguments. A rule's name might also occur in an
  -- unchanged part of the original definition, which is not a use by addForm.
  let mut todo := #[mkConst root]
  let mut used : NameSet := {}
  while let some proof := todo.back? do
    todo := todo.pop
    if let .const name _ := proof then
      if used.contains name then continue
      used := used.insert name
      if equations.contains name then
        let some (.thmInfo thm) := (← getEnv).find? name | throwError "missing equation {name}"
        todo := todo.push thm.value
    else if proof.isAppOf ``congr || proof.isAppOf ``Eq.trans then
      todo := (todo.push proof.appFn!.appArg!).push proof.appArg!
    else if proof.isAppOf ``congrArg then
      todo := todo.push proof.appArg!
    else if proof.isAppOf ``congrFun then
      todo := todo.push proof.appFn!.appArg!
    else unless proof.isAppOf ``Eq.refl do
      throwError "unexpected form of the equation for {root}"
  return used

/-- The rule of the theorem `e`. -/
def rule (e : Name) : MetaM Rule := do
  let info ← getConstInfo e
  let some (_, new, old) := info.type.eq?
    | throwError "{.ofConstName e} is not an equation between closed terms:{indentExpr info.type}"
  unless info.levelParams.isEmpty do throwError "{.ofConstName e} has universe parameters"
  return { old, new, proof := .const e [] }

/-- `kernel_form g : f using e₁, …, eₙ`, for theorems `eᵢ : new = old` between closed terms: the definition `g`, which
is `f` with `new` in the place of `old` in every definition that `f` reaches, and the theorem `g_eq : g = f`. Every rule
has to replace something. The new side of a rule may contain its old side, which stays there: a fast check may fall back
to the slow one. -/
syntax (name := kernelForm) (docComment)? "kernel_form " ident " : " ident " using " ident,+ : command

@[command_elab kernelForm, inherit_doc kernelForm]
def elabKernelForm : Command.CommandElab
  | `($[$doc?:docComment]? kernel_form $id : $rootId using $ruleIds,*) => Command.liftTermElabM do
      let root ← realizeGlobalConstNoOverloadWithInfo rootId
      let name := (← getCurrNamespace) ++ id.getId
      let ruleIds := ruleIds.getElems
      let rules ← ruleIds.mapM fun id => do rule (← realizeGlobalConstNoOverloadWithInfo id)
      let mut seen : Std.HashSet Expr := {}
      for ruleId in ruleIds, rule in rules do
        if seen.contains rule.old then throwErrorAt ruleId "duplicate rule for{indentExpr rule.old}"
        seen := seen.insert rule.old
      let (result, state) ← ((definitionForm? root).run { root, name, rules }).run {}
      let used ← match result with
        | some (_, equation) => contributors state equation
        | none => pure {}
      for ruleId in ruleIds, rule in rules do
        unless used.contains rule.proof.constName! do
          if state.replaced.contains rule.old then
            throwErrorAt ruleId "replacement discarded before reaching {.ofConstName root}"
          throwErrorAt ruleId
            "{.ofConstName root} does not reach{indentExpr rule.old}\nor only where a type depends on it"
      let some (_, equation) := result | throwErrorAt rootId "nothing below {.ofConstName root} is replaced"
      let text ← doc?.mapM fun doc => getDocStringText doc
      addDocStringCore name (text.getD s!"`{root}`, in the form that the kernel evaluates (`kernel_form`).")
      addDocStringCore equation s!"The form of `{root}` for the kernel is `{root}`."
      for name in [name, equation] do addDeclarationRangesFromSyntax name (← getRef) id
  | _ => throwUnsupportedSyntax

end CertiLean.KernelForm
