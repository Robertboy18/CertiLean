/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Tactic.Assumption
public meta import Lean.Meta.Tactic.Cases

public import Lean.Elab.Command
public import Lean.Meta.Tactic.Assumption
public import Lean.Meta.Tactic.Cases

/-!
# Generated premise inversions of inductive predicates

The readiness predicates of the C emitter (`CodeReady`, `CodeJumpTypesReady`, ...) are inductive
families over `Code`, one constructor per code node, and their consumers need each premise of a
constructor back from a proof of the predicate at that node: from
`CodeReady context (.uset objectId index valueId next)` the premise `CodeReady context next`.

`field_inversions I c₁.f₁ … cₙ.fₙ` declares, for each `cᵢ.fᵢ`, the constant `I.cᵢ_gᵢ` where `gᵢ` is
`fᵢ` without a leading `h` or a trailing `Ready` (`usizeSet.hnext` and `usizeSet.nextReady` give
`usizeSet_next`, `usizeSet.object` gives `usizeSet_object`); an item `name := cᵢ.fᵢ` names it
`I.name` instead. Its type: for all parameters of `I` and all arguments of `cᵢ` that occur in the
type of `cᵢ`'s conclusion (all implicit, in the order of their first occurrence in the conclusion,
then in the premise), a value `ready` of that conclusion gives the premise `fᵢ`. Its value is `cases
ready` followed by `assumption` in each remaining goal, built by `Lean.MVarId.cases` and checked by
the kernel. It is a theorem when the premise is a proposition and a compiled definition otherwise
(for the `Type`-valued readiness families of the simulation). The command fails if `fᵢ` is not an
argument of `cᵢ` or mentions an argument of `cᵢ` that the conclusion does not determine. Each
generated constant gets a docstring that prints its hypothesis and conclusion.

`field_inversions nonempty I c₁.f₁ … cₙ.fₙ` declares the same inversions under `Nonempty`, for a
`Type`-valued family whose consumers hold only `Nonempty` of it: a proof `ready` of `Nonempty` of
the conclusion gives `Nonempty` of the premise. These are theorems; their value is `cases` on
`ready`, then on the readiness inside, then `Nonempty.intro` and `assumption`.
-/

@[expose] public meta section

namespace CertiLean.Tactic.FieldInversions

open Lean Meta Elab Command

/-- The generated name for the premise `field` of the constructor `ctor`: `ctor_field`, with a
leading `h` or a trailing `Ready` dropped from `field`. -/
def inversionName (ctor field : String) : String :=
  let characters := field.toList
  let short :=
    if field.startsWith "h" && field.length > 1 then String.ofList characters.tail
    else if field.endsWith "Ready" && field.length > 5 then
      String.ofList (characters.take (field.length - 5))
    else field
  s!"{ctor}_{short}"

/-- Declare the constant `inductive ++ name` that inverts the premise `field` of the constructor
`inductive ++ ctor` (see the module docstring). -/
def declareInversion (inductiveName ctor field name : Name) (nonempty : Bool := false) :
    CommandElabM Unit := do
  let ctorName := inductiveName ++ ctor
  let constName := inductiveName ++ name
  let (levelParams, type, value, doc, proposition) ← liftTermElabM do
    let info ← getConstInfoCtor ctorName
    forallTelescope info.type fun arguments conclusion => do
      let parameters := arguments.extract 0 info.numParams
      let fields := arguments.extract info.numParams arguments.size
      let some premise ← fields.findM? fun x => return (← x.fvarId!.getUserName) == field
        | throwError "field_inversions: {ctorName} has no argument {field}"
      let premiseType ← inferType premise
      let wrap (type : Expr) := if nonempty then mkAppM ``Nonempty #[type] else pure type
      let statedPremise ← wrap premiseType
      let statedConclusion ← wrap conclusion
      let proposition ← isProp statedPremise
      let kept := fields.filter fun x => conclusion.containsFVar x.fvarId!
      -- The binders in the order in which a hand-written `(ready : conclusion) : premise` binds
      -- them as auto-bound implicits: by first occurrence in the conclusion, then in the premise.
      let occurrences := (collectFVars (collectFVars {} conclusion) premiseType).fvarIds
      let bound := (parameters ++ kept).filter (!occurrences.contains ·.fvarId!) ++
        (occurrences.filter fun x => (parameters ++ kept).contains (.fvar x)).map Expr.fvar
      for x in #[premise] ++ kept do
        let type ← inferType x
        for y in fields do
          if type.containsFVar y.fvarId! && !bound.contains y then
            throwError "field_inversions: the type of {← x.fvarId!.getUserName} in {ctorName} \
              mentions {← y.fvarId!.getUserName}, which its conclusion does not determine"
      withNewBinderInfos (bound.map fun x => (x.fvarId!, .implicit)) do
        withLocalDeclD `ready statedConclusion fun ready => do
          let type ← mkForallFVars (bound.push ready) statedPremise
          let goal ← mkFreshExprMVar type
          let (introduced, mvarId) ← goal.mvarId!.introN (bound.size + 1)
          let mut readiness := introduced.back!
          let mut mvarId := mvarId
          if nonempty then
            let #[unwrapped] ← mvarId.cases readiness
              | throwError "field_inversions: `cases` on `Nonempty` left more than one goal"
            readiness := unwrapped.fields.back!.fvarId!
            mvarId := unwrapped.mvarId
          for subgoal in ← mvarId.cases readiness do
            if nonempty then
              for valueGoal in ← subgoal.mvarId.apply
                  (← mkConstWithFreshMVarLevels ``Nonempty.intro) do
                if !(← valueGoal.isAssigned) then valueGoal.assumption
            else
              subgoal.mvarId.assumption
          let value ← instantiateMVars goal
          let doc := s!"Inversion of `{ctorName}` (generated by `field_inversions`): from \
            `{← ppExpr statedConclusion}`, {if nonempty then "`Nonempty` of " else ""}its premise \
            `{field} : {← ppExpr premiseType}`."
          return (info.levelParams, type, value, doc, proposition)
  if proposition then
    liftCoreM <| addDecl <| .thmDecl { name := constName, levelParams, type, value }
  else
    let hints := .regular (getMaxHeight (← getEnv) value + 1)
    liftCoreM <| addDecl <| .defnDecl
      { name := constName, levelParams, type, value, hints, safety := .safe }
    liftCoreM <| compileDecls #[constName]
  addDocStringCore constName doc

/-- One premise to invert: `c.f`, or `name := c.f` to give the constant the name `name`. -/
syntax fieldInversion := (atomic(ident " := "))? ident

/-- `field_inversions I c₁.f₁ … cₙ.fₙ` declares the constants `I.cᵢ_gᵢ`: a value of `I` at the
conclusion of the constructor `cᵢ` gives its premise `fᵢ` (`gᵢ` is `fᵢ` without a leading `h` or a
trailing `Ready`; an item `name := cᵢ.fᵢ` names it `I.name` instead; with `nonempty`, both under
`Nonempty`; see the module docstring). -/
elab "field_inversions " nonempty:(&"nonempty" ppSpace)? inductiveId:ident
    premises:(ppSpace fieldInversion)+ : command => do
  let inductiveName ← liftCoreM <| realizeGlobalConstNoOverload inductiveId
  for item in premises do
    let (name?, premiseId) ← match item with
      | `(fieldInversion| $name:ident := $premiseId:ident) => pure (some name.getId, premiseId)
      | `(fieldInversion| $premiseId:ident) => pure (none, premiseId)
      | _ => throwErrorAt item "field_inversions: expected `constructor.premise`"
    match premiseId.getId with
    | .str (.str .anonymous ctor) field =>
        declareInversion inductiveName (.mkSimple ctor) (.mkSimple field)
          (name?.getD (.mkSimple (inversionName ctor field))) nonempty.isSome
    | _ => throwErrorAt premiseId "field_inversions: expected `constructor.premise`"

end CertiLean.Tactic.FieldInversions
