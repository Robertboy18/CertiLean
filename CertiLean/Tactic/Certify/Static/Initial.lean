/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Static.Runs
public import CertiLean.Tactic.Certify.Answers
public import CertiLean.Tactic.Certify.Module
public import CertiLean.Tactic.Certify.RunCheck

/-!
# The claim of the counted route from the statics of the program

`StaticInitial.add` states and proves `f.certified.refines_initial_statics`, for a function `f` of
the counted route whose module reads closed terms and no once cell: from the initial memory of the
program, and from every memory built from it, with no premise on the memory or on the arguments
(`EndToEnd.StaticModuleRunsAt`). The closed terms may be of every kind of static object: strings,
names, arrays, closures, byte arrays and constructors with scalar fields.

* `plan`: the statics that the closed terms reach, from the decoded items of the C file. It computes
  data only: the kernel checks the plan (`StaticPlan.check`, `StaticPlan.namedCheck`,
  `StaticPlan.readsCheck`).
* `add`: the plan `f.certified.static_plan` and the claim, from the claim `f.certified.refines` at
  the values of the plan, by the theorem `staticRuns` of the form of that claim.
-/

public meta section

namespace CertiLean.Tactic.Certify.StaticInitial

open Lean Meta
open Lean.Elab.Term (TermElabM)
open Lean.Compiler.LCNF
open CertiLean.EmitC
open CertiLean.EmitC.ToClight
open CertiLean.EndToEnd

/-- The object fields of a decoded static. -/
def fieldsOf : StaticShape → List ShapeWord
  | .constructor _ fields _ => fields
  | .array elements => elements
  | .closure _ _ fixed => fixed
  | .string _ | .byteArray _ => []

/-- The positions `positions` with those of the statics that the fields of their objects point to,
and of the statics that these point to in turn, by the decoded items `table`: from the index `next`
on, in the order of first discovery. An error when an item is no static object, or when a field is
no value. -/
partial def reached (table : Array (Option StaticShape)) (positions : Array Nat) (next : Nat := 0) :
    Except String (Array Nat) := do
  if h : next < positions.size then
    let some (some shape) := table[positions[next]]?
      | throw s!"the item {positions[next]} of the C file is no static object"
    let positions ← (fieldsOf shape).foldlM (init := positions) fun found word => match word with
      | .static position => return if found.contains position then found else found.push position
      | .boxed _ => return found
      | .invalid => throw s!"a field of the item {positions[next]} of the C file is no value"
    reached table positions (next + 1)
  else
    return positions

/-- The numbers of `size_t` fields and of scalar bytes of the constructor object that the body
`code` of a closed term builds and returns, after the constructors `built`; none when it returns no
such object. -/
partial def splitOf? (code : Code .impure) (built : List (FVarId × Nat × Nat) := []) :
    Option (Nat × Nat) :=
  match code with
  | .let declaration next => match declaration.value with
      | .ctor info _ _ => splitOf? next ((declaration.fvarId, info.usize, info.ssize) :: built)
      | _ => splitOf? next built
  | .uset _ _ _ next _ | .sset _ _ _ _ _ next _ | .inc _ _ _ _ next _ => splitOf? next built
  | .return result => built.lookup result
  | _ => none

/-- The tables of `StaticPlan.ofTables`. -/
structure Tables where
  /-- The positions of the statics among the items of the C file. -/
  positions : List Nat
  /-- The numbers of `size_t` fields and of scalar bytes of the constructors with scalar words. -/
  splits : List (Nat × Nat × Nat)
  /-- The Lean names of the C functions of the closures. -/
  functions : List (String × Name)

/-- The plan of the statics that the closed terms `statics`, each with its C name, reach: the static
that each pointer global points to (`pointerPosition?`) and all that are reached from there
(`reached`), in the order of the C file. A constructor has the numbers of `size_t` fields and of
scalar bytes of the constructor that its closed term builds, by the recorded declaration
(`splitOf?`). Where that body builds none, Lean emits the object of a boxed `size_t`, with one such
field by its ground expression, or of a `Name` or another boxed scalar, whose scalar words are all
scalar bytes. A closure has the Lean name that the function table gives its C function. An error,
with the reason, when one of these is missing. -/
def planFor (items : List Surface.ExternalItem) (evaluation : Evaluation) (recording : Recording)
    (statics : Array (Name × String)) : Except String Tables := do
  let table := (shapeTable items).toArray
  let entries := evaluation.functions.entries
  let starts ← statics.foldlM (init := #[]) fun starts (name, cName) => do
    let some position := pointerPosition? items cName
      | throw s!"the pointer global of the closed term {name} points to no static object"
    return if starts.contains position then starts else starts.push position
  let positions := (← reached table starts).qsort (· < ·)
  let mut splits := #[]
  let mut functions := #[]
  for position in positions do
    match table[position]?.join with
    | some (.constructor _ _ words) =>
      unless words.isEmpty do
        -- The closed term whose static object this is, by the C name of the object.
        let entry? := do
          let object ← globalDefinitionAt? items position
          entries.find? (·.cName ++ "_value" == object.name)
        let declaration? : Option (Decl .impure) := do
          let entry ← entry?
          recording.internalized.declarations.find? (·.name == entry.signature.name)
        let built? := match declaration?.map (·.value) with
          | some (.code code) => splitOf? code
          | _ => none
        let usizes := match entry?.bind (·.groundValue) with
          | some (.ctor _ _ usizes _) => usizes.size
          | _ => 0
        splits := splits.push (position, built?.getD (usizes, 8 * (words.length - usizes)))
    | some (.closure cName _ _) =>
      unless functions.any (·.1 == cName) do
        let some entry := entries.find? (·.cName == cName)
          | throw s!"the function table has no function with the C name {cName}"
        functions := functions.push (cName, entry.signature.name)
    | _ => pure ()
  return { positions := positions.toList, splits := splits.toList, functions := functions.toList }

/-- Choose positions in the file with the inline closure header. -/
def plan (evaluation : Evaluation) (recording : Recording) (statics : Array (Name × String)) :
    Except String Tables :=
  planFor (evaluation.fileUnit Config.lp64InlineClosure).items evaluation recording statics

/-- The names of the arguments of the constant `name`, by its type. -/
def argumentNames (name : Name) : MetaM (Array Name) := do
  forallTelescope (← inferType (mkConst name)) fun binders _ =>
    binders.mapM fun binder => binder.fvarId!.getUserName

/-- The arguments of `e`, an application of a constant, with the names of its binders. -/
def namedArguments (e : Expr) : MetaM (List (Name × Expr)) := do
  let some rule := e.getAppFn.constName? | throwError "expected the application of a constant"
  return ((← argumentNames rule).zip e.getAppArgs).toList

/-- `rule` at the arguments `chosen`, given by the names of its binders. -/
def atNames (rule : Name) (chosen : List (Name × Expr)) : MetaM Expr := do
  let arguments ← (← argumentNames rule).mapM fun name => do
    let some argument := chosen.lookup name | throwError "no argument {name} of {rule}"
    return argument
  return mkAppN (mkConst rule) arguments

/-- `rule` at the arguments `chosen`, given by the names of its binders, up to the last of these
binders. The binders between them follow by unification. The ones after them stay, since a claim
that `rule` proves can itself be a `∀`, for example over the code maps of a program. -/
def atChosen (rule : Name) (chosen : List (Name × Expr)) : MetaM Expr := do
  let arguments := (← argumentNames rule).map (List.lookup · chosen)
  mkAppOptM rule (arguments.popWhile (·.isNone))

/-- The argument named `name` of the claim `claim`, the application of a constant; none when it has
no argument of this name. -/
def argument? (claim : Expr) (name : Name) : MetaM (Option Expr) := do
  return ((← argumentNames claim.getAppFn.constName!).idxOf? name).bind (claim.getAppArgs[·]?)

/-- The checked plan at the actual values of its closed terms. Both the reached claim and
the caller graph claim use these arguments. -/
structure Applied where
  /-- The statement of the module claim at the values of the plan. -/
  claim : Expr
  /-- The arguments of the rules for this claim, by their names. -/
  arguments : List (Name × Expr)
  /-- The values of the closed terms and the proof of their types: the first arguments of each claim of the
  module after the relation of answers, which `Answers.constE` gives. -/
  binders : Array Expr
  /-- The table of the C names. -/
  context : Expr
  /-- The check of the C names of the plan. -/
  named : Expr

/-- Items of the translation unit whose static objects the plan describes. -/
private def itemsOf (inputE : Expr) : MetaM Expr :=
  return ← mkAppM ``Surface.TranslationUnit.items
    #[← mkAppM ``Program.Certificate.surfaceUnit
      #[mkApp (mkConst ``Closing.Input.programCertificate) inputE]]

/-- Instantiate the module claim at the plan and collect the proof terms for each check. The checks
that the kernel evaluates are one theorem, `ns.static_checks`. Every claim at this plan refers to it, so
the kernel evaluates them once. -/
def applied (hooks : Module.Hooks) (ns : Name) (inputE : Expr) (statics : Array (Name × String)) :
    TermElabM Applied := do
  let itemsE ← itemsOf inputE
  let planE := mkConst (ns ++ `static_plan)
  let namesE := toExpr statics.toList
  let valueE := mkApp3 (mkConst ``StaticPlan.value) planE itemsE namesE
  -- The claim at the values of the plan. There is no once cell, so nothing is asked of its values.
  let refines ← Answers.constE (ns ++ `refines)
  let .forallE _ typedType _ _ ← Meta.instantiateForall (← inferType refines) #[valueE]
    | throwError "the claim has no premise on the values of the once cells"
  let binders := #[valueE,
    ← Module.forallMem typedType.bindingDomain! (← Module.memPredicate typedType) []]
  let refinesE := mkAppN refines binders
  let claim ← instantiateMVars (← inferType refinesE)
  let (some pointersE, some membersE) := (← argument? claim `pointers, ← argument? claim `members)
    | throwError "the claim has no closed terms{indentExpr claim}"
  let contextE := (← argument? claim `context).getD
    (mkApp (mkConst ``Closing.Input.directContext) inputE)
  let name := ns ++ `static_checks
  unless (← getEnv).contains name do
    let checks ← [mkApp2 (mkConst ``StaticPlan.check) planE itemsE,
        mkApp2 (mkConst ``StaticPlan.namedCheck) planE contextE,
        mkApp3 (mkConst ``StaticPlan.readsCheck) planE itemsE namesE,
        mkApp2 (mkConst ``Closing.Input.tableObjectsCheck) membersE pointersE].mapM fun check =>
      return mkExpectedPropHint RunCheck.trueRefl (← mkEq check (mkConst ``Bool.true))
    discard <| hooks.addTheorem name (mkAndN (← checks.mapM fun check => inferType check))
      (← mkAndIntroN checks)
      s!"The checks of the plan `{planE.constName!}`: it holds static objects of the C file \
        (`EndToEnd.StaticPlan.check`), the function table gives the functions of their closures \
        their C names (`namedCheck`), each closed term of the module points to one of them \
        (`readsCheck`), and the functions of the module read these terms as objects \
        (`tableObjectsCheck`)."
  -- The four checks, in the order of the statement.
  let rest ← Answers.constE name
  let (sound, rest) := (Expr.proj ``And 0 rest, Expr.proj ``And 1 rest)
  let (named, rest) := (Expr.proj ``And 0 rest, Expr.proj ``And 1 rest)
  let (reads, objects) := (Expr.proj ``And 0 rest, Expr.proj ``And 1 rest)
  let tableE ← mkEqRefl (mkApp (mkConst ``shapeTable) itemsE)
  let named := mkAppN (mkConst ``StaticPlan.named_of_check) #[planE, contextE, named]
  let chosen : List (Name × Expr) :=
    [(`input, inputE), (`context, contextE), (`plan, planE), (`names, namesE),
      (`table, ← mkEqRefl pointersE), (`values, ← mkEqRefl valueE),
      (`sound, mkAppN (mkConst ``StaticPlan.sound_of_check) #[planE, itemsE, tableE, sound]),
      (`named, named), (`reads, reads), (`objects, objects),
      (`refines, refinesE)]
  return ⟨claim, chosen, binders, contextE, named⟩

/-- The proofs of the checks `StaticPlan.check`, `namedCheck` and `readsCheck` for the plan with the
tables `tables` and the closed terms `statics`, from the theorem `ns.static_checks` (`applied`); none
when the certificate under `ns` has no such theorem, or one about other tables or closed terms. -/
def checks? (ns : Name) (tables : Tables) (statics : Array (Name × String)) :
    MetaM (Option (Array Expr)) := do
  let env ← getEnv
  let some plan := (env.find? (ns ++ `static_plan)).bind (·.value?) | return none
  let some checks := env.find? (ns ++ `static_checks) | return none
  let_expr And _ rest := Answers.opened checks.type | return none
  let_expr And _ rest := rest | return none
  let_expr And reads _ := rest | return none
  let some (_, read, _) := reads.eq? | return none
  let same := plan.getAppArgs.extract 1 4 ==
      #[toExpr tables.positions, toExpr tables.splits, toExpr tables.functions] &&
    read.getAppArgs.back? == some (toExpr statics.toList)
  unless same do return none
  let all ← Answers.constE checks.name
  let rest := Expr.proj ``And 1 all
  return some #[.proj ``And 0 all, .proj ``And 0 rest, .proj ``And 0 (.proj ``And 1 rest)]

/-- The claim `ns.refines_initial_statics` of a function whose module reads the closed terms
`statics`, each with its C name, and no once cell: from the initial memory of the program and every
memory built from it, with no premise on the memory or on the arguments
(`EndToEnd.StaticModuleRunsAt`). `ns.refines` is the claim of the function at every value of its
closed terms, in one of the forms that have a theorem `staticRuns`, `inputE` the input of a
definition of the module and `evaluation` and `recording` its evaluation and recording. It adds the
plan `ns.static_plan` of the statics (`plan`) and the claim at its values. It throws when there is
no plan, or when a check fails. -/
def add (hooks : Module.Hooks) (evaluation : Evaluation) (recording : Recording) (ns : Name)
    (inputE : Expr) (statics : Array (Name × String)) : TermElabM Unit := do
  let { positions, splits, functions } ← match plan evaluation recording statics with
    | .ok tables => pure tables
    | .error reason => throwError "{reason}"
  let itemsE ← itemsOf inputE
  hooks.addDefinition (ns ++ `static_plan) (mkConst ``StaticPlan)
    (mkAppN (mkConst ``StaticPlan.ofTables)
      #[itemsE, toExpr positions, toExpr splits, toExpr functions])
    s!"The static objects of the C file that the closed terms of the module reach, with their \
      source addresses: {positions.length} of them, by their positions among the items of the file."
  let { claim, arguments := chosen, .. } ← applied hooks ns inputE statics
  -- The theorem of this form of the claim, whose last arguments are the claim and the base runtime.
  let proof ← atChosen (claim.getAppFn.constName! ++ `staticRuns)
    (chosen ++ [(`runtime, (← Answers.runtime).proof)])
  discard <| hooks.addTheorem (ns ++ `refines_initial_statics)
    (← instantiateMVars (← inferType proof)) proof
    s!"The claim `{ns ++ `refines}` from the initial memory of the program, where the closed terms \
      of the module are the static objects `{ns ++ `static_plan}`, and from every memory built \
      from it by emitted closure placements and constructor objects that are placed with all their \
      scalar fields (`EndToEnd.StaticModuleRunsAt`), at every code map with the pointers of the \
      program (`CodePointers`). No premise on the memory or on the arguments is left. A claim about \
      the calls of the function, not about the startup of the program."

end CertiLean.Tactic.Certify.StaticInitial
