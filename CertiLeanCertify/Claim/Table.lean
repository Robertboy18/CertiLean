/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Startup
public import CertiLeanCertify.Claim.Scopes
public import CertiLeanCertify.Template

/-!
# Startup and table identity for checked calls

Match the complete initialization prefix, including every answer binder
and the exact sequence of stores. Check the postcondition against the
same file before interpreting its reader contracts.
-/

public meta section

namespace CertiLeanCertify.TableScope

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify

/-- Read the literal switches and exact storage lists from the compiler's
file. Both the head member and the body module must use this input. -/
def file? (env : Environment) (input checked : Expr) :
    Option (Expr × Array String) := do
  let some name := input.constName? | none
  guard ((env.find? name).any (·.type.isConstOf ``Closing.Input))
  guard (checked.isConstOf (name.getPrefix ++ `checkedFile))
  let file := unfoldNamed env checked
  guard (file.isAppOfArity ``CheckedTable.File.mk 11 && file.getArg! 0 == input)
  guard (emptyList env (file.getArg! 8) && emptyList env (file.getArg! 9))
  let (_, members) ← (file.getArg! 1).listLit?
  guard (members.head? == some input)
  let module := unfoldNamed env (file.getArg! 4)
  guard (module.isAppOfArity ``BodyModule.mk 5 &&
    module.getArg! 0 == mkApp (mkConst ``Closing.Input.program) input &&
    module.getArg! 1 == file.getArg! 3)
  let (_, statics) ← (unfoldNamed env (module.getArg! 3)).listLit?
  let (_, cells) ← (unfoldNamed env (module.getArg! 4)).listLit?
  let config := file.getArg! 5
  let literal (e : Expr) := e.isConstOf ``Bool.false || e.isConstOf ``Bool.true
  guard (literal (file.getArg! 6) && literal (file.getArg! 7))
  guard (config.isAppOfArity ``RouteConfig.mk 2 && literal config.appArg!)
  let needs := config.getArg! 0
  guard (needs.isAppOfArity ``RouteNeeds.mk 12 && needs.getAppArgs.all literal)
  let warm := (if statics.isEmpty then #[] else #[placedAtPremise]) ++
    (if cells.isEmpty then #[] else #[warmPremise])
  return (config, warm)

/-- A reader with a required heap feature must have enabled that feature. -/
def details? (env : Environment) (input checked : Expr) (field : Nat := 4) :
    Option (Expr × Array String) := do
  let (config, warm) ← file? env input checked
  let needs := config.getArg! 0
  guard (field < needs.getAppNumArgs && (needs.getArg! field).isConstOf ``Bool.true)
  return (config, warm)

/-- The same member, program, and two slot lists in the ordered proof
and its postcondition. The order contains direct and once stores. -/
def Ordered (input : Closing.Input) (file : CheckedTable.File input)
    (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (initial : List Contract.Entry) (plan : StaticPlan)
    (names : List (Name × String)) (members : List Closing.Input)
    (units : List CellUnit) (order : InitializerOrder) (inits : List (Name × Clight.Ident))
    (after : AfterCells) : Prop :=
  ∀ base : MpzGhost → Runtime.Interface,
    RouteRuntime program base (.tables gives) initial →
    EvaluatedOrderedRuns base input.program Program.GeneratedMainInlineHeader.identifiers.projection
      input.programCertificate.surfaceUnit.items plan names members units order inits
      file.members file.module.statics file.module.cells after

/-- A file with only once initializers following the static plan. -/
def Placed (input : Closing.Input) (file : CheckedTable.File input)
    (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (initial : List Contract.Entry) (plan : StaticPlan)
    (names : List (Name × String)) (members : List Closing.Input)
    (units : List CellUnit) (inits : List (Name × Clight.Ident))
    (after : AfterCells) : Prop :=
  ∀ base : MpzGhost → Runtime.Interface,
    RouteRuntime program base (.tables gives) initial →
    EvaluatedStaticRuns base input.program input.programCertificate.surfaceUnit.items
      Program.GeneratedMainInlineHeader.identifiers.projection plan names members units inits
      file.members file.module.statics file.module.cells after

/-- In both forms each unit uses the caller's own answer variable. In
the ordered form each must also occur exactly at its scheduled step. -/
private def replay (units : Expr) (order : Option Expr) : Bool := Id.run do
  let some (_, cells) := units.listLit? | return false
  let tables := mkApp (mkConst ``Source.Model.Externs.tables) (.bvar 0)
  let mut rest := order
  for cell in cells do
    unless cell.isAppOfArity ``CellUnit.mk 7 && cell.getArg! 5 == tables &&
        (cell.appArg!.isConstOf ``Bool.true || cell.appArg!.isConstOf ``Bool.false) do
      return false
    if let some step := rest then
      unless (step.isAppOfArity ``InitializerOrder.assign 2 ||
        step.isAppOfArity ``InitializerOrder.fill 2) && step.getArg! 0 == cell do return false
      rest := some step.appArg!
  return !cells.isEmpty && rest.all (·.isConstOf ``InitializerOrder.done)

/-- Check the named tables of the same reader and its exact postcondition.
A program that installs only static closures has no initializer calls. -/
private def validated? (env : Environment) (reader : Name) (field : Option Nat)
    (fixed? : Option Expr) (codes : Bool)
    (input file program gives initial plan names members units inits after : Expr)
    (order : Option Expr) : Option (Expr × Expr × CountedRuntime) := do
  guard (after.isAppOfArity reader (if fixed?.isSome then 3 else 4) && after.getArg! 0 == input && after.getArg! 1 == file &&
    after.getArg! 2 == input)
  let ordinary := fixed?.getD after.appArg!
  let some name := input.constName? | none
  let ns := name.getPrefix
  guard (unfoldNamed env program == mkApp (mkConst ``Closing.Input.program) input)
  guard (![initial, ordinary, names].any Expr.hasLooseBVars)
  guard (gives == .bvar 0 && program.isConstOf (ns ++ `program) &&
    plan.isConstOf (ns ++ `initializer_plan) && members.isConstOf (ns ++ `once_members) &&
    inits.isConstOf (ns ++ `once_inits) && names.listLit?.isSome)
  let staticsOnly := codes && order.isNone && units.isConstOf (ns ++ `once_units) &&
    emptyList env units && names.listLit?.any fun (_, xs) => !xs.isEmpty
  unless staticsOnly do
    if order.isNone then
      guard (units == mkApp (mkConst (ns ++ `once_units)) gives)
    guard (replay (unfoldNamed env units) order)
  let (config, _) ← match field with
    | some n => details? env input file n
    | none => file? env input file
  let init ← Answers.contractNames? initial
  let _ ← initializerTable? env units
  return (config, ordinary, { externs := true, asked := init.map (·.replace "`" "") })

/-- Read the two runtime layers separately. The reader's operation,
program, file and member must match the full startup theorem. -/
def replayed? (env : Environment) (type : Expr) (reader : Name) (field : Option Nat)
    (fixed? : Option Expr := none) (ordered : Expr := mkConst ``EvaluatedOrderedRuns) :
    Option (Expr × Expr × CountedRuntime) := do
  let .forallE _ answers body _ := type | none
  guard (answers.isConstOf ``Source.Model.ForeignAnswers)
  let (input, file, program, gives, initial, plan, names, members, units, order, inits, after) ←
    if !body.getForallBody.isAppOfArity ``EvaluatedStaticRuns 13 then do
      -- Match the same argument list under the reader's exact replay rule.
      let pattern := template% Ordered
      let specialized := pattern.pattern.replace fun e =>
        if e.isConstOf ``EvaluatedOrderedRuns then some ordered else none
      let matched := { pattern with pattern := specialized }
      let #[i, f, p, g, start, plan, ns, ms, us, o, calls, a] ←
        matched.instance? body | none
      pure (i, f, p, g, start, plan, ns, ms, us, some o, calls, a)
    else do
      guard (ordered.isConstOf ``EvaluatedOrderedRuns)
      let #[i, f, p, g, start, plan, ns, ms, us, calls, a] ←
        (template% Placed).instance? body | none
      pure (i, f, p, g, start, plan, ns, ms, us, none, calls, a)
  validated? env reader field fixed? false
    input file program gives initial plan names members units inits after order

/-- Readers with a required heap feature keep their exact original checks. -/
def initialized? (env : Environment) (type : Expr) (reader : Name)
    (fixed? : Option Expr := none) (field : Nat := 4)
    (ordered : Expr := mkConst ``EvaluatedOrderedRuns) :
    Option (Expr × Expr × CountedRuntime) :=
  replayed? env type reader (some field) fixed? ordered

/-- A file with code pointers in a static plan or in a once initializer.
The template includes the exact direct context and the arity table. -/
def Built (input : Closing.Input) (file : CheckedTable.File input)
    (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (initial : List Contract.Entry) (plan : StaticPlan)
    (names : List (Name × String)) (members : List Closing.Input)
    (units : List CellUnit) (inits : List (Name × Clight.Ident))
    (arities : List (Name × GlobalInfo)) (scalars : Bool) (need : RouteConfig)
    (after : ReaderAtCodes) : Prop :=
  ∀ base : MpzGhost → Runtime.Interface,
    RouteRuntime program base (.tables gives) initial →
    BuilderRuns (nestedRouteBase program base 1) input.program
      input.programCertificate.surfaceUnit.items Program.GeneratedMainInlineHeader.identifiers.projection
      plan names members units inits input.directContext (CellBuilder.arities arities)
      file.members file.module.statics file.module.cells scalars need after

/-- The same initialization with a checked order of direct and once stores. -/
def BuiltInOrder (input : Closing.Input) (file : CheckedTable.File input)
    (program : CheckedProgram) (gives : Source.Model.ForeignAnswers)
    (initial : List Contract.Entry) (plan : StaticPlan)
    (names : List (Name × String)) (members : List Closing.Input)
    (units : List CellUnit) (inits : List (Name × Clight.Ident))
    (arities : List (Name × GlobalInfo)) (scalars : Bool) (need : RouteConfig)
    (after : ReaderAtCodes) (order : InitializerOrder) : Prop :=
  ∀ base : MpzGhost → Runtime.Interface,
    RouteRuntime program base (.tables gives) initial →
    OrderedBuilderRuns (nestedRouteBase program base 1) input.program
      input.programCertificate.surfaceUnit.items Program.GeneratedMainInlineHeader.identifiers.projection
      plan names members units inits input.directContext (CellBuilder.arities arities)
      order file.members file.module.statics file.module.cells scalars need after

/-- Only the initializer may use the optional one-layer closure runtime.
A decimal prefix has the corresponding decimal startup theorem. -/
private def builder (template : Template) (nested decimal : Bool) : Template :=
  let pattern := template.pattern.replace fun e =>
    if e.isAppOfArity ``nestedRouteBase 3 then
      some (if nested then mkApp e.appFn! (mkRawNatLit 1) else e.getArg! 1)
    else if decimal && e.isConstOf ``OrderedBuilderRuns then some (mkConst ``DecimalBuilderRuns)
    else none
  { template with pattern }

/-- Exact heads that initialize closure pointers before calling the reader. -/
def hasCodeMap (conclusion : Expr) : Bool :=
  conclusion.isAppOfArity ``BuilderRuns 17 ||
  conclusion.isAppOfArity ``OrderedBuilderRuns 18 ||
  conclusion.isAppOfArity ``DecimalBuilderRuns 18

/-- Match the whole initializer, including its installed code map, scalar
switches, caller contract and reader file. -/
def withCodes? (env : Environment) (type : Expr) (reader : Name)
    (field : Option Nat := none) :
    Option (Expr × Expr × CountedRuntime) := do
  let .forallE _ answers body _ := type | none
  guard (answers.isConstOf ``Source.Model.ForeignAnswers)
  let conclusion := body.getForallBody
  guard (hasCodeMap conclusion)
  let ordered := !conclusion.isAppOf ``BuilderRuns
  let nested := (conclusion.getArg! 0).isAppOf ``nestedRouteBase
  let decimal := conclusion.isAppOf ``DecimalBuilderRuns
  let template := if ordered then template% BuiltInOrder else template% Built
  let args ← (builder template nested decimal).instance? body
  let #[input, file, program, gives, initial, plan, names, members, units, inits, arities, scalars,
    need, after] := args.extract 0 14 | none
  let literal (e : Expr) := e.isConstOf ``Bool.false || e.isConstOf ``Bool.true
  guard (arities.listLit?.isSome && !arities.hasLooseBVars)
  guard (need.isAppOfArity ``RouteConfig.mk 2 && literal need.appArg!)
  let switches := need.getArg! 0
  guard (switches.isAppOfArity ``RouteNeeds.mk 12 && switches.getAppArgs.all literal &&
    switches.getArg! 3 == scalars)
  let (config, ordinary, runtime) ← validated? env reader field none true
    input file program gives initial plan names members units inits after args[14]?
  return (config, ordinary, { runtime with nested })

end CertiLeanCertify.TableScope
