/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Tactic.Certify.Counted.Index

public import CertiLean.Tactic.Certify.ContractModule.Profile
public import CertiLean.Tactic.Certify.Counted.Index
public import CertiLean.Tactic.Certify.Counted.TableNumbers
public import CertiLean.Tactic.Certify.Module
public import CertiLean.Tactic.Certify.Route.Claim
public import CertiLean.Tactic.Certify.Verdict.Steps

/-!
# The calls of the tables of standard externs, for the driver of the counted route

A module on the counted route may call the operations of the tables of standard externs
(`Primitives.withTables`). The driver asks here:

* `isTableCall`: whether a node of a body is such a call;
* `undefinedReason?`: whether the program defines an operation that the route has no refinement for
  (`RouteNeeds.missing`), which is the reason of a rejection;
* `tableFunctions`: the operations of the tables that the program defines, for the theorem
  `TableFunctions` of its C file (`addTableFunctions`);
* `tablesDefined`: the proof of `TablesDefined` for the premise `ExternsReady` of the claims, from this
  theorem and an evaluation of the kernel for each table that the program defines. `restrictTables`
  reuses it when two claims about one program need different sets of operations.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

/-- The definitions in a program are independent of the caller's memory
requirements. When the enabled operations change, check just the new list
of operations that must be absent. -/
theorem TablesDefined.restrict {need : RouteConfig} {program : CheckedProgram}
    {excluded : List Lean.Name} (checked : TablesDefined need program excluded)
    (next : RouteConfig) (omitNames : List Lean.Name)
    (missing : definesAny (next.missing omitNames) program = false) :
    TablesDefined next program omitNames :=
  ⟨checked.nodup, checked.arrays, checked.nats, checked.exacts, checked.runtimeCalls, missing⟩

end CertiLean.CompCert.V318.Concrete.Runtime

end

public meta section

namespace CertiLean.Tactic.Certify.CountedRoute

open Lean Meta Elab
open Lean.Elab.Term (TermElabM)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Model (ArrayOp NatCallOp ExactOp RuntimeTable CallFamily foreignCalls)

/-- Whether `code` starts with the call of a name of `names`. -/
def callsName (names : List Name) : Code .impure → Bool
  | .let declaration _ => match declaration.value with
      | .fap name _ => names.contains name
      | _ => false
  | _ => false

/-- Whether `code` starts with the call of an operation of a table of standard externs. -/
def isTableCall : Code .impure → Bool := callsName CertiLean.Runtime.Primitives.tableNames

/-- Whether the translation unit of `evaluation` defines a C function of a name of `symbols`. -/
def definesSymbol (evaluation : Evaluation) (symbols : List String) : Bool :=
  let identifiers := symbols.map EmitC.LP64ClightContext.sourceIdentifier
  evaluation.lowered.definitions.any fun definition => identifiers.contains definition.1

/-- The operations of the tables whose C functions the translation unit of `evaluation` defines, in the
order of the tables. -/
def tableFunctions (evaluation : Evaluation) : List TableKey :=
  let defined := (evaluation.lowered.stringGlobals ++ evaluation.lowered.definitions).flatMap fun
    | (identifier, .function _) => tableKeys identifier.number
    | _ => []
  if defined.isEmpty then [] else (TableKey.entries.map (·.2)).filter defined.contains

/-- Why the route does not take a module with calls of the tables at the switches `need`: the
translation unit of `evaluation` defines an operation that has no refinement on the route. -/
def undefinedReason? (evaluation : Evaluation) (need : RouteConfig)
    (excluded : List Name := []) : Option String := do
  let key ← (tableFunctions evaluation).find? (!·.supported need excluded)
  return s!"the counted route has no refinement for the calls of {← key.symbol?} beside calls of the \
    tables of standard externs"

/-- Add the theorem `name` that the operations of `tableFunctions` are all that the program `program` of the
input `input` defines (`TableFunctions`). The kernel evaluates the C file once for it, and the claims
about a function and about its initializers use the same theorem. -/
def addTableFunctions (hooks : Module.Hooks) (context : Module.Context) (name : Name) (input program : Expr) :
    TermElabM Unit := do
  let some value ← unfoldDefinition? input | throwError "no input of the counted route{indentExpr input}"
  let whole := if value.isAppOfArity ``Closing.Input.withWords 3 then
      mkAppN (mkConst ``FileAndWords.of_words) value.getAppArgs
    else mkApp2 (mkConst ``FileAndWords.of_file) input (mkApp2 (mkConst ``Eq.refl [1])
      (mkConst ``CompCert.V318.Clight.ProgramInput) (mkApp (mkConst ``Closing.Input.file) input))
  let present := toExpr (tableFunctions context.evaluation)
  -- Evaluate the table lookup on proved literals. This avoids traversing
  -- every bit of a mangled name a second time in the kernel.
  let lowered := context.evaluation.lowered
  let (strings, stringsEq) := Quote.numbersProof (lowered.stringGlobals.map (·.1))
  let (numbers, numbersEq) := Quote.numbersProof (lowered.definitions.map (·.1))
  let proof := mkAppN (mkConst ``TableFunctions.of_numbers) #[input, RunCheck.trueRefl, whole,
    context.evaluationE, ← mkEqRefl context.evaluationE, present, strings, numbers, stringsEq,
    numbersEq, RunCheck.trueRefl]
  discard <| hooks.addTheorem name (mkApp2 (mkConst ``TableFunctions) program present) proof
    s!"The operations of the tables of standard externs whose C functions the program of `{context.f}` \
      defines are among the ones listed (`TableFunctions`)."

/-- `TablesDefined` at other switches `next` and names `omitted`, from the proof `checked` at the switches
`needE` and the names `excluded`, and the theorem `functions` on the program (`addTableFunctions`). -/
def restrictTables (evaluation : Evaluation) (program needE excluded checked functions next omitted : Expr) :
    Expr :=
  mkAppN (mkConst ``TablesDefined.restrict) #[needE, program, excluded, checked, next, omitted,
    mkAppN (mkConst ``TableFunctions.missing)
      #[program, toExpr (tableFunctions evaluation), functions, next, omitted, RunCheck.trueRefl]]

/-- The proof of `TablesDefined need program excluded` for the program `program` of `input`, whose definition
names are distinct by `nodup`, by `TablesDefined.of_functions`. The theorem `functions` gives the operations
that the program defines (`addTableFunctions`). The kernel checks every table with one of them against the
program. The proof for a runtime table is `Verdict.definitionChecks`, whose statement is
`(routeTable kind).Defined program`. -/
def tablesDefined (evaluation : Evaluation) (needE input program nodup excluded functions : Expr) :
    TermElabM Expr := do
  let present := tableFunctions evaluation
  let statement ← inferType (mkConst ``TablesDefined.of_functions)
  let given := #[program, toExpr present, needE, excluded, nodup, functions]
  let .forallE name domain (.forallE _ _ body _) info ← ContractModule.binderAt statement given
    | throwError "`TablesDefined.of_functions` has no premise about every defined operation"
  let holds := Expr.lam name domain (body.lowerLooseBVars 1 1) info
  -- An operation at its place in the list `all`, with its external function.
  let external (rule all : Name) (place : Nat) : TermElabM Expr := do
    let some op := (← Body.listElements (mkConst all))[place]? | throwError "no operation {place} in {all}"
    let mut proof := mkApp3 (mkConst rule) program (mkNatLit place) op
    for _ in [0:2] do
      let .forallE _ type _ _ ← inferType proof | throwError "`{rule}` has no equation"
      let some (_, _, value) := type.eq? | throwError "`{rule}` has no equation"
      proof := mkApp proof (← mkEqRefl value)
    return proof
  let callees ← present.toArray.mapM fun key => match key.table with
    | .array => external ``TableKey.defined_array ``ArrayOp.all key.place
    | .foreign => external ``TableKey.defined_foreign ``foreignCalls key.place
    | _ => return mkConst ``True.intro
  let mut arguments := given.push (Verdict.forallMem domain holds (present.toArray.map toExpr) callees)
  -- A table without an operation in the list, or its own check.
  let either (table : TableName) (type : Expr) (kind : Body.ExternTable) : TermElabM Expr := do
    let_expr Or absent checked := type | throwError "unexpected premise{indentExpr type}"
    if present.any (·.table == table) then
      return mkApp3 (mkConst ``Or.inr) absent checked
        (← Verdict.definitionChecks kind evaluation input program nodup)
    return mkApp3 (mkConst ``Or.inl) absent checked RunCheck.trueRefl
  for (table, kind) in ([(.nat, .nat), (.exact, .exacts)] : List (TableName × Body.ExternTable)) do
    arguments := arguments.push (← either table (← ContractModule.binderAt statement arguments) kind)
  let .forallE name domain body info ← ContractModule.binderAt statement arguments
    | throwError "`TablesDefined.of_functions` has no premise about every runtime table"
  let cases ← RuntimeTable.kinds.toArray.mapM fun kind =>
    either (.fixed kind) (body.instantiate1 (toExpr kind)) (.runtime kind)
  arguments := arguments.push (mkAppN (mkConst ``RuntimeTable.rec [0])
    (#[.lam name domain body info] ++ cases))
  return mkAppN (mkConst ``TablesDefined.of_functions) (arguments.push RunCheck.trueRefl)

end CertiLean.Tactic.Certify.CountedRoute
