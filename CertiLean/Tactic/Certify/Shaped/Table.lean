/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.TableTyped
public import CertiLean.Tactic.Certify.Contract.Shaped

/-!
# The table-typed claim of the shaped route

The shaped route (`Shaped.certify?`) states the typed claim `f.certified.typed` of its claim over a
type context (`Shaped.typedClaim?`, `TypeContext.Covers`), which gives each parameter with a shape
only the layouts of the constructors of its type: a parameter with the tree shape, such as the
list a self tail call walks down, is not covered, and the claim keeps `ParametersShaped entry`.

`certify?` is the shaped route with, when it states no typed claim of the claim of one declaration
or of a module, the typed claim over a type table instead (`ContractShaped.tableClaim?`):

* `tableParameters?`: the locals with a shape of the claim (the discriminant of its object `cases`
  on a parameter, `Shaped.Candidate.others` and the locals of the tree shape
  `Shaped.Candidate.trees`), each once with its inductive type;
* `f.certified.table`, `f.certified.types`, `f.certified.table_constructors_<i>`,
  `f.certified.types_covers` and `f.certified.typed`: `TableTypedModuleCallRefines`
  (`ShapedCallRefines.tableTyped`, `ShapedModuleCallRefines.tableTyped`), or on the counted route
  `CountedTableTypedCallRefines` or `CountedTableTypedModuleCallRefines`
  (`CountedShapedCallRefines.tableTyped`, `CountedShapedModuleCallRefines.tableTyped`), from
  arguments of their types (`ParametersOfTypes`) with no shape premise.
-/

public meta section

namespace CertiLean.Tactic.Certify.ShapedTable

open Lean Meta Elab Term
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap

/-- The locals with a shape of the claim of the shaped route for `candidate`, each once with its
inductive type: the discriminant of its object `cases` when it is on a parameter
(`Shaped.Candidate.claimed` is empty) and the locals of the tree shape (`Shaped.Candidate.trees`),
at the type of `ContractShaped.treeType?`, and the locals of `Shaped.Candidate.others` at theirs;
for a candidate with no constructors (a module whose object `cases` is in the body of a member,
which `f` passes its parameters to), the locals of `Shaped.Candidate.others` alone; `none` for a
candidate with field shapes or path claims, or when the runtime represents one of the types in its
own way (`Lean.Compiler.LCNF.isRuntimeBuiltinType`). -/
def tableParameters? (candidate : Shaped.Candidate) : MetaM (Option (List (FVarId × Name))) := do
  unless candidate.claimed.isEmpty && candidate.fields.isEmpty do return none
  let others := candidate.others.map fun (localId, otherType, _) => (localId, otherType)
  let typeName? ← ContractShaped.treeType? candidate
  if typeName?.isNone && !(candidate.constructors.isEmpty && candidate.treeEntries.isEmpty &&
      candidate.objectShapes.isEmpty && !others.isEmpty) then
    return none
  let entries : List (FVarId × Name) := match typeName? with
    | some typeName =>
        (candidate.discriminant, typeName) :: candidate.trees.map (·.1, typeName) ++ others
    | none => others
  let mut typed : Array (FVarId × Name) := #[]
  for (localId, localType) in entries do
    if typed.any (·.1 == localId) then continue
    if isRuntimeBuiltinType localType then return none
    typed := typed.push (localId, localType)
  return some typed.toList

/-- The theorem that gives the table-typed claim from the claim `refinesType` of the shaped route,
with the head of the table-typed claim and the text of its run: `ShapedCallRefines.tableTyped`,
`ShapedModuleCallRefines.tableTyped`, `CountedShapedCallRefines.tableTyped` or
`CountedShapedModuleCallRefines.tableTyped`; `none` for another claim. -/
def tableTheorem? (refinesType : Expr) : Option (Name × String × String) :=
  let fn := refinesType.getAppFn
  let size := refinesType.getAppNumArgs
  let run := "`CountedClightCallRun` at headroom `0` from every caller memory with `CountsReady 0`"
  if fn.isConstOf ``ShapedCallRefines && size == 8 then
    some (``ShapedCallRefines.tableTyped, "TableTypedModuleCallRefines", "`ClightCallRun`")
  else if fn.isConstOf ``ShapedModuleCallRefines && size == 9 then
    some (``ShapedModuleCallRefines.tableTyped, "TableTypedModuleCallRefines", "`ClightCallRun`")
  else if fn.isConstOf ``CountedShapedCallRefines && size == 8 then
    some (``CountedShapedCallRefines.tableTyped, "CountedTableTypedCallRefines", run)
  else if fn.isConstOf ``CountedShapedModuleCallRefines && size == 9 then
    some (``CountedShapedModuleCallRefines.tableTyped, "CountedTableTypedModuleCallRefines", run)
  else none

/-- The table-typed claim `f.certified.typed` of the claim `refinesName` of `f` on the shaped route,
at its declaration `declarationE` and the locals `typed` with their inductive types: the theorem
of `tableTheorem?` for the head of the claim, by `ContractShaped.tableClaim?` at the shape context
of the claim. Its result: the names of `f.certified.typed` and `f.certified.types` and the theorems
with the kernel's heartbeats of each; `none`, with the environment restored, for a claim of
another head or when `tableClaim?` fails. -/
def tableTyped? (hooks : Module.Hooks) (f refinesName : Name) (declarationE : Expr)
    (typed : List (FVarId × Name)) : TermElabM (Option (Name × Name × Array (Name × Nat))) := do
  let some info := (← getEnv).find? refinesName | return none
  let refinesType := info.type.consumeMData
  let some (theoremName, typedHead, runText) := tableTheorem? refinesType | return none
  let ns := certileanNamespace (← getEnv) f
  let arguments := refinesType.getAppArgs
  ContractShaped.tableClaim? hooks f ns refinesName arguments[4]! declarationE typed
    (fun table types covers =>
      mkAppN (mkConst theoremName) (arguments ++ #[table, types, covers, mkConst refinesName]))
    fun typesName coversName =>
      s!"The typed claim of `{f}` (`{typedHead}`, compiler IR → C refinement): every terminating run of the \
        body `{ns ++ `code}` from arguments of the parameter types, those of the parameters of \
        `{typesName}` values of their types {typed.map (·.2)} of the type table \
        (`ParametersOfTypes`), is a {runText} of `{ns ++ `function}` whose result has the \
        generated type of the declaration's result type (`{theoremName}` of `{refinesName}` on \
        `{coversName}`)."

/-- The shaped route for `f` (`Shaped.certify?`), with the table-typed claim of its claim
(`tableTyped?` at `tableParameters?`) when it states no typed claim for the claim of one
declaration or of a module (`Shaped.Context.ns?` is `none`). -/
def certify? (hooks : Module.Hooks) (context : Shaped.Context) :
    TermElabM (Option Shaped.Outcome) := do
  let some outcome ← Shaped.certify? hooks context | return none
  if outcome.typed?.isSome || context.ns?.isSome then return some outcome
  let some typed ← tableParameters? context.candidate | return some outcome
  let some (typedName, typesName, theorems) ←
      tableTyped? hooks context.f context.refinesName context.declarationE typed
    | return some outcome
  return some { outcome with
    typed? := some (typedName, typesName), theorems := outcome.theorems ++ theorems }

end CertiLean.Tactic.Certify.ShapedTable
