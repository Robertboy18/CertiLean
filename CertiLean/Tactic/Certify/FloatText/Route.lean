/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Tactic.Certify.CheckedTable.HeaderProof
public meta import CertiLean.Tactic.Certify.CheckedTable.WithTables
public import CertiLean.Tactic.Certify.FloatText.Endpoint

/-!
# Generating a counted proof for callers of the floating-point formatters

The two operations are identified by their Lean declarations. The file
chooses the C declarations it contains. No other function, including a
caller or a helper in the same file, acquires an external contract.
-/

public meta section

namespace CertiLean.Tactic.Certify.TableRoute

open Lean Elab Meta Compiler.LCNF
open Lean.Elab.Term (TermElabM)
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd
open CertiLean.Tactic.Header.Inline

/-- Only these declarations receive formatter witnesses. -/
def floatFormatOp? (name : Name) : Option Expr :=
  if name == ``Float.toString then some (mkConst ``Floats.Format.double)
  else if name == ``Float32.toString then some (mkConst ``Floats.Format.single)
  else none

/-- Check the actual declarations at all choices of the formatters.
The prototypes do not depend on their answers. -/
private def addLinked (hooks : Module.Hooks) (ns : Name) (program a : Expr) :
    TermElabM Expr := do
  let goal := mkApp2 (mkConst ``FloatText.Matches) program a
  let some check ← unfoldDefinition? goal | throwError "expected formatter prototype equalities"
  let proof := mkApp3 (mkConst ``FloatText.linked_of_check) program a (← Calls.reflProof check)
  let body ← mkLambdaFVars #[a] proof
  let name := ns ++ `linked
  discard <| hooks.addTheorem name (← inferType body) body
    "The file declares the selected formatters at their LP64 prototypes."
  return mkConst name

/-- Generate the root's reached-memory theorem at every relation of
foreign answers, every formatter pair and every base runtime implementing
the contracts selected for this file. -/
def checkFloatText (hooks : Module.Hooks) (ctx : Module.Context) (ns : Name)
    (recording : Recording) (input : Expr) : TermElabM (Expr × Prepared) := do
  let op := mkConst ``Floats.Format
  -- The header defines lean_string_length, a read of the array table.
  let p ← prepare hooks ctx ns recording input op floatFormatOp? (fun need => { need with arrays := true }) false
  let program := mkApp (mkConst ``Closing.Input.program) input
  let used := mkApp3 (mkConst ``CheckedTable.enabled) op program (mkConst ``FloatText.symbol)
  let defined ← p.addDefined hooks ctx ns
  let need := mkApp2 (mkConst ``CheckedTable.File.need) input p.file
  let switches := CountedRoute.needsOf ctx.evaluation p.targets.selected.plan.bodies
  let form := if switches.scalars then CountedRoute.ScalarForm.filled else .unread
  withLocalDeclD `gives Answers.typeE fun gives =>
  withLocalDeclD `formatters (mkConst ``FloatText.Answers) fun a => do
    let table := mkApp (mkConst ``FloatText.table) a
    let bindings := mkApp2 (mkConst ``FloatText.bindings) a used
    let entries := mkApp2 (mkConst ``FloatText.entries) a used
    let linked ← addLinked hooks ns program a
    let layout ← p.addLayout hooks ns #[a] table (mkConst ``Floats.Format.all)
      (mkConst ``FloatText.all) (mkConst ``FloatText.disjoint)
    let bodies ← p.addBodies hooks ns #[a] table bindings (some p.application)
    let externs := mkApp (mkConst ``Source.Model.Externs.tables) gives
    let asked ← Answers.appended #[p.targets.askedE, entries]
    Answers.withRuntime program externs asked fun rt => do
      let (tables, map) ← p.headerProof rt gives defined
      let valueType ← mkArrow (mkConst ``Name) (mkConst ``SourceValue)
      let codeType ← mkArrow (mkConst ``Name) (mkConst ``Value)
      withLocalDeclD `value valueType fun value => do
        let cells := mkApp3 (mkConst ``CheckedTable.File.TypedCells) input p.file value
        let some typedType ← unfoldDefinition? cells | throwError "expected recorded once cells"
        withLocalDeclD `typed typedType fun typed =>
        withLocalDeclD `codes codeType fun codes => do
          let warm := mkApp3 (mkConst ``CheckedTable.File.warm) input p.file value
          let (held, premise) := form.premise need program warm
          let run := mkAppN (mkConst ``FloatText.warmRuns)
            #[input, p.file, input, a, used, value, gives, rt.base, RunCheck.trueRefl, codes,
              mkApp3 layout a value typed, mkApp2 bodies a value, mkApp linked a,
              rt.fact ``RouteRuntime.layers, ← rt.contracts entries, tables, map,
              CountedRoute.falseE, ← p.firstMem, ← p.lookup]
          let args := #[gives, a, rt.base, rt.proof, value, typed, codes]
          let verified := ns ++ `verified
          let type := mkApp4 (mkConst ``FloatText.Verified) input p.file input p.targets.askedE
          discard <| hooks.addTheorem verified type (← mkLambdaFVars args run)
            "The formatter caller is valid at every typed assignment of its stored values."
          let proof := mkAppN (mkConst ``FloatText.Verified.reached)
            #[input, p.file, input, a, value, gives, rt.base, codes, p.targets.askedE,
              mkConst verified, rt.proof, typed, held.beta #[codes], premise.beta #[codes]]
          let body ← mkLambdaFVars args proof
          let name := ns ++ `refines
          discard <| hooks.addTheorem name (← inferType body) body
            "Every typed execution runs at the emitted Clight function from reached memories \
             with the warm statics and once cells. Both floating-point formatters are external \
             with the given answers and the common spelling of NaN."
          return (mkConst name, p)

/-- Use the tables left by the actual stores in the formatter call. -/
def formatterStep (p : Prepared) (ns : Name) (_init more _ids : Expr) : MetaM Expr := do
  return mkAppN (mkConst ``FloatText.Verified.afterTied)
    #[p.first, p.file, p.first, p.targets.askedE, mkConst (ns ++ `verified),
      more, ← p.coversFile more]

end CertiLean.Tactic.Certify.TableRoute
