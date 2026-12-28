/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.Tactic.Certify.CheckedTable.HeaderProof
public meta import CertiLean.Tactic.Certify.CheckedTable.WithTables
public import CertiLean.Tactic.Certify.Directory.Codes

/-!
# Certifying callers of the directory reader

Only the borrowed path operation receives a new contract. Ordinary header
calls, table calls and applications are checked at the same program. The
actual bodies decide whether callback premises are necessary.
-/

public meta section

namespace CertiLean.Tactic.Certify.TableRoute

open Lean Elab Meta Compiler.LCNF
open Lean.Elab.Term (TermElabM)
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd

/-- Only the directory extern selects the extra table. -/
def directoryOp? (name : Name) : Option Expr :=
  if name == ``System.FilePath.readDir then some (mkConst ``Unit.unit) else none

/-- Check the directory prototype and availability of the ordinary string
and array invariants against the actual program and configuration. -/
private def addDirectoryLinks (hooks : Module.Hooks) (ns : Name) (program need : Expr) :
    TermElabM Expr := do
  let goal := mkApp (mkConst ``DirectoryRead.Matches) program
  let some check ← unfoldDefinition? goal | throwError "expected the directory prototype check"
  let proof := mkApp5 (mkConst ``DirectoryRead.linked_of_check) program need
    (← Calls.reflProof check) RunCheck.trueRefl RunCheck.trueRefl
  let name := ns ++ `linked
  discard <| hooks.addTheorem name (mkApp2 (mkConst ``DirectoryRead.Linked) program need) proof
    "The file declares the borrowed directory reader and carries the string and array invariants."
  return mkConst name

/-- Check the pointer and callback premises at the same answer relation and
runtime as the body. Neither premise is added to the first-order route. -/
private def withDirectoryCallbacks (partialProof : Expr)
    (body : Array Expr → Expr → TermElabM Expr) : TermElabM Expr := do
  let .forallE _ ptrType _ _ ← inferType partialProof
    | throwError "expected the program's code pointers"
  withLocalDeclD `pointers ptrType fun pointers => do
    let proof := mkApp partialProof pointers
    let .forallE _ callbackType _ _ ← inferType proof
      | throwError "expected the callback premise"
    withLocalDeclD `callbacks callbackType fun callbacks =>
      body #[pointers, callbacks] (mkApp proof callbacks)

/-- Apply the same checked bodies to every graph over the original warm
globals. Abstract the ordinary function map over the slot and answers. -/
private def addDirectoryGraphs (p : Prepared) (hooks : Module.Hooks) (ns : Name)
    (gives slot layout bodies linked : Expr) (rt : Answers.Runtime) (tables map : Expr) :
    TermElabM Unit := do
  let maps ← mkLambdaFVars #[gives, slot, rt.base, rt.proof] (← mkAppM ``And.intro #[tables, map])
  let file := #[p.first, p.file, p.first, p.targets.askedE]
  let valid := mkAppN (mkConst ``DirectoryRead.Verified.mk)
    (file ++ #[RunCheck.trueRefl, layout, bodies, linked, maps, ← p.firstMem, ← p.lookup])
  let checked := ns ++ `verified
  discard <| hooks.addTheorem checked (mkAppN (mkConst ``DirectoryRead.Verified) file) valid
    "The same checked member, tables and runtime links apply to each possible caller graph."
  let proof := mkAppN (mkConst ``DirectoryRead.Verified.graphRuns) (file.push (mkConst checked))
  discard <| hooks.addTheorem (ns ++ `refines_graph)
    (mkAppN (mkConst ``DirectoryRead.GraphRuns) file) proof
    "From the file's held warm heap, construct the persistent runtime array and every \
     argument graph. The directory calls use its actual slot and the given foreign answers."

/-- Publish a reached-memory theorem for the selected member. The additional
slot is the program's fixed empty-array root. Directory results are arbitrary
permitted foreign answers, with ordinary callback premises at closure calls. -/
private def publishDirectory (p : Prepared) (hooks : Module.Hooks) (ctx : Module.Context)
    (ns : Name) (input : Expr) : TermElabM Expr := do
  let program := mkApp (mkConst ``Closing.Input.program) input
  let need := mkApp2 (mkConst ``CheckedTable.File.need) input p.file
  let switches := CountedRoute.needsOf ctx.evaluation p.targets.selected.plan.bodies
  let form := if switches.scalars then CountedRoute.ScalarForm.filled else .unread
  let linked ← addDirectoryLinks hooks ns program need
  let defined ← p.addDefined hooks ctx ns
  withLocalDeclD `gives Answers.typeE fun gives =>
  withLocalDeclD `root (mkConst ``SourceAddress) fun root =>
  withLocalDeclD `slot (mkConst ``Block) fun slot => do
    let table := mkApp2 (mkConst ``Source.Model.DirectoryRead.full) root gives
    let entries := mkApp2 (mkConst ``DirectoryRead.entries) slot gives
    let layout ← p.addLayout hooks ns #[root, gives] table (mkConst ``DirectoryRead.operations)
      (mkConst ``DirectoryRead.all) (mkApp2 (mkConst ``DirectoryRead.separateTables) root gives)
    let bodies ← p.addBodies hooks ns #[root, gives] table (mkConst ``DirectoryRead.bindings)
    let externs := mkApp (mkConst ``Source.Model.Externs.tables) gives
    let asked ← Answers.appended #[p.targets.askedE, entries]
    Answers.withRuntime program externs asked fun rt => do
      let (tables, map) ← p.headerProof rt gives defined
      addDirectoryGraphs p hooks ns gives slot layout bodies linked rt tables map
      let valueType ← mkArrow (mkConst ``Name) (mkConst ``SourceValue)
      let codeType ← mkArrow (mkConst ``Name) (mkConst ``Value)
      withLocalDeclD `value valueType fun value => do
        let cells := mkApp3 (mkConst ``CheckedTable.File.TypedCells) input p.file value
        let some typedType ← unfoldDefinition? cells | throwError "expected the recorded once cells"
        withLocalDeclD `typed typedType fun typed =>
        withLocalDeclD `codes codeType fun codes => do
          let warm := mkApp3 (mkConst ``CheckedTable.File.warm) input p.file value
          let (held, premise) := form.premise need program warm
          let before := #[input, p.file, input, root, slot, value, gives, rt.base,
            RunCheck.trueRefl, codes]
          let checked := mkApp4 layout root gives value typed
          let rules := mkApp3 bodies root gives value
          let runtime := #[linked, rt.fact ``RouteRuntime.layers, ← rt.contracts entries, tables, map]
          let finish (extra : Array Expr) (proof : Expr) : TermElabM Expr := do
            let term := mkApp4 proof (← p.firstMem) (← p.lookup)
              (held.beta #[codes]) (premise.beta #[codes])
            let body ← mkLambdaFVars
              (#[gives, root, slot, rt.base, rt.proof, value, typed, codes] ++ extra) term
            let name := ns ++ `refines
            discard <| hooks.addTheorem name (← inferType body) body
              "The emitted function runs on reached memories with the warm values and the fixed \
               empty-array slot. Directory calls use the given foreign answers."
            return mkConst name
          if !switches.closures then
            return ← finish #[] (mkAppN (mkConst ``DirectoryRead.reached)
              (before ++ #[checked, mkApp rules p.application] ++ runtime ++ #[CountedRoute.falseE]))
          withLocalDeclD `calls (mkConst ``SourceCalls) fun calls =>
          withLocalDeclD `depth (mkConst ``Nat) fun depth => do
            let app := mkApp (mkConst ``MatchedApplyClosure) calls
            let proof := mkAppN (mkConst ``DirectoryRead.reachedWithCallbacks)
              (before ++ #[calls, depth, checked, mkApp rules app] ++ runtime)
            withDirectoryCallbacks proof fun hyps => finish (#[calls, depth] ++ hyps)

/-- Keep the prepared file for a later initialization proof, together
with the checked theorem for a reached directory call. -/
def checkDirectory (hooks : Module.Hooks) (ctx : Module.Context) (ns : Name)
    (recording : Recording) (input : Expr) : TermElabM (Expr × Prepared) := do
  let p ← prepare hooks ctx ns recording input (mkConst ``Unit) directoryOp?
    (fun need => {need with arrays := true}) false
  return (← publishDirectory p hooks ctx ns input, p)

/-- The reached claim when the caller already supplies all warm data. -/
def addDirectory (hooks : Module.Hooks) (ctx : Module.Context) (ns : Name)
    (recording : Recording) (input : Expr) : TermElabM Expr :=
  (·.1) <$> checkDirectory hooks ctx ns recording input

/-- Project the initialized tie to the checked reader. The general map
from initialization supplies the proof of the input side of this step. -/
def directoryStep (p : Prepared) (ns : Name) (_init more ids : Expr) : MetaM Expr :=
  p.readerStep ns ``DirectoryRead.Verified.afterTied more ids

/-- A closure-bearing startup fixes the code map used for every extension. -/
def directoryAtCodes (p : Prepared) (ns : Name) (more ids : Expr) : MetaM Expr :=
  p.readerStep ns ``DirectoryRead.Verified.afterCodes more ids

end CertiLean.Tactic.Certify.TableRoute
