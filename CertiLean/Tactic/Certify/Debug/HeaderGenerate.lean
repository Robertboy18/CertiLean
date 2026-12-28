/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Tactic.Certify.CheckedTable.HeaderProof
public meta import CertiLean.Tactic.Certify.CheckedTable.WithTables
public meta import CertiLean.Tactic.Certify.Debug.ThunkGenerate
public import CertiLean.Tactic.Certify.Debug.HeaderFile

/-!
# Certifying readers of stored values that call a checked sleep wrapper

The lookup of each function uses the selected header map. Its premises
are supplied by the model's data layer and its selected contracts. The
direct source callback and both of its compiled functions are checked
independently in this same translation unit.
-/

public meta section

namespace CertiLean.Tactic.Certify.TableRoute

open Lean Elab Meta Compiler.LCNF
open Lean.Elab.Term (TermElabM)
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd

/-- Produce the ordinary header map with arithmetic and conversion
contracts over a trace that retains the debug events. -/
private def debugMap (p : Prepared) (program ready : Expr) : MetaM Expr :=
  withLocalDeclD `gives Answers.typeE fun gives => do
    let asked := p.targets.askedE
    let base := mkApp2 (mkConst ``Debug.Header.base) program asked
    let term := fun name => mkApp4 (mkConst name) program gives base asked
    let part := fun sub => mkAppM ``Debug.Header.part #[program, gives, base, asked, sub]
    let facts : CountedRoute.MapFacts := {
      base := term ``Debug.Header.model
      isScalar := term ``Debug.Header.isScalar
      refCount := term ``Debug.Header.refCount
      part
      registry := do part (← Answers.subsetE (mkConst ``Contract.registry) asked) }
    let need := mkApp2 (mkConst ``CheckedTable.File.need) p.first p.file
    let excluded := mkApp2 (mkConst ``CheckedTable.File.excluded) p.first p.file
    let (proof, _) ← p.targets.routeFunctionsAt facts need gives excluded
      (mkApp ready gives) (← p.targets.notExtern)
    mkLambdaFVars #[gives] proof

/-- Select a file whose only local application is the one in the checked
timer helper. Other combinations retain their own callback obligations. -/
private def timer (ctx : Module.Context) : MetaM (Decl .impure) := do
  let decls := CountedRoute.declarationsOf ctx.evaluation ctx.members
  let contains (d : Decl .impure) (test : LetValue .impure → Bool) :=
    match d.value with
    | .code body => CountedRoute.anyNode (fun
      | .let d _ => test d.value
      | _ => false) body
    | _ => false
  if decls.any (fun d => contains d fun
      | .fvar .. | .fap ``dbgStackTrace _ => true
      | _ => false) then
    throwError "the file has an application outside its sleep implementation"
  let [host] := decls.filter (fun d => contains d fun
    | .fap ``dbgSleep _ => true
    | _ => false)
    | throwError "expected one sleep implementation in the file"
  return host

/-- Record the complete kernel proof for the warm caller and its helper. -/
def checkStaticDebug (p : Prepared) (hooks : Module.Hooks) (ctx : Module.Context)
    (ns : Name) (recording : Recording) (program layout defined linked : Expr) :
    TermElabM Expr := do
  let wrapper ← timer ctx
  let some index := p.members.findIdx? (·.name == wrapper.name)
    | throwError "the timer helper is absent from the checked module"
  let some host := p.members[index]? | throwError "missing sleep implementation"
  let some thunk ← checkThunk? p hooks ctx ns recording host.input wrapper
    | throwError "expected a checked local timer continuation"
  let code := ns ++ `sleepCode
  let asked := p.targets.askedE
  hooks.addDefinition code (mkConst ``Debug.Header.SleepCode)
    (mkApp4 (mkConst ``Debug.Header.SleepCode.mk) host.input thunk.outer thunk.inner asked)
    "The sleep wrapper, forwarding closure and selected arithmetic contracts."
  let claim ← inferType thunk.verified
  unless claim.isAppOfArity ``HeaderRouteModuleCallRefines 9 do
    throwError "expected the counted callback module"
  let selected := claim.appArg!
  let (_, available) ← finishChecks <| mkAppN (mkConst ``Debug.Thunk.available)
    #[p.first, p.file, thunk.outer, thunk.inner, selected, thunk.function, thunk.verified]
  let ready := mkAppN (mkConst ``Debug.Header.unit)
    #[p.first, p.file, asked, defined, CountedRoute.falseE, RunCheck.trueRefl]
  let map ← debugMap p program ready
  let bindings := mkApp (mkConst ``Debug.bindings) (mkApp (mkConst ``Debug.enabled) program)
  let bodies ← withLocalDeclD `apply (mkConst ``CheckedTable.Application) fun apply =>
    p.addBodies hooks ns #[apply] (mkApp (mkConst ``Debug.table) apply) bindings (some apply)
  let inputs := p.members.toList.map (·.input)
  let proof := mkAppN (mkConst ``Debug.Header.certify)
    #[p.first, p.file, p.first, mkConst code, RunCheck.trueRefl, RunCheck.trueRefl, layout, bodies,
      linked, ready, map, ← p.firstMem, ← p.lookup, ← Module.memAt (mkConst ``Closing.Input) inputs index,
      thunk.function, thunk.returns, selected, ← Answers.subsetE selected asked, available]
  let name := ns ++ `refines
  discard <| hooks.addTheorem name (← inferType proof) proof
    "The counted warm call uses the checked local sleep implementation and both callback bodies."
  return mkConst name

/-- The source replay and stores leave every cell required by the reader. -/
def debugStep (p : Prepared) (ns : Name) (_init more _ids : Expr) : MetaM Expr := do
  return mkAppN (mkConst ``Debug.Header.Runs.afterTied)
    #[p.first, p.file, p.first, mkConst (ns ++ `sleepCode), mkConst (ns ++ `refines),
      more, ← p.coversFile more]

end CertiLean.Tactic.Certify.TableRoute
