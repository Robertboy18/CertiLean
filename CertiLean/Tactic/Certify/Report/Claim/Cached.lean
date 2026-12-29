/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Report.Claim.Scopes
public import CertiLean.EndToEnd.Evaluation.Cached.LeanData
public import CertiLean.Tactic.Certify.Cached.StorageRead

/-! # Recognizing source-level object getters and their initializer runtime -/

public meta section

namespace CertiLeanCertify

open Lean CertiLean.EndToEnd CertiLean.Tactic.Certify

/-- The warm object theorem names this function, its actual read and
replay, and a decoder at the root. Some replays bind foreign answers. -/
def cachedWarm (function : Name) (type : Expr) : Bool := Id.run do
  let ns := function ++ `certified
  let mut replay := mkConst (ns ++ `cached_replay)
  if type.isForall then
    unless Answers.quantified type && !type.bindingBody!.isForall do return false
    replay := mkApp replay (mkBVar 0)
  let body := type.getForallBody
  unless body.isAppOfArity ``Cached.WarmTotal 6 do return false
  let args := body.getAppArgs
  let decoder := args[4]!
  return args[0]! == mkConst (ns ++ `input) && args[2]! == replay &&
    args[3]! == mkConst (ns ++ `cached_read) && args[5]! == mkConst function &&
    ((args[1]!.isConstOf ``Lean.Syntax && decoder.isAppOfArity ``Cached.syntaxValue 2) ||
     (args[1]!.isConstOf ``Lean.ParserDescr && decoder.isAppOfArity ``Cached.parser 2)) &&
    decoder.appArg!.isAppOfArity ``List.nil 1

/-- Verify the answer and runtime binders, the linked read and decoder,
and the order and identifiers in the actual initializer certificate.
The base runtime is the second-last binder in the conclusion. -/
def cachedInitialization? (env : Environment) (type : Expr) : Option (Name × CountedRuntime) := do
  let answers := Answers.quantified type
  let outer := if answers then type.bindingBody! else type
  let (program, externs, asked, conclusion) ← Answers.overRuntimes? outer
  guard (conclusion.isAppOfArity ``Cached.Initialized 9)
  let args := conclusion.getAppArgs
  let function ← args[8]!.constName?
  let ns := function ++ `certified
  let stored := ns ++ `stored
  let input := mkConst (stored ++ `input)
  guard (program == mkConst (stored ++ `program) && args[0]! == input &&
    args[2]! == mkConst (stored ++ `cached_read) && args[3]! == mkBVar 1 &&
    args[5]! == mkConst (stored ++ `once_inits))
  let premise := outer.bindingBody!.bindingDomain!
  let expected := if answers then
      mkApp (mkConst ``CertiLean.Source.Model.Externs.tables) (mkBVar 1)
    else mkConst ``CertiLean.Source.Model.Externs.none
  guard (externs == expected && premise.getArg! 1 == mkBVar 0)
  let .thmInfo warm ← env.find? (ns ++ `total_warm) | none
  guard (cachedWarm function warm.type && Answers.quantified warm.type == answers)
  let reader := warm.type.getForallBody.getAppArgs
  guard (args[1]! == reader[2]!.liftLooseBVars 0 2 &&
    args[6]! == reader[1]! && args[7]! == reader[4]!)
  let .thmInfo ready ← env.find? (stored ++ `cached_ready) | none
  guard (Answers.quantified ready.type == answers)
  let binders := if answers then ready.type.bindingBody! else ready.type
  let (_, _, _, body) ← Answers.overRuntimes? binders
  guard (binders.bindingBody!.bindingDomain! == premise && body.isAppOfArity ``OrderedRuns 14)
  let checked := body.getAppArgs
  guard (checked[0]! == args[3]! && checked[1]! == mkApp (mkConst ``Closing.Input.program) input &&
    checked[8]! == args[4]! && checked[9]! == args[5]! && checked[13]!.isConstOf ``Cached.retained)
  return (function, ← CountedRuntime.of? asked externs)

/-- Count only the exact startup and getter claims added in this decision. -/
def claimTotalAfterCells? (env : Environment) (function : Name) (added : Array Name) : Option Name := do
  let ns := function ++ `certified
  let claim := ns ++ `total_after_cells
  guard ([claim, ns ++ `total_warm, ns ++ `stored.cached_ready].all added.contains)
  let .thmInfo info ← env.find? claim | none
  let (name, _) ← cachedInitialization? env info.type
  guard (name == function)
  return claim

end CertiLeanCertify
