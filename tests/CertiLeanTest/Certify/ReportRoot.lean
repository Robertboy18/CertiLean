/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Main

/-! # A local definition for report selection -/

namespace CertiLeanTest.ReportRoot

open Lean CertiLean.Tactic.Certify CertiLeanCertify

inductive Actual (α : Type) where | empty | full (value : α)

set_option genCtorIdx false in
inductive Lookalike where | left | right
unsafe def Lookalike.ctorIdx._impl (value : Lookalike) : Nat := getObjTagNat value
@[implemented_by Lookalike.ctorIdx._impl] def Lookalike.ctorIdx (_ : Lookalike) : Nat := 17

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let safe := ``Actual.ctorIdx
  let impl := ``Actual.ctorIdx._impl
  let spoof := ``Lookalike.ctorIdx
  let other := ``Lookalike.ctorIdx._impl
  let reported (name : Name) := (env.find? name).any (isReported env name)
  unless reported safe && !reported impl && reported spoof && reported other do
    throwError "source- or implementation-name reporting disagrees"
  let scope := Blockers.Scope.of env env (Compiler.LCNF.impureExt.getState env)
  let entry : Entry := {
    name := safe
    implementation? := some impl
    verdict := .rejected { phase := "fixture", reason := "physical blocker inspection" }
    externs := #[]
    others := #[] }
  let some blockers := Blockers.blockers? scope impl | throwError "no implementation body"
  unless blockers.any (fun blocker => blocker.body == impl && blocker.node.contains "getObjTagNat") do
    throwError "no object-tag blocker in the recorded body"
  unless (Blockers.blockers? scope safe).isNone &&
      entry.reportBlockers scope == Blockers.blockersJson (some blockers) &&
      ({ entry with implementation? := none } : Entry).reportBlockers scope == Json.null do
    throwError "wrong physical blocker projection"
  let allAux := unreportedAuxiliaries env scope #[safe, spoof]
  unless !allAux.contains impl && allAux.contains other &&
      !(unreportedAuxiliaries env scope #[safe, spoof, other]).contains other do
    throwError "wrong physical auxiliary inventory"
  let ordinary := #[safe, spoof]
  let requested := #[toString impl, nameText other, toString other, "missing"]
  let candidates := Selection.withHelpers requested env scope ordinary
  unless candidates == (ordinary.push other).qsort nameLt &&
      Selection.withHelpers #[toString impl, "missing"] env scope ordinary == ordinary &&
      !(unreportedAuxiliaries env scope candidates).contains other do
    throwError "wrong selection of compiler bodies"
  let added ← attachCtorIdx env safe impl
  unless !added do throwError "overwrote an existing implementation"
  let accepted ← try attachCtorIdx env spoof other *> pure true catch _ => pure false
  if accepted then throwError "attached a lookalike"
  logInfo "checked safe report, physical blockers, auxiliary inventory and origin guards"

/-! The functions of other modules in the C file of a certificate, and those that certify did not
link, each with the reason. -/

/-- The fields of the JSON report on linked functions, for an entry with these lists. -/
def linkedFields (linked : Array Name) (unlinked : Array (Name × String)) : List (Option Json) :=
  let entry : Entry := {
    name := `f, verdict := .rejected { phase := "fixture", reason := "none" }, externs := #[]
    others := #[], linked, unlinked }
  ["linkedCallees", "unlinkedCallees"].map fun field => ((entry.json false).getObjVal? field).toOption

#guard linkedFields #[] #[] == [none, none]
#guard linkedFields #[`g] #[(`h, "it has no body")] == [
  some (toJson ["g"]),
  some (Json.arr #[Json.mkObj [("name", toJson "h"), ("reason", toJson "it has no body")]])]

inductive Signal where | ready | done

run_cmd Elab.Command.liftCoreM do
  let source ← getEnv
  let domain := ``Signal
  let empty ← mkEmptyEnvironment
  let destination ← withEnv empty do
    addDecl (.defnDecl {
      name := ``Signal.ready, levelParams := [], type := mkSort .one
      value := mkSort .zero, hints := .abbrev, safety := .safe })
    getEnv
  let some inductiveInfo := source.find? domain | throwError "no byte enumeration"
  let options ← getOptions
  let diagnostic (name : Name) : CoreM IO.Error := do
    let error := Kernel.Exception.alreadyDeclared destination.toKernelEnv name
    return IO.userError (← (error.toMessageData options).toString)
  let planned := #[inductiveInfo]
  let collision ← diagnostic ``Signal.ready
  let accept := fun target batch error =>
    byteIndexCopyCollision source source target domain batch options error
  unless ← accept destination planned collision do throwError "missed a constructor collision"
  for (target, batch, error) in [(destination, #[], collision), (empty, planned, collision),
      (source, planned, collision), (destination, planned, ← diagnostic ``Signal.done),
      (destination, planned, IO.userError (runtimeExceptionMark ++ "depth")),
      (destination, planned, IO.userError "unrelated failure")] do
    if ← accept target batch error then throwError "recovered from an unrelated copy failure"

mutual
inductive FirstSignal where | off | on
inductive SecondSignal where | low | high
end

run_cmd Elab.Command.liftCoreM do
  let source ← getEnv
  let some base := source.importEnv? | throwError "missing imported environment"
  for (domain, other) in [(``FirstSignal, ``SecondSignal), (``SecondSignal, ``FirstSignal)] do
    let spec := domain ++ `ctorIdx
    let code := spec ++ `_impl
    let .error (.mutual refused) := missingDependencies source base [spec]
      | throwError "expected a mutual-block refusal for {spec}"
    unless refused == domain && mutualByteIndexRecording source source base spec code domain do
      throwError "missed the recorded implementation of {spec}"
    -- In block mode either root must install both types and the kernel's
    -- constructors in the same order, counting both against the limit.
    let .error (.limit 1) := missingDependencies source base [spec] (limit := 1) (blocks := true)
      | throwError "a mutual block exceeded the copy budget"
    let .ok plan := missingDependencies source base [spec] (blocks := true)
      | throwError "missing block for {spec}"
    let copied ← withEnv base do
      addDependencies source source plan
      getEnv
    for name in [domain, other, spec, other ++ `ctorIdx] do
      let some original := source.find? name | throwError "missing original {name}"
      let some checked := copied.find? name | throwError "missing copy {name}"
      unless sameCopy original checked do throwError "different copy of {name}"
    if mutualByteIndexRecording source base base spec code domain ||
        mutualByteIndexRecording source source source spec code domain ||
        mutualByteIndexRecording source source base spec (other ++ `ctorIdx._impl) domain ||
        mutualByteIndexRecording source source base spec code other then
      throwError "accepted missing, occupied or mismatched declarations for {spec}"

def orderingCode (value : Ordering) : Nat :=
  match value with
  | .lt => 0
  | .eq => 1
  | .gt => 2

/-- Overlapping alternatives give the splitter a body of its own. -/
def lengths (xs ys : List Nat) : Nat :=
  match xs, ys with
  | [], rest | rest, [] => rest.length
  | _ :: _, _ :: _ => 0

run_meta
  let body := (← Meta.Match.getEquationsFor ``lengths.match_1).splitterName
  let matcher := ``orderingCode.match_1
  let localAlias := (← Meta.Match.getEquationsFor matcher).splitterName
  let importedMatcher := ``Array.compareLex.match_1
  let importedAlias := (← Meta.Match.getEquationsFor importedMatcher).splitterName
  let env ← getEnv
  let reported (env : Environment) (name : Name) := (env.find? name).any (isReported env name)
  unless Meta.isMatcherCore env matcher && !Meta.isMatcherCore env localAlias &&
      env.constants.map₂.contains matcher && env.constants.map₂.contains localAlias &&
      (Compiler.LCNF.impureExt.getState env).contains localAlias do
    throwError "expected a locally emitted alias of a local matcher"
  unless !env.constants.map₂.contains importedMatcher && Meta.isMatcherCore env importedMatcher do
    throwError "expected an imported matcher"
  unless (env.find? body).any (fun i => i.value?.any (fun v => !v.isConst)) &&
      reported env body do
    throwError "expected a separately compiled splitter with its own body"
  let withoutCode := Compiler.LCNF.impureExt.modifyState env (·.erase localAlias)
  unless reported env localAlias && !reported env matcher && !reported env importedAlias &&
      !reported withoutCode localAlias do
    throwError "the splitter report does not distinguish local code from an imported matcher or missing code"

-- What a shard says of all functions of its module. The digest is the one that audit/corpus/test_join_shards.py
-- expects of the script that joins the shards.
#guard (Selection.roster #[`f, .str `Nat "a b", .str (.num `μ 7) "x"]).compress ==
  "{\"digest\":\"15864856598250956333\",\"number\":3}"

end CertiLeanTest.ReportRoot
