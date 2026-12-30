/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLeanCertify.Statement

/-!
# Rechecking callers with a saved search order

A caller can leave imports as obligations or check the bodies it calls directly.
Keep only the search order from a module or selection report. No declaration, proof,
runtime premise or audit result crosses from the report to the new environment.
-/

public meta section

namespace CertiLeanCertify

open Lean

/-- Which part of the call graph to check first. -/
inductive RecordingChoice where
  /-- Leave imports as typed obligations. -/
  | direct
  /-- Resolve local forward declarations implemented by exported Lean definitions. -/
  | exports
  /-- Try linking callees from the other modules too. -/
  | linked
  /-- Keep the caller and prototypes for targets used only as addresses. -/
  | reader
  /-- Construct the reader after linking the functions of other modules. -/
  | linkedReader
  /-- Check the local reader, then try to discharge its initializer obligations by linking. -/
  | initializedReader
  deriving BEq

/-- The keys are arrays of name components, as in `Baseline`. -/
abbrev ProofPlan := Std.HashMap String RecordingChoice

/-- A reader may retain both a local decision and its linked initializer.
Only use decisions that name emitted theorems. A plain import proof has one claim. -/
private def choice? (row : Json) : Option RecordingChoice := do
  guard (row.getObjValD "status" == .str "certified" && row.getObjValD "total" == .null)
  let theorems ← (row.getObjValAs? (Array String) "theorems").toOption
  let decisions ← ((row.getObjValD "work").getObjVal? "decisions" >>= Json.getArr?).toOption
  let kept := decisions.filter (·.getObjValD "kept" == .bool true)
  if row.getObjValD "fragment" == .str "contract" then
    let listed := (row.getObjValD "listedClaims").getArr?.toOption.getD #[]
    for d in kept do
      let name ← (d.getObjValAs? String "theorem").toOption
      guard (theorems.contains name || listed.any fun c => c.getObjValD "theorem" == .str name)
    -- An initializer can replace the reader's primary claim while retaining the
    -- unlinked claims beside it. Rebuild both halves in that order.
    if let #[first, second] := kept then
      guard (first.getObjValD "decision" == .str "last passes" &&
        second.getObjValD "decision" == .str "linked initializer section" &&
        first.getObjValD "theorem" != second.getObjValD "theorem" &&
        (row.getObjValD "bridge" == .str "linked-closure-section" ||
         row.getObjValD "bridge" == .str "linked-closure-section-adapted"))
      return .initializedReader
    let #[d] := kept | none
    match row.getObjValD "bridge", d.getObjValD "decision" with
    | .str "closure-section", .str "last passes" => return .reader
    | .str "linked-adapted", .str "last passes" =>
      -- A failed link can precede a local retry. The retained decision
      -- identifies which recording to reconstruct.
      guard (decisions.any fun prior =>
        prior.getObjValD "decision" == .str "linked last passes" &&
        prior.getObjValD "kept" == .bool false)
      return .reader
    | .str "linked-closure-section", .str "linked last passes"
    | .str "linked-closure-section-adapted", .str "linked last passes" => return .linkedReader
    | _, _ => none
  let #[d] := kept | none
  let name ← (d.getObjValAs? String "theorem").toOption
  guard (row.getObjValD "fragment" == .str "imports" && theorems == #[name])
  match d.getObjValD "decision" with
  | .str "local exports" => some .exports
  | .str "separate imports" =>
    if row.getObjValD "linkedCallees" == .null then some .direct else some .linked
  | _ => none

/-- A report for a different module is a usage error. Irrelevant decisions,
including failures, contribute no hints. -/
def ProofPlan.read (mod : Name) (report : Json) : Except String ProofPlan := do
  let recorded ← report.getObjValAs? String "module"
  unless recorded == toString mod do throw s!"expected module {mod}, got {recorded}"
  let mut plan : ProofPlan := {}
  for row in ← (← report.getObjVal? "functions").getArr? do
    let some choice := choice? row | continue
    let key := (← row.getObjVal? "nameComponents").compress
    if plan.contains key then throw s!"duplicate plan for {key}"
    plan := plan.insert key choice
  return plan

end CertiLeanCertify
