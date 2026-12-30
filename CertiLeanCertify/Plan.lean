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

/-- Compare recordings across runs by their emitted bytes. As with the shard roster,
this digest detects accidental differences and is not an authentication check. -/
def cDigest (text : String) : String :=
  toString (text.toUTF8.foldl (init := (0xcbf29ce484222325 : UInt64)) fun h b =>
    (h ^^^ b.toUInt64) * 0x100000001b3)

/-- Which part of the call graph to check first. -/
inductive RecordingChoice where
  /-- Keep the first local proof if linking added nothing. -/
  | first
  /-- Leave imports as typed obligations. -/
  | direct
  /-- Resolve local forward declarations implemented by exported Lean definitions. -/
  | exports
  /-- Try linking callees from the other modules too. -/
  | linked
  /-- Check the local body table without projecting a closure section. -/
  | counted
  /-- Check the full linked table, including address-only definitions. -/
  | linkedCounted
  /-- Keep the caller and prototypes for targets used only as addresses. -/
  | reader
  /-- Construct the reader after linking the functions of other modules. -/
  | linkedReader
  /-- Check the local reader, then try to discharge its initializer obligations by linking. -/
  | initializedReader
  deriving BEq

/-- A proposed search order and the theorem names it is expected to recover.
The names can only veto a shortcut. The current proof supplies all evidence. -/
structure RecordingPlan where
  /-- The first proof to try. -/
  choice : RecordingChoice
  /-- Claims to recover from the fresh check, including any initializer companion. -/
  claims : Array String
  /-- Bodies which the earlier certificate actually linked. -/
  linked : Array String
  /-- Try the linked reader with a separate discovery budget for initializers. -/
  split : Bool
  /-- An emitted file that changed must go through ordinary search. -/
  digest? : Option String

/-- The keys are arrays of name components, as in `Baseline`. -/
abbrev ProofPlan := Std.HashMap String RecordingPlan

/-- The world corollaries are added only after recording selection. They
are checked again there, on every run. Requiring them inside a recording
would discard even an exact match and repeat the same kernel work. -/
private def searchClaims (row : Json) : Array Json :=
  ((row.getObjValD "listedClaims").getArr?.toOption.getD #[]).filter fun claim =>
    let role := (claim.getObjValAs? String "role").toOption.getD ""
    !(role.startsWith "localWorld" || role.startsWith "closureWorld")

/-- A reader may retain both a local decision and its linked initializer.
Only use decisions that name emitted theorems. A plain import proof has one claim. -/
private def choice? (row : Json) : Option RecordingChoice := do
  guard (row.getObjValD "status" == .str "certified" && row.getObjValD "total" == .null)
  let theorems ← (row.getObjValAs? (Array String) "theorems").toOption
  let decisions ← ((row.getObjValD "work").getObjVal? "decisions" >>= Json.getArr?).toOption
  let kept := decisions.filter (·.getObjValD "kept" == .bool true)
  if let #[d] := kept then
    -- An optional link may have cost more than the local proof without
    -- improving it. Never suppress a retained initializer or source claim.
    if decisions.size > 1 && d.getObjValD "decision" == .str "first" &&
        (row.getObjValD "fragment" == .str "once" ||
         row.getObjValD "fragment" == .str "registeredAction") then
      guard (theorems.contains (← (d.getObjValAs? String "theorem").toOption))
      guard (row.getObjValD "linkedCallees" == .null && (row.getObjValAs? String "cDigest").isOk)
      return .first
  if row.getObjValD "fragment" == .str "contract" then
    let listed := searchClaims row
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
    | .null, .str "last passes"
    | .str "adapted", .str "last passes" => return .counted
    | .str "linked", .str "linked last passes"
    | .str "linked-adapted", .str "linked last passes" => return .linkedCounted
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
    let primary ← row.getObjValAs? (Array String) "theorems"
    let names := (searchClaims row).filterMap fun c => (c.getObjValAs? String "theorem").toOption
    let linked := (row.getObjValAs? (Array String) "linkedCallees").toOption.getD #[]
    -- A graph beside the main theorem may still expect warm cells.
    -- Extending its search can pull unrelated helpers into the C file.
    -- Use the wider bound for a recorded split, a primary graph or an
    -- initializer proof. In every case recheck the companion claims too.
    let claims := primary ++ names
    let split := choice == .linkedReader && (row.getObjValD "splitDiscovery" == .bool true ||
      primary.any (·.endsWith ".refines_graph") || claims.any (·.endsWith ".refines_initial_cells"))
    let digest? := (row.getObjValAs? String "cDigest").toOption
    plan := plan.insert key ⟨choice, claims, linked, split, digest?⟩
  return plan

end CertiLeanCertify
