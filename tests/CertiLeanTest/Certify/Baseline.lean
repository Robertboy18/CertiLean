module

import Lean
meta import CertiLeanCertify.Baseline
meta import CertiLeanCertify.Plan

/-! # Report changes that a green count alone cannot detect -/

open Lean CertiLeanCertify.Baseline

run_meta do
  let row := Json.mkObj [("name", "f"), ("cDigest", "123"), ("nameComponents", toJson #["f"]),
    ("status", "certified"), ("theorems", toJson #["f.refines"]), ("total", "f.total"),
    ("axioms", toJson #["propext"])]
  let report := fun r => Json.mkObj [("module", "M"), ("certified", 1), ("notCertified", 0),
    ("trustPolicy", Json.mkObj [("extra", .arr #[])]), ("functions", .arr #[r])]
  let base ← ofExcept (read "M" (report row))
  let diff := fun r => (read "M" (report r)).map (compare base)
  guard (← ofExcept (diff (row.setObjVal! "work" 7))).isEmpty
  for (key, value) in [("total", Json.null), ("cDigest", "456"),
      ("premises", toJson #["requires state"]),
      ("axioms", toJson #["propext", "extra"]), ("nameComponents", toJson #["g"])] do
    guard !(← ofExcept (diff (row.setObjVal! key value))).isEmpty
  guard !(read "N" (report row)).isOk
  guard !(read "M" ((report row).setObjVal! "functions" (.arr #[row, row]))).isOk

  -- An initializer can be listed beside the graph claim. Only a retained
  -- decision naming an actual claim may select its section for a fresh check.
  let decision := Json.mkObj [("decision", "linked last passes"),
    ("theorem", "f.start"), ("kept", true)]
  let reader := (row.setObjVal! "total" .null).setObjVal! "fragment" "contract"
  let reader := reader.setObjVal! "bridge" "linked-closure-section"
  let reader := reader.setObjVal! "work" (Json.mkObj [("decisions", .arr #[decision])])
  let plan := fun r => CertiLeanCertify.ProofPlan.read `M (report r)
  guard (← ofExcept (plan reader)).isEmpty
  let reader := reader.setObjVal! "listedClaims" (.arr #[Json.mkObj [("theorem", "f.start")]])
  let key := (toJson #["f"]).compress
  guard ((← ofExcept (plan reader))[key]?.map (·.choice) == some .linkedReader)
  guard (← ofExcept (plan (reader.setObjVal! "total" "f.total"))).isEmpty
  let graph := reader.setObjVal! "theorems" (toJson #["f.refines", "f.refines_graph"])
  let some hint := (← ofExcept (plan graph))[key]? | throwError "missing graph"
  guard (hint.split && hint.claims == #["f.refines", "f.refines_graph", "f.start"])
  let companion := reader.setObjVal! "listedClaims" (.arr #[
    Json.mkObj [("theorem", "f.start")], Json.mkObj [("theorem", "f.refines_graph")]])
  let some side := (← ofExcept (plan companion))[key]? | throwError "missing companion"
  guard (!side.split && side.claims.contains "f.refines_graph")
  let worlds := graph.setObjVal! "listedClaims" (.arr #[
    Json.mkObj [("theorem", "f.start")],
    Json.mkObj [("theorem", "f.localWorld.graph_runs"), ("role", "localWorldGraph")],
    Json.mkObj [("theorem", "f.world.static_runs"), ("role", "closureWorldStatic")]])
  guard ((← ofExcept (plan worlds))[key]?.map (·.claims) == some hint.claims)
  let linked := (reader.setObjVal! "splitDiscovery" true).setObjVal! "linkedCallees" (toJson #["g"])
  let some split := (← ofExcept (plan linked))[key]? | throwError "missing linked bodies"
  guard (split.split && split.linked == #["g"] && split.digest? == some "123")
  let localProof := (decision.setObjVal! "theorem" "f.refines").setObjVal! "decision" "last passes"
  -- Only an explicit projection should discard address-only bodies.
  guard ((← ofExcept (plan (reader.setObjVal! "bridge" "linked")))[key]?.map (·.choice)
    == some .linkedCounted)
  let localTable := (reader.setObjVal! "bridge" .null).setObjVal! "work"
    (Json.mkObj [("decisions", .arr #[localProof])])
  guard ((← ofExcept (plan localTable))[key]?.map (·.choice) == some .counted)
  let first := localProof.setObjVal! "decision" "first"
  let localRead := (localTable.setObjVal! "fragment" "once").setObjVal! "work"
    (Json.mkObj [("decisions", .arr #[first, decision.setObjVal! "kept" false])])
  guard ((← ofExcept (plan localRead))[key]?.map (·.choice) == some .first)
  for invalid in #[Json.null, Json.bool false] do
    guard (← ofExcept (plan (localRead.setObjVal! "cDigest" invalid))).isEmpty
  guard (← ofExcept (plan (localRead.setObjVal! "linkedCallees" (toJson #["g"])))).isEmpty
  guard (← ofExcept (plan (localRead.setObjVal! "work"
    (Json.mkObj [("decisions", .arr #[first, decision])])))).isEmpty
  let initialized := decision.setObjVal! "decision" "linked initializer section"
  let pair := fun a b => reader.setObjVal! "work" (Json.mkObj [("decisions", .arr #[a, b])])
  guard ((← ofExcept (plan (pair localProof initialized)))[key]?.map (·.choice) == some .initializedReader)
  guard (← ofExcept (plan (pair initialized localProof))).isEmpty
  let localRetry := fun attempt =>
    (pair attempt localProof).setObjVal! "bridge" "linked-adapted"
  guard (← ofExcept (plan (localRetry decision))).isEmpty
  guard ((← ofExcept (plan (localRetry (decision.setObjVal! "kept" false))))[key]?.map (·.choice) == some .reader)
