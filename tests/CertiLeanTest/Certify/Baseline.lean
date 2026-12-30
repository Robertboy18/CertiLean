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
  guard ((← ofExcept (plan reader))[key]? == some .linkedReader)
  guard (← ofExcept (plan (reader.setObjVal! "total" "f.total"))).isEmpty
  let localProof := (decision.setObjVal! "theorem" "f.refines").setObjVal! "decision" "last passes"
  let initialized := decision.setObjVal! "decision" "linked initializer section"
  let pair := fun a b => reader.setObjVal! "work" (Json.mkObj [("decisions", .arr #[a, b])])
  guard ((← ofExcept (plan (pair localProof initialized)))[key]? == some .initializedReader)
  guard (← ofExcept (plan (pair initialized localProof))).isEmpty
  let localRetry := fun attempt =>
    (pair attempt localProof).setObjVal! "bridge" "linked-adapted"
  guard (← ofExcept (plan (localRetry decision))).isEmpty
  guard ((← ofExcept (plan (localRetry (decision.setObjVal! "kept" false))))[key]? == some .reader)
