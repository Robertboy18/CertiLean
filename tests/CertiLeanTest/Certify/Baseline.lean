module

import Lean
meta import CertiLeanCertify.Baseline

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
