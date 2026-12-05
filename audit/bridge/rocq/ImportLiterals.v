(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Probe of Lean's GMP-accelerated Nat literals and of [decide +kernel]
   certificates (lean/Literals.lean, exported to out/literals.ndjson).  The
   plugin represents a Lean literal below 5000 in unary and a larger one by
   doublings ([LeanImport.Lean.double]); Lean's Nat functions become
   structural unary definitions.  Error Mode "Skip" with a 20 s bound per
   entry: the log lists the entries Rocq's kernel cannot check in time
   (README.md, "Nat and Int literals"). *)
From LeanImport Require Import Lean.
Set Lean Error Mode "Skip".
Set Lean Line Timeout 20.
Lean Import "out/literals.ndjson".
