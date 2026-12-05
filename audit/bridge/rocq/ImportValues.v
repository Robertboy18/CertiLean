(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Re-check, in Rocq's kernel, the modules Concrete.Value, Concrete.Memory.{Basic,ByteLoad,Lemmas,Locals}
   and Concrete.Cop of LeanCodegen.CompCert.V318 (every constant they declare),
   with their dependencies (run.sh full writes out/values.ndjson).  Error Mode
   "Skip" with a 30 s bound per entry: an entry that fails, and everything
   that depends on it, is skipped and named in the log; scripts/skip_roots.py
   groups the skips by root cause (README.md, "Numbers").
   The import is split at three entries that have checked replacements
   (patches/0009): Char.ofNatAux, Nat.Internal.Linear.ExprCnstr.denote_toNormPoly
   and Nat.mul_add_div._f (lines @CHAR_LINE@, @NORM_LINE@ and @MAD_LINE@ of the
   export, filled in by run.sh).  The part before the first is imported in
   Error Mode "Fail"; CharOfNatAux.v, DenoteToNormPoly.v and MulAddDiv.v define
   and register the replacements; the rest is imported in Error Mode "Skip".
   Scalar.comparisonOfOperation._sparseCasesOn_1 (lines @SPARSE_LINE@ to
   @SPARSE_END@) takes about 30 s, so it gets a 120 s bound. *)
From LeanImport Require Import Lean.
Set Lean Error Mode "Fail".
Lean Import "out/values.ndjson" 1 @CHAR_LINE@.
Load "CharOfNatAux.v".
Set Lean Error Mode "Skip".
Set Lean Line Timeout 30.
Lean Import "out/values.ndjson" @CHAR_LINE@ @NORM_LINE@.
Load "DenoteToNormPoly.v".
Lean Import "out/values.ndjson" @NORM_LINE@ @MAD_LINE@.
Load "MulAddDiv.v".
Lean Import "out/values.ndjson" @MAD_LINE@ @SPARSE_LINE@.
Set Lean Line Timeout 120.
Lean Import "out/values.ndjson" @SPARSE_LINE@ @SPARSE_END@.
Set Lean Line Timeout 30.
Lean Import "out/values.ndjson" @SPARSE_END@.
