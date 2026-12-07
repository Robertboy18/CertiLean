/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.EntryCheck
import CompCert4Lean.Common.Behaviors
import CertiLean.Translate

/-!
# The hypotheses of the headline theorem

`Hypotheses`, the hypotheses of the Clight part of `headline`, as one structure of named fields,
for one program:
* H1 `ClightAgrees`: the CompCert4Lean Clight program that a program translates to runs as our Clight
  program does, for the result that our Clight semantics gives it (the Clight simulation). It is
  proved for every checked program (`Lockstep.clightAgrees`, so `Lockstep.hypotheses` gives
  `Hypotheses`), and `headline` takes it from that proof. Hypotheses
  left: 0.

The runtime interface `closed` has no external calls. The float certificates that CompCert4Lean's
semantics take as instance arguments are instances here, from CompCert4Lean's proofs of them.
-/

namespace CertiLean

open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.Events
open CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Behaviors
open CompCert4Lean.Cfrontend

instance : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024) :=
  CompCert4Lean.Flocq.IEEE754.Binary.binary64_normalize_certificate_proof

instance : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128) :=
  CompCert4Lean.Flocq.IEEE754.Binary.binary32_normalize_certificate_proof

instance : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024) :=
  CompCert4Lean.Lib.IEEE754_extra.binary64_exact_inverse_certificate_proof

instance : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128) :=
  CompCert4Lean.Lib.IEEE754_extra.binary32_exact_inverse_certificate_proof

/-- The runtime interface with no external calls: no run at it calls an external function or a
builtin, so every run at it has the empty trace. -/
def closed : Concrete.Runtime.Interface where
  Trace := Unit
  emptyTrace := ()
  externalCall _ _ _ _ _ _ := False

/-- **H1, Clight agreement**, for the Clight program `program`: if it translates to CompCert4Lean's
Clight program `q`, has an initial state, and every initial state at `closed` runs to a final state
with result `w`, then at every external-call model `xi`, `q` terminates with the empty trace and the
result `Translate.int32 w`. -/
def ClightAgrees (program : CheckedProgram) : Prop :=
  ∀ q, Translate.program program.input = .OK q → ∀ w : UInt32,
    (∃ state, ClightSemantics.InitialState (clightModel program closed) program.input state) →
    (∀ state, ClightSemantics.InitialState (clightModel program closed) program.input state →
      EndToEnd.RunsToFinal program closed state w) →
    ∀ xi : ExternalCalls,
      program_behaves (Clight.semantics1 xi q) (Terminates E0 (Translate.int32 w))

/-- The hypotheses of the Clight part of `headline`, for the Clight program `program`. -/
structure Hypotheses (program : CheckedProgram) : Prop where
  /-- H1: the translation runs as `program` does. -/
  clight : ClightAgrees program

end CertiLean
