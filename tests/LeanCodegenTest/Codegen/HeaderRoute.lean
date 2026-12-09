/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Tests for the header route of `certify_codegen`

`certify_codegen UInt32.add`, `certify_codegen UInt8.decEq` and `certify_codegen USize.add` take
the header route (`Tactic.Codegen.headerRoute?`): each is an `@[extern]` function of Lean's core
whose C function is a `static inline` function of `lean.h` with a header row, and the command adds
`f.codegen.computes`, the statement of the row's theorem, and `f.codegen.total`, level (3) at
Clight, both over every program and runtime interface; the row of `USize.add` is under the premise
`System.Platform.numBits = 64`, and so are its theorems. `certify_codegen strictOr` and
`certify_codegen strictAnd` take the rows of `Tactic.Header.Strict`. A second `certify_codegen UInt32.add`
is rejected, since the certificates exist. `certify_codegen Float.add` and `certify_codegen Float.neg`
take the level-(3) header rows of `Tactic.Header.LeanFloat` (`@[header_total]`): each adds
`f.codegen.total` alone, for the `double`s whose bits read as the arguments, and a second
`certify_codegen Float.add` is rejected. `UInt32.ofNat`, `Nat.add` and `Float.toUInt8` are
`@[extern]` functions whose C functions have no header row: they are rejected in R with the reason
naming the missing row. The premise `first ≠ second` of the row theorems holds of distinct
identifiers (the `example`s on `UInt32.add.codegen.computes` and `Float.add.codegen.total`).
-/

open LeanCodegen

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certify_codegen UInt32.add

/--
info: @UInt32.add.codegen.computes : ∀ {program : CompCert.V318.Concrete.CheckedProgram}
  {runtime : CompCert.V318.Concrete.Runtime.Interface} {first second : CompCert.V318.Clight.Ident},
  first ≠ second →
    ∀ (a b : UInt32),
      Runtime.Header.Inline.Computes program runtime
        (EmitC.UIntHeaderClight.add EmitC.UIntHeaderClight.Width.uint32 first second)
        [CompCert.V318.Concrete.Value.int a, CompCert.V318.Concrete.Value.int b]
        (CompCert.V318.Concrete.Value.int (a.add b))
-/
#guard_msgs in
#check @UInt32.add.codegen.computes

/--
info: @UInt32.add.codegen.total : ∀ {program : CompCert.V318.Concrete.CheckedProgram}
  {runtime : CompCert.V318.Concrete.Runtime.Interface} {first second : CompCert.V318.Clight.Ident},
  first ≠ second →
    Source.Claim.TotalCorrect
      (Source.Claim.clightSystem program runtime
        (EmitC.UIntHeaderClight.add EmitC.UIntHeaderClight.Width.uint32 first second))
      (Source.Claim.clightCallInputs program runtime fun a =>
        [CompCert.V318.Concrete.Value.int a.fst, CompCert.V318.Concrete.Value.int a.snd])
      (Source.Claim.clightOutputs program runtime (fun b => b) ⋯) fun a =>
      CompCert.V318.Concrete.Value.int (a.fst.add a.snd)
-/
#guard_msgs in
#check @UInt32.add.codegen.total

/-- info: 'UInt32.add.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UInt32.add.codegen.total

/-- The premise `first ≠ second` holds of the identifiers `1` and `2`. -/
example (program : CompCert.V318.Concrete.CheckedProgram)
    (runtime : CompCert.V318.Concrete.Runtime.Interface) (a b : UInt32) :
    Runtime.Header.Inline.Computes program runtime
      (EmitC.UIntHeaderClight.add .uint32 .one (.bit0 .one))
      [.int a, .int b] (.int (a.add b)) :=
  UInt32.add.codegen.computes (by decide) a b

/--
error: certify_codegen: R (record): UInt32.add.codegen.computes exists already; certify_codegen adds it
-/
#guard_msgs in
certify_codegen UInt32.add

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certify_codegen UInt8.decEq

/--
info: @UInt8.decEq.codegen.computes : ∀ {program : CompCert.V318.Concrete.CheckedProgram}
  {runtime : CompCert.V318.Concrete.Runtime.Interface} {first second : CompCert.V318.Clight.Ident},
  first ≠ second →
    ∀ (a b : UInt8),
      Runtime.Header.Inline.Computes program runtime
        (EmitC.UIntHeaderClight.decEq EmitC.UIntHeaderClight.Width.uint8 first second)
        [CompCert.V318.Concrete.Value.int a.toUInt32, CompCert.V318.Concrete.Value.int b.toUInt32]
        (CompCert.V318.Concrete.Value.int (decide (a = b)).toUInt8.toUInt32)
-/
#guard_msgs in
#check @UInt8.decEq.codegen.computes

/-- info: 'UInt8.decEq.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UInt8.decEq.codegen.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certify_codegen USize.add

/--
info: @USize.add.codegen.total : ∀ {program : CompCert.V318.Concrete.CheckedProgram}
  {runtime : CompCert.V318.Concrete.Runtime.Interface} {first second : CompCert.V318.Clight.Ident},
  System.Platform.numBits = 64 →
    first ≠ second →
      Source.Claim.TotalCorrect
        (Source.Claim.clightSystem program runtime
          (EmitC.UIntHeaderClight.add EmitC.UIntHeaderClight.Width.uint64 first second))
        (Source.Claim.clightCallInputs program runtime fun a =>
          [CompCert.V318.Concrete.Value.long a.fst.toUInt64, CompCert.V318.Concrete.Value.long a.snd.toUInt64])
        (Source.Claim.clightOutputs program runtime (fun b => b) ⋯) fun a =>
        CompCert.V318.Concrete.Value.long (a.fst.add a.snd).toUInt64
-/
#guard_msgs in
#check @USize.add.codegen.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certify_codegen strictOr

/--
info: @strictOr.codegen.computes : ∀ {program : CompCert.V318.Concrete.CheckedProgram}
  {runtime : CompCert.V318.Concrete.Runtime.Interface} {first second : CompCert.V318.Clight.Ident},
  first ≠ second →
    ∀ (temporary : CompCert.V318.Clight.Ident) (a b : Bool),
      Runtime.Header.Inline.Computes program runtime (EmitC.BoolHeaderClight.strictOr first second temporary)
        [CompCert.V318.Concrete.Value.int a.toUInt8.toUInt32, CompCert.V318.Concrete.Value.int b.toUInt8.toUInt32]
        (CompCert.V318.Concrete.Value.int (strictOr a b).toUInt8.toUInt32)
-/
#guard_msgs in
#check @strictOr.codegen.computes

/-- info: 'strictOr.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms strictOr.codegen.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certify_codegen strictAnd

/-- The premise `first ≠ second` of the rows of `strictOr` and `strictAnd` holds of the
identifiers `1` and `2`. -/
example (program : CompCert.V318.Concrete.CheckedProgram)
    (runtime : CompCert.V318.Concrete.Runtime.Interface) (a b : Bool) :
    Runtime.Header.Inline.Computes program runtime
      (EmitC.BoolHeaderClight.strictAnd .one (.bit0 .one) .one)
      [.int a.toUInt8.toUInt32, .int b.toUInt8.toUInt32]
      (.int (strictAnd a b).toUInt8.toUInt32) :=
  strictAnd.codegen.computes (by decide) .one a b

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certify_codegen Float.add

/--
info: @Float.add.codegen.total : ∀ {program : CompCert.V318.Concrete.CheckedProgram}
  {runtime : CompCert.V318.Concrete.Runtime.Interface} {first second : CompCert.V318.Clight.Ident},
  first ≠ second →
    Source.Claim.TotalCorrect (Source.Claim.clightSystem program runtime (EmitC.FloatHeaderClight.add first second))
      ((Source.Claim.clightValueInputs program runtime Tactic.Header.LeanFloat.FloatPairRep
            Tactic.Header.LeanFloat.floatPairRep_covers).atCalls
        ⋯)
      (Source.Claim.clightValueOutputs program runtime Tactic.Header.LeanFloat.FloatRep
        Tactic.Header.LeanFloat.floatRep_distinguishes)
      fun a => a.fst.add a.snd
-/
#guard_msgs in
#check @Float.add.codegen.total

/-- info: 'Float.add.codegen.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Float.add.codegen.total

/-- The premise `first ≠ second` of `Float.add.codegen.total` holds of the identifiers `1` and
`2`. -/
example (program : CompCert.V318.Concrete.CheckedProgram)
    (runtime : CompCert.V318.Concrete.Runtime.Interface) :=
  Float.add.codegen.total (program := program) (runtime := runtime) (first := .one)
    (second := .bit0 .one) (by decide)

/--
error: certify_codegen: R (record): Float.add.codegen.total exists already; certify_codegen adds it
-/
#guard_msgs in
certify_codegen Float.add

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certify_codegen Float.neg

/--
info: @Float.neg.codegen.total : ∀ {program : CompCert.V318.Concrete.CheckedProgram}
  {runtime : CompCert.V318.Concrete.Runtime.Interface} {first : CompCert.V318.Clight.Ident},
  Source.Claim.TotalCorrect (Source.Claim.clightSystem program runtime (EmitC.FloatHeaderClight.negate first))
    ((Source.Claim.clightValueInputs program runtime Tactic.Header.LeanFloat.FloatArgRep
          Tactic.Header.LeanFloat.floatArgRep_covers).atCalls
      ⋯)
    (Source.Claim.clightValueOutputs program runtime Tactic.Header.LeanFloat.FloatRep
      Tactic.Header.LeanFloat.floatRep_distinguishes)
    fun a => a.neg
-/
#guard_msgs in
#check @Float.neg.codegen.total

/--
error: certify_codegen: R (record): extern: implemented by the C function lean_uint32_of_nat; no header row of UInt32.ofNat and lean_uint32_of_nat (`@[header_row UInt32.ofNat "lean_uint32_of_nat"]`, `Tactic.Header.headerTheorem?`)
-/
#guard_msgs in
certify_codegen UInt32.ofNat

/--
error: certify_codegen: R (record): extern: implemented by the C function lean_nat_add; no header row of Nat.add and lean_nat_add (`@[header_row Nat.add "lean_nat_add"]`, `Tactic.Header.headerTheorem?`)
-/
#guard_msgs in
certify_codegen Nat.add

/--
error: certify_codegen: R (record): extern: implemented by the C function lean_float_to_uint8; no header row of Float.toUInt8 and lean_float_to_uint8 (`@[header_row Float.toUInt8 "lean_float_to_uint8"]`, `Tactic.Header.headerTheorem?`)
-/
#guard_msgs in
certify_codegen Float.toUInt8

/-- A rejection adds nothing. -/
example : True := by
  run_tac do
    if (← Lean.getEnv).contains `Nat.add.codegen.computes then
      throwError "Nat.add.codegen.computes was added"
  trivial
