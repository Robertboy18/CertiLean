/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for the header route of `certilean`

`certilean UInt32.add`, `certilean UInt8.decEq` and `certilean USize.add` take
the header route (`Tactic.Certify.headerRoute?`): each is an `@[extern]` function of Lean's core
whose C function is a `static inline` function of `lean.h` with a header row, and the command adds
`f.certified.computes`, the statement of the row's theorem, and `f.certified.total`, total correctness at
Clight, both over every program and runtime interface; the row of `USize.add` is under the premise
`System.Platform.numBits = 64`, and so are its theorems. `certilean strictOr` and
`certilean strictAnd` take the rows of `Contract.Rows.Strict`. A second `certilean UInt32.add`
is rejected, since the certificates exist. `certilean Float.add` and `certilean Float.neg`
take the total correctness header rows of `Tactic.Header.LeanFloat` (`@[header_total]`): each adds
`f.certified.total` alone, for the `double`s whose bits read as the arguments, and a second
`certilean Float.add` is rejected. `certilean Float32.add` and
`certilean Float32.neg` take the total correctness header rows of `Tactic.Header.LeanFloat32` in the
same way, and `certilean Float32.beq` its header row on the bits `Float32.toBits` of the
arguments. `certilean Float.toUInt8`, `certilean Float.toInt8`,
`certilean Float32.toUInt8` and `certilean Float32.toInt32` take the header rows of
`Tactic.Header.FloatCast` on the bits `Float.toBits` (`Float32.toBits`) of the argument.
`UInt32.ofNat`, `Nat.add`, `Float.toUSize`, `Float32.toUSize`, `Float.toISize`, `Float32.toISize`,
`Float.toFloat32` and `Float32.toFloat` have no header row but a row of `Tactic.Header.Inline`, and
take it (`Certify/InlineRow.lean` tests these rows). `Float.sin` and `Float32.sin` are `@[extern]`
functions of the C library, which has no body in `lean.h` and no row: they are rejected in R with
the reason naming the missing row, and the rejection adds no theorem. The premises
`first ≠ second` and `first ≠ result` of the row theorems hold of distinct identifiers (the
`example`s on `UInt32.add.certified.computes`, `Float.add.certified.total`,
`Float32.add.certified.total`, `Float32.beq.certified.computes`, `Float.toInt8.certified.computes`
and `Float32.toInt32.certified.computes`).
-/

open CertiLean

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean UInt32.add

/--
info: @UInt32.add.certified.computes : ∀ {program : CompCert.V318.Concrete.CheckedProgram}
  {runtime : CompCert.V318.Concrete.Runtime.Interface} {first second : CompCert.V318.Clight.Ident},
  first ≠ second →
    ∀ (a b : UInt32),
      Runtime.Header.Inline.Computes program runtime
        (EmitC.UIntHeaderClight.add EmitC.UIntHeaderClight.Width.uint32 first second)
        [CompCert.V318.Concrete.Value.int a, CompCert.V318.Concrete.Value.int b]
        (CompCert.V318.Concrete.Value.int (a.add b))
-/
#guard_msgs in
#check @UInt32.add.certified.computes

/--
info: @UInt32.add.certified.total : ∀ {program : CompCert.V318.Concrete.CheckedProgram}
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
#check @UInt32.add.certified.total

/-- info: 'UInt32.add.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UInt32.add.certified.total

/-- The premise `first ≠ second` holds of the identifiers `1` and `2`. -/
example (program : CompCert.V318.Concrete.CheckedProgram)
    (runtime : CompCert.V318.Concrete.Runtime.Interface) (a b : UInt32) :
    Runtime.Header.Inline.Computes program runtime
      (EmitC.UIntHeaderClight.add .uint32 .one (.bit0 .one))
      [.int a, .int b] (.int (a.add b)) :=
  UInt32.add.certified.computes (by decide) a b

/--
error: certilean: R (record): UInt32.add.certified.computes exists already; certilean adds it
-/
#guard_msgs in
certilean UInt32.add

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean UInt8.decEq

/--
info: @UInt8.decEq.certified.computes : ∀ {program : CompCert.V318.Concrete.CheckedProgram}
  {runtime : CompCert.V318.Concrete.Runtime.Interface} {first second : CompCert.V318.Clight.Ident},
  first ≠ second →
    ∀ (a b : UInt8),
      Runtime.Header.Inline.Computes program runtime
        (EmitC.UIntHeaderClight.decEq EmitC.UIntHeaderClight.Width.uint8 first second)
        [CompCert.V318.Concrete.Value.int a.toUInt32, CompCert.V318.Concrete.Value.int b.toUInt32]
        (CompCert.V318.Concrete.Value.int (decide (a = b)).toUInt8.toUInt32)
-/
#guard_msgs in
#check @UInt8.decEq.certified.computes

/-- info: 'UInt8.decEq.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UInt8.decEq.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean USize.add

/--
info: @USize.add.certified.total : ∀ {program : CompCert.V318.Concrete.CheckedProgram}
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
#check @USize.add.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean strictOr

/--
info: @strictOr.certified.computes : ∀ {program : CompCert.V318.Concrete.CheckedProgram}
  {runtime : CompCert.V318.Concrete.Runtime.Interface} {first second : CompCert.V318.Clight.Ident},
  first ≠ second →
    ∀ (temporary : CompCert.V318.Clight.Ident) (a b : Bool),
      Runtime.Header.Inline.Computes program runtime (EmitC.BoolHeaderClight.strictOr first second temporary)
        [CompCert.V318.Concrete.Value.int a.toUInt8.toUInt32, CompCert.V318.Concrete.Value.int b.toUInt8.toUInt32]
        (CompCert.V318.Concrete.Value.int (strictOr a b).toUInt8.toUInt32)
-/
#guard_msgs in
#check @strictOr.certified.computes

/-- info: 'strictOr.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms strictOr.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean strictAnd

/-- The premise `first ≠ second` of the rows of `strictOr` and `strictAnd` holds of the
identifiers `1` and `2`. -/
example (program : CompCert.V318.Concrete.CheckedProgram)
    (runtime : CompCert.V318.Concrete.Runtime.Interface) (a b : Bool) :
    Runtime.Header.Inline.Computes program runtime
      (EmitC.BoolHeaderClight.strictAnd .one (.bit0 .one) .one)
      [.int a.toUInt8.toUInt32, .int b.toUInt8.toUInt32]
      (.int (strictAnd a b).toUInt8.toUInt32) :=
  strictAnd.certified.computes (by decide) .one a b

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Float.add

/--
info: @Float.add.certified.total : ∀ {program : CompCert.V318.Concrete.CheckedProgram}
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
#check @Float.add.certified.total

/-- info: 'Float.add.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Float.add.certified.total

/-- The premise `first ≠ second` of `Float.add.certified.total` holds of the identifiers `1` and
`2`. -/
example (program : CompCert.V318.Concrete.CheckedProgram)
    (runtime : CompCert.V318.Concrete.Runtime.Interface) :=
  Float.add.certified.total (program := program) (runtime := runtime) (first := .one)
    (second := .bit0 .one) (by decide)

/--
error: certilean: R (record): Float.add.certified.total exists already; certilean adds it
-/
#guard_msgs in
certilean Float.add

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Float.neg

/--
info: @Float.neg.certified.total : ∀ {program : CompCert.V318.Concrete.CheckedProgram}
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
#check @Float.neg.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Float32.add

/--
info: @Float32.add.certified.total : ∀ {program : CompCert.V318.Concrete.CheckedProgram}
  {runtime : CompCert.V318.Concrete.Runtime.Interface} {first second : CompCert.V318.Clight.Ident},
  first ≠ second →
    Source.Claim.TotalCorrect (Source.Claim.clightSystem program runtime (EmitC.Float32HeaderClight.add first second))
      ((Source.Claim.clightValueInputs program runtime Tactic.Header.LeanFloat32.Float32PairRep
            Tactic.Header.LeanFloat32.float32PairRep_covers).atCalls
        ⋯)
      (Source.Claim.clightValueOutputs program runtime Tactic.Header.LeanFloat32.Float32Rep
        Tactic.Header.LeanFloat32.float32Rep_distinguishes)
      fun a => a.fst.add a.snd
-/
#guard_msgs in
#check @Float32.add.certified.total

/-- info: 'Float32.add.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Float32.add.certified.total

/-- The premise `first ≠ second` of `Float32.add.certified.total` holds of the identifiers `1` and
`2`. -/
example (program : CompCert.V318.Concrete.CheckedProgram)
    (runtime : CompCert.V318.Concrete.Runtime.Interface) :=
  Float32.add.certified.total (program := program) (runtime := runtime) (first := .one)
    (second := .bit0 .one) (by decide)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Float32.neg

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Float32.beq

/-- The premise `first ≠ second` of `Float32.beq.certified.computes` holds of the identifiers `1` and
`2`. -/
example (program : CompCert.V318.Concrete.CheckedProgram)
    (runtime : CompCert.V318.Concrete.Runtime.Interface) :=
  Float32.beq.certified.computes (program := program) (runtime := runtime) (first := .one)
    (second := .bit0 .one) (by decide)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Float32.toFloat

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean UInt32.ofNat

open Tactic.Header.Inline in
/-- Callers can still compose the conversion with their own memory proofs. -/
example : Refines (Step.unary UInt32.ofNat) CompCert.V318.Concrete.Runtime.MpzTied
    (OfNat.code .nat (Word.kind UInt32)) := UInt32.ofNat.certified.refines

open Tactic.Header.Inline in
/-- Conversion computes the Lean result even on inputs larger than a machine word. -/
example : (OfNat.code .nat (Word.kind UInt32)).Converts Numbers.nat id
    (Word.output UInt32) UInt32.ofNat := UInt32.ofNat.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Nat.add

/-- The refinement still states the source step used to compose caller proofs. -/
example : Tactic.Header.Inline.Refines (Source.Model.Prim ``Nat.add)
    (Tactic.Header.Inline.NatArith.tie .add) (Tactic.Header.Inline.NatArith.code .add) :=
  Nat.add.certified.refines

/-- The header call now also computes the Lean value on every pair of naturals. -/
example : (Tactic.Header.Inline.NatArith.code .add).ComputesNat Nat.add := Nat.add.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Float.toUInt8

/--
info: @Float.toUInt8.certified.computes : ∀ {program : CompCert.V318.Concrete.CheckedProgram}
  {runtime : CompCert.V318.Concrete.Runtime.Interface} {first temporary : CompCert.V318.Clight.Ident} (a : Float),
  Runtime.Header.Inline.Computes program runtime
    (EmitC.FloatCastClight.unsignedCast EmitC.ScalarClight.float64Type EmitC.FloatCastClight.Target.uint8 first
      temporary)
    [CompCert.V318.Concrete.Value.float a.toBits] (CompCert.V318.Concrete.Value.int a.toUInt8.toUInt32)
-/
#guard_msgs in
#check @Float.toUInt8.certified.computes

/-- info: 'Float.toUInt8.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Float.toUInt8.certified.total

/-- The row of `Float.toUInt8` at the identifiers `1` and `2`. -/
example (program : CompCert.V318.Concrete.CheckedProgram)
    (runtime : CompCert.V318.Concrete.Runtime.Interface) (a : Float) :
    Runtime.Header.Inline.Computes program runtime
      (EmitC.FloatCastClight.unsignedCast EmitC.ScalarClight.float64Type
        EmitC.FloatCastClight.Target.uint8 .one (.bit0 .one))
      [.float a.toBits] (.int a.toUInt8.toUInt32) :=
  Float.toUInt8.certified.computes a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Float.toUSize

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Float.toInt8

/--
info: @Float.toInt8.certified.computes : ∀ {program : CompCert.V318.Concrete.CheckedProgram}
  {runtime : CompCert.V318.Concrete.Runtime.Interface} {first result temporary : CompCert.V318.Clight.Ident},
  first ≠ result →
    ∀ (a : Float),
      Runtime.Header.Inline.Computes program runtime
        (EmitC.FloatCastClight.signedCast EmitC.ScalarClight.float64Type EmitC.FloatCastClight.SignedTarget.int8 first
          result temporary)
        [CompCert.V318.Concrete.Value.float a.toBits] (CompCert.V318.Concrete.Value.int a.toInt8.toUInt8.toUInt32)
-/
#guard_msgs in
#check @Float.toInt8.certified.computes

/-- info: 'Float.toInt8.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Float.toInt8.certified.total

/-- The row of `Float.toInt8` at the identifiers `1`, `2` and `3`. -/
example (program : CompCert.V318.Concrete.CheckedProgram)
    (runtime : CompCert.V318.Concrete.Runtime.Interface) (a : Float) :
    Runtime.Header.Inline.Computes program runtime
      (EmitC.FloatCastClight.signedCast EmitC.ScalarClight.float64Type
        EmitC.FloatCastClight.SignedTarget.int8 .one (.bit0 .one) (.bit1 .one))
      [.float a.toBits] (.int a.toInt8.toUInt8.toUInt32) :=
  Float.toInt8.certified.computes (by decide) a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Float.toISize

/--
error: certilean: R (record): extern: implemented by the C function sin; no header row of Float.sin and sin (`@[header_row Float.sin "sin"]`, `Tactic.Header.headerTheorem?`)
-/
#guard_msgs in
certilean Float.sin

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Float32.toUInt8

/--
info: @Float32.toUInt8.certified.computes : ∀ {program : CompCert.V318.Concrete.CheckedProgram}
  {runtime : CompCert.V318.Concrete.Runtime.Interface} {first temporary : CompCert.V318.Clight.Ident} (a : Float32),
  Runtime.Header.Inline.Computes program runtime
    (EmitC.FloatCastClight.unsignedCast EmitC.ScalarClight.float32Type EmitC.FloatCastClight.Target.uint8 first
      temporary)
    [CompCert.V318.Concrete.Value.single a.toBits] (CompCert.V318.Concrete.Value.int a.toUInt8.toUInt32)
-/
#guard_msgs in
#check @Float32.toUInt8.certified.computes

/-- info: 'Float32.toUInt8.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Float32.toUInt8.certified.total

/-- The row of `Float32.toUInt8` at the identifiers `1` and `2`. -/
example (program : CompCert.V318.Concrete.CheckedProgram)
    (runtime : CompCert.V318.Concrete.Runtime.Interface) (a : Float32) :
    Runtime.Header.Inline.Computes program runtime
      (EmitC.FloatCastClight.unsignedCast EmitC.ScalarClight.float32Type
        EmitC.FloatCastClight.Target.uint8 .one (.bit0 .one))
      [.single a.toBits] (.int a.toUInt8.toUInt32) :=
  Float32.toUInt8.certified.computes a

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Float32.toInt32

/-- The row of `Float32.toInt32` at the identifiers `1`, `2` and `3`. -/
example (program : CompCert.V318.Concrete.CheckedProgram)
    (runtime : CompCert.V318.Concrete.Runtime.Interface) (a : Float32) :
    Runtime.Header.Inline.Computes program runtime
      (EmitC.FloatCastClight.signedCast EmitC.ScalarClight.float32Type
        EmitC.FloatCastClight.SignedTarget.int32 .one (.bit0 .one) (.bit1 .one))
      [.single a.toBits] (.int a.toInt32.toUInt32) :=
  Float32.toInt32.certified.computes (by decide) a

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Float32.toUSize

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Float32.toISize

/--
error: certilean: R (record): extern: implemented by the C function sinf; no header row of Float32.sin and sinf (`@[header_row Float32.sin "sinf"]`, `Tactic.Header.headerTheorem?`)
-/
#guard_msgs in
certilean Float32.sin

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Float.toFloat32

/-- A rejection adds nothing. -/
example : True := by
  run_tac do
    for function in [`Float.sin, `Float32.sin] do
      for certificate in [`computes, `total, `refines] do
        let name := function ++ `certified ++ certificate
        if (← Lean.getEnv).contains name then throwError "{name} was added"
  trivial
