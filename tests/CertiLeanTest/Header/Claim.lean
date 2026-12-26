/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Contract.Rows.Claim
import CertiLean.Contract.Rows.Table
import CertiLean.Tactic.Axioms

/-!
# Tests for total correctness of the header functions

Lean source → C correctness for header functions by `totalCorrect_of_computes`: three instances stated by
hand with the result encodings of `uint32_t`, `uint8_t` Booleans and `uint64_t`, and, for every
row registered by `@[header_row]`, the total correctness theorem that `Row.totalCorrect` builds, added to
the environment (so checked by the kernel) and counted. The negative test: `Row.totalCorrect`
rejects a theorem that is not a `Computes` statement.
-/

namespace CertiLeanTest.Header.Claim

open Lean Meta
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.Source.Claim
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Tactic.Header

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {first second : Clight.Ident}

/-- Every execution of `lean_uint32_add` from a call on `a` and `b` ends with `UInt32.add a b`. -/
theorem uint32_add_totalCorrect (distinct : first ≠ second) :
    TotalCorrect (clightSystem program runtime (UIntHeaderClight.add .uint32 first second))
      (clightCallInputs program runtime fun p : UInt32 × UInt32 => [.int p.1, .int p.2])
      (clightOutputs program runtime Concrete.Value.int uint32Value_injective)
      fun p => UInt32.add p.1 p.2 :=
  totalCorrect_of_computes uint32Value_injective rfl fun p =>
    UInt32.computes_add distinct p.1 p.2

/-- Every execution of `lean_uint64_dec_lt` from a call on `a` and `b` ends with the Boolean
`decide (a < b)` of `UInt64.decLt` as a `uint8_t`. -/
theorem uint64_decLt_totalCorrect (distinct : first ≠ second) :
    TotalCorrect (clightSystem program runtime (UIntHeaderClight.decLt .uint64 first second))
      (clightCallInputs program runtime fun p : UInt64 × UInt64 => [.long p.1, .long p.2])
      (clightOutputs program runtime (fun b : Bool => .int b.toUInt8.toUInt32)
        boolValue_injective)
      fun p => @decide (p.1 < p.2) (UInt64.decLt p.1 p.2) :=
  totalCorrect_of_computes boolValue_injective rfl fun p =>
    UInt64.computes_decLt distinct p.1 p.2

/-- Every execution of `lean_uint8_to_uint64` from a call on `a` ends with `UInt8.toUInt64 a`. -/
theorem uint8_toUInt64_totalCorrect :
    TotalCorrect (clightSystem program runtime (UIntHeaderClight.conversion .uint8 .uint64 first))
      (clightCallInputs program runtime fun a : UInt8 => [.int a.toUInt32])
      (clightOutputs program runtime Concrete.Value.long longValue_injective)
      UInt8.toUInt64 :=
  totalCorrect_of_computes longValue_injective rfl fun a => UInt8.computes_toUInt64 a

/-- info: 258 header rows at level 3, axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
run_meta do
  let rows ← headerRows
  let mut axioms : Array Name := #[]
  for row in rows do
    let (type, value) ← row.totalCorrect
    let name := `CertiLeanTest.Header.Claim.total ++ row.computes
    addDecl <| .thmDecl
      { name, levelParams := (← getConstInfo row.computes).levelParams, type, value }
    for ax in ← CertiLean.Tactic.Axioms.of name do
      unless axioms.contains ax do
        axioms := axioms.push ax
  IO.println s!"{rows.size} header rows at level 3, axioms: {axioms.toList}"

/-- A theorem that is not a `Computes` statement. -/
theorem notARow : True := trivial

/-- info: the statement of CertiLeanTest.Header.Claim.notARow is not a `Computes` statement -/
#guard_msgs in
run_meta do
  try
    let _ ← Row.totalCorrect
      { function := `UInt32.add, symbol := "lean_uint32_add", computes := ``notARow }
    IO.println "accepted"
  catch e => IO.println (← e.toMessageData.toString)

#print axioms uint32_add_totalCorrect
#print axioms uint64_decLt_totalCorrect
#print axioms uint8_toUInt64_totalCorrect
#print axioms total.CertiLean.Tactic.Header.UInt32.computes_add

end CertiLeanTest.Header.Claim
