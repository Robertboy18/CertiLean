/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.InstructionRows
import LeanCodegen.EndToEnd.CallChain.Mid

/-!
# Tests for the instruction rows

`LeanCodegen.Tactic.Codegen.InstructionRows` has one row for each of 26 `lean.h` functions, and
proves the row of
`lean_unsigned_to_nat` for every input of the closing route. Here it is at a concrete input: the
emitted function `top` of the call chain (`EndToEnd.CallChain.topInput`), whose program defines
`lean_unsigned_to_nat` as `lp64UnsignedToNatFunction` and computes the tagged `Nat` 7 from the
`UInt32` 7 there, at every runtime interface.
-/

namespace LeanCodegen.Tactic.DecideTests.InstructionRows

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd
open LeanCodegen.Tactic.Codegen.InstructionRows

/-- The table has 26 rows. -/
theorem instructionRows_length : instructionRows.length = 26 := rfl

/-- At the call chain's input `topInput`, the program defines `lean_unsigned_to_nat` as
`lp64UnsignedToNatFunction`, and its call on `.int 7` computes the tagged `Nat` 7. -/
theorem topInput_unsignedToNat (runtime : Runtime.Interface) :
    (LP64ClightContext.sourceIdentifier "lean_unsigned_to_nat",
        .function (.internal lp64UnsignedToNatFunction)) ∈
      CallChain.topInput.program.input.definitions ∧
    LeanCodegen.Runtime.Header.Inline.Computes CallChain.topInput.program runtime
      lp64UnsignedToNatFunction [.int 7] (.long (taggedWord (7 : UInt32).toNat)) :=
  ⟨CallChain.topInput.unsignedToNat_mem, CallChain.topInput.unsignedToNat_computes runtime 7⟩

/--
info: 'LeanCodegen.Tactic.DecideTests.InstructionRows.topInput_unsignedToNat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms topInput_unsignedToNat

end LeanCodegen.Tactic.DecideTests.InstructionRows
