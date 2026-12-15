/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.NatDivExact

/-!
# The contract row of `lean_nat_big_div_exact`

* `contract_rows% [Nat.divExact]` is the contract of `Contract.NatDivExact.family` alone, and
  `contract_rows% [Nat.div]` the contracts of `Contract.NatArith.family`, without it: the calls of
  `Nat.div` assume no contract of `lean_nat_big_div_exact`.
* The row of the family: the C function `lean_nat_big_div_exact`, the model theorem
  `domain_exists`, and the caller `Nat.divExact`, whose `lean.h` function `lean_nat_div_exact`
  calls it.
* `domain_exists` holds at the model ghost `MpzGhost.ofExtent` for the member of the family, with
  the quotient `2 ^ 63`.
-/

namespace CertiLean.Tactic.NatDivExactRowTests

open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

example : contract_rows% [Nat.divExact] = Contract.NatDivExact.family.entries := rfl

example : contract_rows% [Nat.div] = Contract.NatArith.family.entries := rfl

/--
info: lean_nat_big_div_exact
domain_exists [] [Nat.divExact]
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  for row in Contract.rowExtension.getState (← Lean.getEnv) do
    if row.symbols.contains "lean_nat_big_div_exact" then
      Lean.logInfo s!"{"\n".intercalate row.symbols.toList}\n{row.model.getString!} \
        {row.functions.toList} {row.callers.toList}"

example : ∃ memory arguments,
    Contract.NatDivExact.family.Domain .bigDivExact MpzGhost.ofExtent memory arguments (2 ^ 63) :=
  Contract.NatDivExact.domain_exists .bigDivExact

end CertiLean.Tactic.NatDivExactRowTests
