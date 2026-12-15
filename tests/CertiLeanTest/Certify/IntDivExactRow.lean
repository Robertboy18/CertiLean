/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.IntDivExact

/-!
# The contract row of `lean_int_big_div_exact`

* `contract_rows% [Int.divExact]` (`Contract.IntDivExact.callEntries`) is the contracts of
  `Contract.IntArith.family`, whose member `lean_big_int64_to_int` the fast path calls, and those
  of `Contract.IntDivExact.family`; `contract_rows% [Int.tdiv]` the contracts of
  `Contract.IntArith.family`, without it: the calls of `Int.tdiv` assume no contract of
  `lean_int_big_div_exact`; `contract_rows% [Int.tdiv, Int.divExact]` lists the contracts of
  `Contract.IntArith.family` once, although two rows name them.
* The rows that name `Int.divExact` as a caller: those of the two families.
* The row of the family: the C function `lean_int_big_div_exact`, the model theorem
  `domain_exists`, and the caller `Int.divExact`, whose `lean.h` function `lean_int_div_exact`
  calls it.
* `domain_exists` holds at the model ghost `MpzGhost.ofExtent` for the member of the family, with
  the quotient `2 ^ 40`.
-/

namespace CertiLean.Tactic.IntDivExactRowTests

open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

example : contract_rows% [Int.divExact] =
    Contract.IntArith.family.entries ++ Contract.IntDivExact.family.entries := rfl

example : contract_rows% [Int.tdiv] = Contract.IntArith.family.entries := rfl

example : contract_rows% [Int.tdiv, Int.divExact] = Contract.IntDivExact.callEntries := rfl

/--
info: lean_int_big_div_exact
domain_exists [] [Int.divExact]
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  for row in Contract.rowExtension.getState (← Lean.getEnv) do
    if row.symbols.contains "lean_int_big_div_exact" then
      Lean.logInfo s!"{"\n".intercalate row.symbols.toList}\n{row.model.getString!} \
        {row.functions.toList} {row.callers.toList}"

/--
info: CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntDivExact.family [Int.divExact]
---
info: CertiLean.CompCert.V318.Concrete.Runtime.Contract.IntArith.family [Int.divExact]
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  for row in Contract.rowExtension.getState (← Lean.getEnv) do
    if row.callers.contains ``Int.divExact then
      Lean.logInfo s!"{row.entry} {row.callers.toList}"

example : ∃ memory arguments, Contract.IntDivExact.family.Domain .intBigDivExact
    MpzGhost.ofExtent memory arguments (2 ^ 40) :=
  Contract.IntDivExact.domain_exists .intBigDivExact

end CertiLean.Tactic.IntDivExactRowTests
