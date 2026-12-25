/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanExamples.CallChain.IncludesFor
import CertiLeanExamples.WrapOf.IncludesFor
import CertiLean.Contract.Runtime.CalledExternalsKey

/-!
# Tests for `Source.Claim.calledExternals_eq_of_check`

`calledExternalList program functions` lists the external functions that `program` defines at the
callees of `functions`; `calledExternals_eq_of_check` turns a kernel evaluation of that list into
the set `Source.Claim.CalledExternals`. The two programs of the call-chain and `wrapOf` examples
use it in `CallChain.topReturnsField` and `WrapOf.wrapOfReturns_some_of_includesFor`.

`callChain_callsClosed` and `wrapOf_callsClosed` are the statements of the retired
`CallChain.callsClosed` and `WrapOf.callsClosed`, the kernel check `Source.Claim.callsClosedCheck`
at each program's identifiers; `CallChain.topReturnsField` and `WrapOf.wrapOfReturns_some_of_includesFor`
check it inline.
-/

namespace CertiLeanTest.EndToEnd.IncludesFor

open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim

/-- The statement of the retired `EndToEnd.CallChain.callsClosed`: the bodies of the C functions
of `top`, `mid`, `leaf` and `lean_box` call only these functions and the external functions that
`checked` defines at their callees, and their parameters and locals avoid those callees. -/
theorem callChain_callsClosed :
    callsClosedCheck EndToEnd.CallChain.checked EndToEnd.CallChain.functionIdentifiers = true := by
  kernel_rfl

/-- The statement of the retired `EndToEnd.WrapOf.callsClosed`: the bodies of the C functions of
`wrapOf` and `wrap` call only themselves and the external functions that `checked` defines at their
callees, and their parameters and locals avoid those callees. -/
theorem wrapOf_callsClosed :
    callsClosedCheck EndToEnd.WrapOf.checked EndToEnd.WrapOf.functionIdentifiers = true := by
  kernel_rfl

/-- The list of the call chain is `lean_alloc_ctor` and `lean_ctor_set`, in this order. -/
example : calledExternalList EndToEnd.CallChain.checked EndToEnd.CallChain.functionIdentifiers =
    [ConstructorAllocation.external LP64ClightContext.context,
      ObjectSet.setterExternal LP64ClightContext.context] := by
  kernel_rfl

/-- `lean_box` of `wrap` is an external function in `checked` of `wrapOf`: its list has three
entries. -/
example : (calledExternalList EndToEnd.WrapOf.checked EndToEnd.WrapOf.functionIdentifiers).length =
    3 := by
  kernel_rfl

/-- `mem_calledExternalList` at the call chain: `lean_ctor_set` is called. -/
example : CalledExternals EndToEnd.CallChain.checked EndToEnd.CallChain.functionIdentifiers
    (ObjectSet.setterExternal LP64ClightContext.context) := by
  apply mem_calledExternalList.mp
  have list : calledExternalList EndToEnd.CallChain.checked EndToEnd.CallChain.functionIdentifiers =
      [ConstructorAllocation.external LP64ClightContext.context,
        ObjectSet.setterExternal LP64ClightContext.context] := by
    kernel_rfl
  rw [list]
  exact .tail _ (.head _)

/-- At the empty list of functions the list is empty, and `calledExternals_eq_of_check` gives the
empty set. -/
example (program : CheckedProgram) : CalledExternals program [] = fun _ => False :=
  calledExternals_eq_of_check [] (by simp [calledExternalList, calleesOf]) fun _ => by simp

/-- The set of `wrapOf` from the general theorem: it is `WrapOf.CalledExternal`, whose second
member is `lean_alloc_ctor`. -/
example : CalledExternals EndToEnd.WrapOf.checked EndToEnd.WrapOf.functionIdentifiers
    (ConstructorAllocation.external LP64ClightContext.context) := by
  rw [calledExternals_eq_of_check (E := EndToEnd.WrapOf.CalledExternal)
    [ScalarBoxing.boxExternal LP64ClightContext.context .uint32,
      ConstructorAllocation.external LP64ClightContext.context,
      ObjectSet.setterExternal LP64ClightContext.context] (by kernel_rfl) fun _ => by
        simp [EndToEnd.WrapOf.CalledExternal]]
  exact .inr (.inl rfl)

/-- The statements of `callChain_callsClosed` and `wrapOf_callsClosed` from the checks with the
identifiers compared as numbers (`callsClosedCheck_of_key`), the form in which the total correctness claims
of `certified_decide` take them (`Tactic.Certify.Calls.closedChecks`). -/
example :
    callsClosedCheck EndToEnd.CallChain.checked EndToEnd.CallChain.functionIdentifiers = true :=
  callsClosedCheck_of_key (by kernel_rfl)

example :
    callsClosedCheck EndToEnd.WrapOf.checked EndToEnd.WrapOf.functionIdentifiers = true :=
  callsClosedCheck_of_key (by kernel_rfl)

/-- The external functions of the call chain are among `lean_alloc_ctor` and `lean_ctor_set`, from
`calledExternalsCheckKey` (`calledExternalsCheck_of_key`). -/
example : calledExternalsCheck EndToEnd.CallChain.checked EndToEnd.CallChain.functionIdentifiers
    [ConstructorAllocation.external LP64ClightContext.context,
      ObjectSet.setterExternal LP64ClightContext.context] = true :=
  calledExternalsCheck_of_key (by kernel_rfl)

/-- Without `lean_ctor_set` in the list, `calledExternalsCheckKey` of the call chain is false. -/
example : calledExternalsCheckKey EndToEnd.CallChain.checked
    EndToEnd.CallChain.functionIdentifiers
    [ConstructorAllocation.external LP64ClightContext.context] = false := by
  kernel_rfl

/-- The lookup of `top` of the call chain by its number (`lookupKey_toNat`) finds a
definition. -/
example : (EndToEnd.CallChain.checked.input.definitions.lookup
    EndToEnd.CallChain.topIdentifier).isSome = true := by
  rw [← lookupKey_toNat]
  kernel_rfl

end CertiLeanTest.EndToEnd.IncludesFor
