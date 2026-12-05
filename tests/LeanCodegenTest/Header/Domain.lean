/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.Domain

/-!
# Tests of the domains of the source steps that certify prints

`LeanCodegen.Tactic.Header.stepDomains` reads the domain of the source step of an extern off the
constructors of `Source.Model.Prim`. `USize.toNat` and its alias `USize.toBitVec` have the domain
`n.toNat < smallNatBound lean64` of `Prim.usizeToNat`, the premise under which the header's
`lean_usize_to_nat` returns a tagged scalar, so certify prints it as the line `domain:` under every
certified function that calls them; `UInt64.toNat`
and its alias `UInt64.toBitVec` have the same domain of `Prim.uint64ToNat`, the small branch of
`lean_uint64_to_nat`. The `ofNat` externs `UInt8.ofNat`, …, `USize.ofNat` and `Int8.ofNat`, …,
`ISize.ofNat` have the domain `n < smallNatBound lean64` of `Prim.uintOfNat` (a step over a
variable name whose hypotheses are read for the `ofNat` names), the scalar branch of
`lean_uintN_of_nat` and `lean_intN_of_nat`; the `ofInt` externs `Int8.ofInt`, …, `ISize.ofInt`
have the domain `IntSmall i` of `Prim.intOfInt`, the scalar branch of `lean_intN_of_int` and
`lean_isize_of_int`; the `ofBitVec` externs `UInt8.ofBitVec`, …, `USize.ofBitVec` have the domain
`n < smallNatBound lean64` of `Prim.uintOfBitVec`, the scalar branch of `lean_uintN_of_nat_mk`.
The narrow conversion
`UInt8.toNat` (a step over a variable name), the header row `UInt8.add`, the `Nat` externs, whose
hypotheses relate their arguments to the state (`NatRep`), and a name without a source step have
none, and over all of `Source.externNames` the two `USize` names, the two `UInt64` names, the
ten `ofNat` names, the five `ofInt` names and the five `ofBitVec` names are the only ones with a
domain. The checks are
`#guard_msgs` of `#eval`s, evaluated when this module is elaborated.
-/

namespace LeanCodegenTest.Header.Domain

open Lean Meta LeanCodegen.Tactic.Header

/--
info: #["USize.toNat: small: n.toNat < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64 (LeanCodegen.Source.Model.Prim.usizeToNat)",
  "USize.toBitVec: small: n.toNat < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64 (LeanCodegen.Source.Model.Prim.usizeToNat)",
  "UInt64.toNat: small: n.toNat < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64 (LeanCodegen.Source.Model.Prim.uint64ToNat)",
  "UInt8.ofNat: small: n < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64 (LeanCodegen.Source.Model.Prim.uintOfNat)",
  "USize.ofNat: small: n < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64 (LeanCodegen.Source.Model.Prim.uintOfNat)",
  "Int8.ofNat: small: n < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64 (LeanCodegen.Source.Model.Prim.uintOfNat)",
  "ISize.ofNat: small: n < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64 (LeanCodegen.Source.Model.Prim.uintOfNat)",
  "Int8.ofInt: small: LeanCodegen.Source.Model.IntSmall i (LeanCodegen.Source.Model.Prim.intOfInt)",
  "ISize.ofInt: small: LeanCodegen.Source.Model.IntSmall i (LeanCodegen.Source.Model.Prim.intOfInt)",
  "UInt8.ofBitVec: small: n < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64 (LeanCodegen.Source.Model.Prim.uintOfBitVec)",
  "USize.ofBitVec: small: n < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64 (LeanCodegen.Source.Model.Prim.uintOfBitVec)"]
-/
#guard_msgs in
#eval stepDomains #[``USize.toNat, ``USize.toBitVec, ``UInt8.toNat, ``UInt8.add, ``Nat.add,
  ``Nat.decEq, ``UInt64.toNat, ``UInt8.ofNat, ``USize.ofNat, ``Int8.ofNat, ``ISize.ofNat,
  ``Int8.ofInt, ``ISize.ofInt, ``UInt8.ofBitVec, ``USize.ofBitVec]

/--
info: [`USize.toNat, `USize.toBitVec, `UInt64.toNat, `UInt64.toBitVec, `UInt8.ofNat, `UInt16.ofNat, `UInt32.ofNat,
  `UInt64.ofNat, `USize.ofNat, `Int8.ofNat, `Int16.ofNat, `Int32.ofNat, `Int64.ofNat, `ISize.ofNat, `Int8.ofInt,
  `Int16.ofInt, `Int32.ofInt, `Int64.ofInt, `ISize.ofInt, `UInt8.ofBitVec, `UInt16.ofBitVec, `UInt32.ofBitVec,
  `UInt64.ofBitVec, `USize.ofBitVec]
-/
#guard_msgs in
#eval show MetaM (List Name) from do
  let names := LeanCodegen.Source.externNames.toArray
  return (← names.filterM fun name => return !(← stepDomains #[name]).isEmpty).toList

end LeanCodegenTest.Header.Domain
