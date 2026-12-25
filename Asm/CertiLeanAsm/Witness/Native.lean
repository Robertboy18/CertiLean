/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Native

/-!
# `certified_decide +native` at five goals

Each goal below is proved by `certified_decide +native` (`CertiLeanAsm.Native`): its decision
function is certified with total correctness, its C entry compiled by CompCert4Lean's verified compiler, and
the executable of the printed assembly run once on this machine. Each proof uses exactly one axiom
beyond `propext`, `Classical.choice` and `Quot.sound`: `<root>.native.observed`, the exit status `1`
of that run. The goals are one example each:
- `native_int8` has a negated `Int8` literal, so its decision function has one parameter;
- `native_uint8` has three `UInt8` literals and wraps around;
- `native_nat` has no fixed-width literal, so its decision function has no parameter;
- an `example` takes the namespace `_example` for its root;
- a false goal is refuted: the executable exits with status `0`, an error, and no axiom is added
  (the status check is that of `Native.observe`, the only function that adds the axiom);
- `+native` with `+fast` is an error;
- `default_mode`, `certified_decide` without `+native` in a file that imports
  `CertiLeanAsm.Native`, adds no axiom. With `(share := 0)` its proof is from certified C code.
-/

theorem native_int8 : (-2147483649 : Int8).toInt16 = -1 := by certified_decide +native

/--
info: 'native_int8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 native_int8.certified_decide_1_1.native.observed]
-/
#guard_msgs (whitespace := lax) in
#print axioms native_int8

theorem native_uint8 : (200 : UInt8) + 100 = 44 := by certified_decide +native

/--
info: 'native_uint8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 native_uint8.certified_decide_1_1.native.observed]
-/
#guard_msgs (whitespace := lax) in
#print axioms native_uint8

theorem native_nat : (3 : Nat) + 4 = 7 := by certified_decide +native

/--
info: 'native_nat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 native_nat.certified_decide_1_1.native.observed]
-/
#guard_msgs (whitespace := lax) in
#print axioms native_nat

example : (5 : UInt16) * 3 = 15 := by certified_decide +native

/--
error: certified_decide +native: the proposition is false: the executable of the verified compiler's
assembly
-/
#guard_msgs (substring := true) in
example : (200 : UInt8) + 100 = 45 := by certified_decide +native

/-- error: certified_decide: `+native` goes with neither `+fast` nor `+complete` -/
#guard_msgs in
example : (7 : UInt64) + 1 = 8 := by certified_decide +native +fast

theorem default_mode : (7 : UInt64) + 1 = 8 := by certified_decide (share := 0)

/-- info: 'default_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms default_mode
