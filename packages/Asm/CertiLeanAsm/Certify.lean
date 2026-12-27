/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLeanAsm.Names
public import CertiLean.Tactic.Certify.Certify

import all Std.Data.DHashMap.Internal.Index
import all CertiLean.Tactic.Certify.Reduction

@[expose] public section

/-!
# Certification of imported declarations

Tests of CertiLean's `certilean f` at declarations `f` of imported modules of Lean's `Init`
and `Std`. For a compiled declaration of an imported module `M` (not `@[extern]`, not
`@[implemented_by]`) the command runs CertiLean's `certifyImported f`
(`CertiLean.Tactic.Certify.Imported`), which differs from the certification of a declaration of
the current module only in the recording step (R) and the bridge step (B):
* R: the recording is `recordImported #[f]`, computed in the environment of `M` elaborated again
  from its source; CertiLean's `kindRejection f` (extern, implemented by another declaration,
  unsafe, no impure LCNF declaration) runs in that environment, and the recording is refused when
  it is over certify's size limit (`Size.tooLarge?`). It is added as `f.certified.record` by
  CertiLean's `addRecorded`.
* B: `bridgeCheck` of the recording runs inside `recordImported`, in the elaborated environment,
  whose main module is `M`; the current module has no impure LCNF declaration of `f`.
The other steps are CertiLean's `certifyRecorded` on the recording; then the axioms of the
theorems (`refines` or `computes`, `returns`, `total`, `returnsAtCalls`, `returnsValue`) are
checked (`Axioms.assertAxioms`, `propext`, `Classical.choice` and `Quot.sound`). `f` is a global
constant or, by its name as written, the `private` declaration of one imported module
(`CertiLean.Tactic.resolveConst`), whose certificates are then under its private name
`_private.M.0.f.certified`. An `@[extern]` declaration takes the header route of `certilean`
(the row of its C function in the header table).

Trusted: the kernel checks every theorem the command adds, about the quoted recording. That the
recording is what Lean's compiler and C emitter compute for the elaborated source, and that this
source agrees with the build of `M` at the recorded declarations (kernel declarations, IR and the
emitter's environment answers), are the checks of `recordImported`, run in the interpreter; what
they leave unchecked is listed in `CertiLean.Tactic.Certify.Imported`.

The tests check two refusals (a theorem without compiled code and a second certification),
the header route at an `extern` function and the certificates of eight functions of Lean's
`Init` and `Std`. Each certificate covers all arguments as stated by its route. Importers can
use the certificates directly. The checks for ambiguous names are in
`CertiLeanAsm.Witness.Ambiguous`.
-/

namespace CertiLean.Certify

/-! ## A theorem without compiled code -/

/-- error: certilean: R (record): record_imported: Nat.add_comm has no compiled code in
Init.Data.Nat.Basic -/
#guard_msgs in
certilean Nat.add_comm

/-! ## An `extern` function: the header route

`Bool.toUInt32` is `@[extern "lean_bool_to_uint32"]`; the header table has the row of that C
function, so `certilean` adds `Bool.toUInt32.certified.computes` and
`Bool.toUInt32.certified.total` from it. -/

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Bool.toUInt32

/-! ## Functions of `Init` and `Std`

Each accepted declaration below gets the theorems of its route (one function each, for all its
arguments as the theorems state): `Char.isUpper` and `Char.toUpper` on the line route
(`refines`, `returns`, `total`); `Bool.xor`, `Bool.and'` and `Ordering.isEq` on the casesLine
route (`refines`, `returns`, `total`, `returnsValue`); `Char.isAlpha`, `UInt8.toAsciiLower` and
`Std.DHashMap.Internal.scrambleHash` on the call route (`computes`, `total`, `returns`). These
certificates are declarations of this module: an importing module uses them, and
`certilean` refuses to add them a second time. -/

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Char.isUpper

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Char.toUpper

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Bool.xor

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Bool.and'

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Ordering.isEq

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Char.isAlpha

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean UInt8.toAsciiLower

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Std.DHashMap.Internal.scrambleHash

/--
info: Bool.xor.certified.returnsValue : ∀ (a : Bool × Bool),
  EndToEnd.Returns Bool.xor.certified.program Bool.xor.certified.function
    [Runtime.Scalar.uint8 a.fst.toUInt8, Runtime.Scalar.uint8 a.snd.toUInt8]
    (Runtime.Scalar.uint8 (a.fst ^^ a.snd).toUInt8)
-/
#guard_msgs in
#check @Bool.xor.certified.returnsValue

/--
info: Std.DHashMap.Internal.scrambleHash.certified.returns : ∀ (x0 : UInt64),
  EndToEnd.Returns Std.DHashMap.Internal.scrambleHash.certified.program
    Std.DHashMap.Internal.scrambleHash.certified.function [Runtime.Scalar.uint64 x0]
    (Runtime.Scalar.uint64 (Std.DHashMap.Internal.scrambleHash x0))
-/
#guard_msgs in
#check @Std.DHashMap.Internal.scrambleHash.certified.returns

/-- error: certilean: R (record): Bool.xor.certified.record exists already; certilean
adds it -/
#guard_msgs in
certilean Bool.xor

end CertiLean.Certify
