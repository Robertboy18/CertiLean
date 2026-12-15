/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Names
import CertiLeanAsm.Record
import CertiLean.Tactic.Certify.Certify

/-!
# Certification of imported declarations

`certilean_imported f` certifies the C code of a declaration `f` of an imported module `M` as
CertiLean's `certilean f` certifies a declaration of the current module, and adds the same
declarations under `f.certified` with the same statements (`f.certified.input`, `f.certified.refines` or,
on the call route, `f.certified.computes`, `f.certified.returns`, `f.certified.total`,
`f.certified.returnsValue`, ..., whichever the route of `f` adds). It differs from
`certilean f` only in the recording step (R) and the bridge step (B):
* R: the recording is `recordImported #[f]` (`CertiLean.Record`), computed in the environment of
  `M` elaborated again from its source; CertiLean's `kindRejection f` (extern, implemented by
  another declaration, unsafe, no impure LCNF declaration) runs in that environment, and the
  recording is refused when it is over certify's size limit (`Size.tooLarge?`). It is added as
  `f.certified.record` by CertiLean's `addRecorded`.
* B: `bridgeCheck` of the recording runs inside `recordImported`, in the elaborated environment,
  whose main module is `M`; the current module has no impure LCNF declaration of `f`, so the bridge
  step of `certilean` cannot run here.
The other steps are CertiLean's `certifyRecorded` on the recording, called as
`certifyDeclaration` calls it; then the axioms of the theorems are checked as `certilean`
checks them (`Axioms.assertAxioms`, `propext`, `Classical.choice` and `Quot.sound`).

Trusted: the kernel checks every theorem the command adds, about the quoted recording. That the
recording is what Lean's compiler and C emitter compute for the elaborated source, and that this
source agrees with the build of `M` at the recorded declarations (kernel declarations, IR and the
emitter's environment answers), are the checks of `recordImported`, run in the interpreter; what
they leave unchecked is listed in `CertiLean.Record`.

The tests at the end: refusals (a declaration of the current module, a theorem without compiled
code, an `extern` function, a name that two imported modules declare `private`, a second
certification), and `certilean_imported` at eight functions of
Lean's `Init` and `Std` with scalar arguments and a scalar result whose modules elaborate in a few
seconds; each certifies one function, for all its arguments as the theorems of its route state.
Their certificates are declarations of this module, which every importing module sees.
-/

namespace CertiLean.Certify

open Lean Elab Command
open CertiLean.Tactic CertiLean.Tactic.Certify

/-- The certification of the declaration `f` of an imported module: `certifyRecorded` (with the
constructor counts, the `Option` parameter test and the reason for no `total` of `f`, as
`certifyDeclaration` passes them) on the recording `recordImported #[f] (kindRejection f)`, added
as `f.certified.record` by `addRecorded`. Rejects in the phase `R (record)` when a constant
`f.certified.s` of `certificateSuffixes` exists already, `f` is of the current module, or
`recordImported` fails (its message), and when the recording is over the size limit
(`Size.tooLarge?`). -/
def certifyImported (f : Name) : DecisionM Certified := do
  let ns := f ++ `certified
  for suffix in certificateSuffixes do
    if (← getEnv).contains (ns ++ suffix) then
      reject "R (record)" s!"{ns ++ suffix} exists already; certilean_imported adds it"
  if ((← getEnv).getModuleIdxFor? f).isNone then
    reject "R (record)" s!"{f} is a declaration of this module, not of an imported one \
      (use certilean)"
  let recording ← inPhase "R (record)" (Record.recordImported #[f] (kindRejection f))
  if let some reason := Size.tooLarge? recording then
    reject "R (record)" reason
  let (_, recording) ← addRecorded recording
  certifyRecorded f recording (← constructorCounts f) (← optionParameter f) none
    (← noTotalReason? f)

/-- `certilean_imported f` adds the declarations under `f.certified` that `certilean f` adds for
a declaration of the current module, for the declaration `f` of an imported module
(`certifyImported`), and checks that the theorems among them (`refines` or `computes`, `returns`,
`total`, `returnsAtCalls`, `returnsValue`) use no axiom beyond `propext`, `Classical.choice` and
`Quot.sound`. `f` is a global constant or, by its name as written, the `private` declaration of one
imported module (`CertiLean.resolveConst`), whose certificates are then under its private name
`_private.M.0.f.certified`. When `certifyImported` rejects `f`, the command adds nothing and fails
with `certilean_imported: <phase>: <reason>`. -/
elab "certilean_imported " id:ident : command => do
  let f ← liftCoreM <| resolveConst id
  let saved ← getEnv
  match ← liftTermElabM (certifyImported f).run with
  | .error rejection =>
      setEnv saved
      throwError "certilean_imported: {rejection.phase}: {rejection.reason}"
  | .ok certified =>
      trace[CertiLean.kernel] "certilean_imported {f}: {certified.fragment}; heartbeats: \
        {certified.kernelHeartbeats.toList}"
      Axioms.assertAxioms
        (#[certified.refines] ++ certified.returns?.toArray ++ certified.total?.toArray ++
          certified.returnsAtCalls?.toArray ++ certified.returnsValue?.toArray)
        Axioms.defaultAllowed

/-! ## Refusals -/

/-- error: certilean_imported: R (record): CertiLean.Certify.certifyImported is a declaration of
this module, not of an imported one (use certilean) -/
#guard_msgs in
certilean_imported certifyImported

/-- error: certilean_imported: R (record): record_imported: Nat.add_comm has no compiled code in
Init.Data.Nat.Basic -/
#guard_msgs in
certilean_imported Nat.add_comm

/-- error: certilean_imported: R (record): extern: implemented by the C function
lean_bool_to_uint32 -/
#guard_msgs in
certilean_imported Bool.toUInt32

/-- error: Lean.Elab.Command.typelessBinder? is a private declaration of more than one imported
module: Lean.Elab.MutualInductive, Lean.Elab.BuiltinCommand -/
#guard_msgs in
certilean_imported Lean.Elab.Command.typelessBinder?

/-! ## Functions of `Init` and `Std`

Each accepted declaration below gets the theorems of its route (one function each, for all its
arguments as the theorems state): `Char.isUpper` and `Char.toUpper` on the line route
(`refines`, `returns`, `total`); `Bool.xor`, `Bool.and'` and `Ordering.isEq` on the casesLine
route (`refines`, `returns`, `total`, `returnsValue`); `Char.isAlpha`, `UInt8.toAsciiLower` and
`Std.DHashMap.Internal.scrambleHash` on the call route (`computes`, `total`, `returns`). These
certificates are declarations of this module: an importing module uses them, and
`certilean_imported` refuses to add them a second time. -/

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean_imported Char.isUpper

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean_imported Char.toUpper

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean_imported Bool.xor

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean_imported Bool.and'

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean_imported Ordering.isEq

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean_imported Char.isAlpha

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean_imported UInt8.toAsciiLower

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean_imported Std.DHashMap.Internal.scrambleHash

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

/-- error: certilean_imported: R (record): Bool.xor.certified.record exists already; certilean_imported
adds it -/
#guard_msgs in
certilean_imported Bool.xor

end CertiLean.Certify
