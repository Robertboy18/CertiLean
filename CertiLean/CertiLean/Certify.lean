/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Names
import CertiLean.Record
import LeanCodegen.Tactic.Codegen.Certify

/-!
# Certification of imported declarations

`certify_imported f` certifies the C code of a declaration `f` of an imported module `M` as
LeanCodegen's `certify_codegen f` certifies a declaration of the current module, and adds the same
declarations under `f.codegen` with the same statements (`f.codegen.input`, `f.codegen.refines` or,
on the call route, `f.codegen.computes`, `f.codegen.returns`, `f.codegen.total`,
`f.codegen.returnsValue`, ..., whichever the route of `f` adds). It differs from
`certify_codegen f` only in the recording step (R) and the bridge step (B):
* R: the recording is `recordImported #[f]` (`CertiLean.Record`), computed in the environment of
  `M` elaborated again from its source; LeanCodegen's `kindRejection f` (extern, implemented by
  another declaration, unsafe, no impure LCNF declaration) runs in that environment, and the
  recording is refused when it is over certify's size limit (`Size.tooLarge?`). It is added as
  `f.codegen.record` by LeanCodegen's `addRecorded`.
* B: `bridgeCheck` of the recording runs inside `recordImported`, in the elaborated environment,
  whose main module is `M`; the current module has no impure LCNF declaration of `f`, so the bridge
  step of `certify_codegen` cannot run here.
The other steps are LeanCodegen's `certifyRecorded` on the recording, called as
`certifyDeclaration` calls it; then the axioms of the theorems are checked as `certify_codegen`
checks them (`Axioms.assertAxioms`, `propext`, `Classical.choice` and `Quot.sound`).

Trusted: the kernel checks every theorem the command adds, about the quoted recording. That the
recording is what Lean's compiler and C emitter compute for the elaborated source, and that this
source agrees with the build of `M` at the recorded declarations (kernel declarations, IR and the
emitter's environment answers), are the checks of `recordImported`, run in the interpreter; what
they leave unchecked is listed in `CertiLean.Record`.

The tests at the end: refusals (a declaration of the current module, a theorem without compiled
code, an `extern` function, a name that two imported modules declare `private`, a second
certification), and `certify_imported` at eight functions of
Lean's `Init` and `Std` with scalar arguments and a scalar result whose modules elaborate in a few
seconds; each certifies one function, for all its arguments as the theorems of its route state.
Their certificates are declarations of this module, which every importing module sees.
-/

namespace CertiLean.Certify

open Lean Elab Command
open LeanCodegen.Tactic LeanCodegen.Tactic.Codegen

/-- The certification of the declaration `f` of an imported module: `certifyRecorded` (with the
constructor counts, the `Option` parameter test and the reason for no `total` of `f`, as
`certifyDeclaration` passes them) on the recording `recordImported #[f] (kindRejection f)`, added
as `f.codegen.record` by `addRecorded`. Rejects in the phase `R (record)` when a constant
`f.codegen.s` of `certificateSuffixes` exists already, `f` is of the current module, or
`recordImported` fails (its message), and when the recording is over the size limit
(`Size.tooLarge?`). -/
def certifyImported (f : Name) : DecisionM Certified := do
  let ns := f ++ `codegen
  for suffix in certificateSuffixes do
    if (← getEnv).contains (ns ++ suffix) then
      reject "R (record)" s!"{ns ++ suffix} exists already; certify_imported adds it"
  if ((← getEnv).getModuleIdxFor? f).isNone then
    reject "R (record)" s!"{f} is a declaration of this module, not of an imported one \
      (use certify_codegen)"
  let recording ← inPhase "R (record)" (Record.recordImported #[f] (kindRejection f))
  if let some reason := Size.tooLarge? recording then
    reject "R (record)" reason
  let (_, recording) ← addRecorded recording
  certifyRecorded f recording (← constructorCounts f) (← optionParameter f) none
    (← noTotalReason? f)

/-- `certify_imported f` adds the declarations under `f.codegen` that `certify_codegen f` adds for
a declaration of the current module, for the declaration `f` of an imported module
(`certifyImported`), and checks that the theorems among them (`refines` or `computes`, `returns`,
`total`, `returnsAtCalls`, `returnsValue`) use no axiom beyond `propext`, `Classical.choice` and
`Quot.sound`. `f` is a global constant or, by its name as written, the `private` declaration of one
imported module (`CertiLean.resolveConst`), whose certificates are then under its private name
`_private.M.0.f.codegen`. When `certifyImported` rejects `f`, the command adds nothing and fails
with `certify_imported: <phase>: <reason>`. -/
elab "certify_imported " id:ident : command => do
  let f ← liftCoreM <| resolveConst id
  let saved ← getEnv
  match ← liftTermElabM (certifyImported f).run with
  | .error rejection =>
      setEnv saved
      throwError "certify_imported: {rejection.phase}: {rejection.reason}"
  | .ok certified =>
      trace[LeanCodegen.kernel] "certify_imported {f}: {certified.fragment}; heartbeats: \
        {certified.kernelHeartbeats.toList}"
      Axioms.assertAxioms
        (#[certified.refines] ++ certified.returns?.toArray ++ certified.total?.toArray ++
          certified.returnsAtCalls?.toArray ++ certified.returnsValue?.toArray)
        Axioms.defaultAllowed

/-! ## Refusals -/

/-- error: certify_imported: R (record): CertiLean.Certify.certifyImported is a declaration of
this module, not of an imported one (use certify_codegen) -/
#guard_msgs in
certify_imported certifyImported

/-- error: certify_imported: R (record): record_imported: Nat.add_comm has no compiled code in
Init.Data.Nat.Basic -/
#guard_msgs in
certify_imported Nat.add_comm

/-- error: certify_imported: R (record): extern: implemented by the C function
lean_bool_to_uint32 -/
#guard_msgs in
certify_imported Bool.toUInt32

/-- error: Lean.Elab.Command.typelessBinder? is a private declaration of more than one imported
module: Lean.Elab.MutualInductive, Lean.Elab.BuiltinCommand -/
#guard_msgs in
certify_imported Lean.Elab.Command.typelessBinder?

/-! ## Functions of `Init` and `Std`

Each accepted declaration below gets the theorems of its route (one function each, for all its
arguments as the theorems state): `Char.isUpper` and `Char.toUpper` on the line route
(`refines`, `returns`, `total`); `Bool.xor`, `Bool.and'` and `Ordering.isEq` on the casesLine
route (`refines`, `returns`, `total`, `returnsValue`); `Char.isAlpha`, `UInt8.toAsciiLower` and
`Std.DHashMap.Internal.scrambleHash` on the call route (`computes`, `total`, `returns`). These
certificates are declarations of this module: an importing module uses them, and
`certify_imported` refuses to add them a second time. -/

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certify_imported Char.isUpper

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certify_imported Char.toUpper

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certify_imported Bool.xor

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certify_imported Bool.and'

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certify_imported Ordering.isEq

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certify_imported Char.isAlpha

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certify_imported UInt8.toAsciiLower

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certify_imported Std.DHashMap.Internal.scrambleHash

/--
info: Bool.xor.codegen.returnsValue : ∀ (a : Bool × Bool),
  LeanCodegen.EndToEnd.Returns Bool.xor.codegen.program Bool.xor.codegen.function
    [LeanCodegen.Runtime.Scalar.uint8 a.fst.toUInt8, LeanCodegen.Runtime.Scalar.uint8 a.snd.toUInt8]
    (LeanCodegen.Runtime.Scalar.uint8 (a.fst ^^ a.snd).toUInt8)
-/
#guard_msgs in
#check @Bool.xor.codegen.returnsValue

/--
info: Std.DHashMap.Internal.scrambleHash.codegen.returns : ∀ (x0 : UInt64),
  LeanCodegen.EndToEnd.Returns Std.DHashMap.Internal.scrambleHash.codegen.program
    Std.DHashMap.Internal.scrambleHash.codegen.function [LeanCodegen.Runtime.Scalar.uint64 x0]
    (LeanCodegen.Runtime.Scalar.uint64 (Std.DHashMap.Internal.scrambleHash x0))
-/
#guard_msgs in
#check @Std.DHashMap.Internal.scrambleHash.codegen.returns

/-- error: certify_imported: R (record): Bool.xor.codegen.record exists already; certify_imported
adds it -/
#guard_msgs in
certify_imported Bool.xor

end CertiLean.Certify
