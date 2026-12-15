/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLean.EndToEnd.EmptyByte.Source
import CertiLean.EndToEnd.ToneOf.Source
import CertiLean.EndToEnd.DropExport.Source

/-!
# A read stored whole in a constructor beside a projection of it

`pairC` is `(paramC.id, paramC)`: the read of the closed constant `paramC` is used twice, once
through the projection `paramC.id` and once whole as a constructor field. The covered read route
takes it with the read owned (`CoveredReadRoute.passes` has a case for a read used as a
constructor field), and the claim is `ReadCallRefines`.

`localsC` and `localsE` (the definition of `CertiLean.EndToEnd.EmptyByte.locals`) also store the
tagged `List.nil` in several constructor fields: the boxed-scalar `let` of it gives the rest of the
body one owned copy per use as an argument (`argumentUses`), so each field finds a copy, and both
are certified.

`localsT` (the definition of `CertiLean.EndToEnd.ToneOf.locals`) reads six closed constants and
projects each read right after it: a projection `let y := x.i` of an object type between the owned
reads keeps its local borrowed (`checkPersistentReads`, `PersistentReadReady.projection`), and the
reads go on after it, so it is certified.

`twiceC` stores the read whole in two constructor fields: the compiler extracts the pair of the two
reads as the closed constant `twiceC._closed_0`, read after the projection `paramC.id`. Since the
reads go on after a projection, that read is an owned read too, and `twiceC` is certified.

`dupC` stores the read whole in two constructor fields beside the argument stored twice, which the
ground route does not take (the `inc` of the argument is not persistent). The `inc` of a persistent
value adds no owned copy, but the read value is persistent, so the read joins the owned locals of
the rest once per use as an argument (`checkPersistentReads`, `argumentUses`): each field finds a
copy, and `dupC` is certified with the claim of owned reads, `ReadCallRefines`.

`infoC` (the definition of `CertiLean.EndToEnd.DropExport.information`) reads the constant
`DropExport.internalDeclaration` and projects its signature; the reads of the two closed C names
come after the unboxed scalar literal `0` of an enum field `.ordinary` (a `uint8` after lowering).
The literal's local is owned and the reads go on after it (`checkPersistentReads`,
`PersistentReadReady.scalarLiteral`), so `infoC` is certified with the claim of owned reads.

`declC` (the definition of `CertiLean.EndToEnd.DropExport.declaration`) reads closed constants
and projects one of them; between the reads come the boxed scalar `Option.none`, a nonpersistent
`inc` of the projection, which makes its local owned, constructors whose fields are owned locals
and the stores `sset` of their scalar fields. Each of these keeps the reads going
(`checkPersistentReads`, `PersistentReadReady.boxedScalar`, `inc`, `reference`, `scalarSet`), so
`declC` is certified with the claim of owned reads. Its claim elaborates in more than the default
heartbeats.

`codeC` (the definition of `CertiLean.EndToEnd.DropExport.code`, beside `letDeclarationC`, the
definition of `DropExport.letDeclaration`) calls the member `letDeclarationC` on its argument,
projects the call's result and reads closed constants after it. The call and the projection of its
result keep the reads going (`checkPersistentReads`, `PersistentReadReady.call`, `projection`), so
`codeC` is certified with the claim of owned reads.
-/

open CertiLean CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318

namespace CertiLeanTest.Heap.CoveredReadCtor

structure ParamC where
  id : Nat
  name : String
  wide : Bool

/-- An ordinary constant: its initializer calls `lean_mk_array`. -/
def paramC : ParamC := ⟨(Array.replicate 3 7).size, "e", false⟩

/-- A table of parameters and `let`s, with the empty list as default. -/
structure TableC where
  params : List (Nat × ParamC) := []
  lets : List Nat := []

/-- A projection of the read and the read itself under one constructor. -/
def pairC : Nat × ParamC := (paramC.id, paramC)

certilean_record pairC

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean pairC

/-- A projection of the read and the read itself in two fields. -/
def twiceC : Nat × ParamC × ParamC := (paramC.id, paramC, paramC)

certilean_record twiceC

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean twiceC

/-- The read and its projection under constructors that share the tagged `List.nil`. -/
def localsC : TableC where
  params := [(paramC.id, paramC)]

certilean_record localsC

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean localsC

/-- The definition of `CertiLean.EndToEnd.EmptyByte.locals`. -/
def localsE : Resolve.LocalTable where
  params := [(EmptyByte.internalParameter.fvarId, EmptyByte.internalParameter)]

certilean_record localsE

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean localsE

/-- The definition of `CertiLean.EndToEnd.ToneOf.locals`. -/
def localsT : Resolve.LocalTable where
  letDecls := [
    (EndToEnd.redLet.fvarId, EndToEnd.redLet),
    (ToneOf.internalCallLet.fvarId, ToneOf.internalCallLet),
    (EndToEnd.blueLet.fvarId, EndToEnd.blueLet),
    (EndToEnd.greenLet.fvarId, EndToEnd.greenLet)]
  params := [
    (ToneOf.internalToneOfParameter.fvarId, ToneOf.internalToneOfParameter),
    (ToneOf.internalToneParameter.fvarId, ToneOf.internalToneParameter)]

certilean_record localsT

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean localsT

/-- The read whole in two fields, beside the argument in two fields. -/
def dupC (n : Nat) : ParamC × Nat × Nat × ParamC := (paramC, n, n, paramC)

certilean_record dupC

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean dupC

-- `dupC` has the claim of owned reads.
run_meta do
  unless ((← Lean.getConstInfo ``dupC.certified.refines).type.find?
      (·.isConstOf ``CertiLean.CompCert.V318.Concrete.Runtime.ReadCallRefines)).isSome do
    throwError "dupC.certified.refines is not stated in ReadCallRefines"

/-- The definition of `CertiLean.EndToEnd.DropExport.information`. -/
def infoC : Direct.FunctionInfo where
  signature := DropExport.internalDeclaration.toSignature
  cName := "t3_drop_export"
  declarationCName := "t3_drop_export"
  initName := "_init_t3_drop_export"
  referenceMode := .ordinary
  declarationMode := .ordinary
  callMode := .ordinary

certilean_record infoC

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
certilean infoC

-- `infoC` has the claim of owned reads.
run_meta do
  unless ((← Lean.getConstInfo ``infoC.certified.refines).type.find?
      (·.isConstOf ``CertiLean.CompCert.V318.Concrete.Runtime.ReadCallRefines)).isSome do
    throwError "infoC.certified.refines is not stated in ReadCallRefines"

open Lean.Compiler.LCNF CertiLean.EndToEnd.DropExport in
/-- The definition of `CertiLean.EndToEnd.DropExport.declaration`. -/
def declC : Decl .impure where
  name := ``dropExport
  levelParams := []
  type := uint32
  params := #[parameter 1 `p obj]
  value := .code (code (.num `_x 1))
  inlineAttr? := some .inline

certilean_record declC

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
set_option maxHeartbeats 2000000 in
certilean declC

-- `declC` has the claim of owned reads.
run_meta do
  unless ((← Lean.getConstInfo ``declC.certified.refines).type.find?
      (·.isConstOf ``CertiLean.CompCert.V318.Concrete.Runtime.ReadCallRefines)).isSome do
    throwError "declC.certified.refines is not stated in ReadCallRefines"

open Lean.Compiler.LCNF in
/-- The definition of `CertiLean.EndToEnd.DropExport.letDeclaration`. -/
def letDeclarationC (binderName : Lean.Name) : LetDecl .impure where
  fvarId := uniqFVarId 2
  binderName := binderName
  type := uint32
  value := .lit (.uint32 7)

open Lean.Compiler.LCNF in
/-- The definition of `CertiLean.EndToEnd.DropExport.code`. -/
abbrev codeC (binderName : Lean.Name) : Code .impure :=
  .dec (uniqFVarId 1) 1 false false none
    (.let (letDeclarationC binderName)
      (.return (letDeclarationC binderName).fvarId))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all, whitespace := lax) in
set_option maxHeartbeats 2000000 in
certilean codeC

-- `codeC` has the claim of owned reads.
run_meta do
  unless ((← Lean.getConstInfo ``codeC.certified.refines).type.find?
      (·.isConstOf ``CertiLean.CompCert.V318.Concrete.Runtime.ReadCallRefines)).isSome do
    throwError "codeC.certified.refines is not stated in ReadCallRefines"

end CertiLeanTest.Heap.CoveredReadCtor
