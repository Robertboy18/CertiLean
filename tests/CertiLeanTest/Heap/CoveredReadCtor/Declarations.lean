/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanExamples.DropExport.Source

/-!
# Owned reads in the recorded declarations of an example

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
