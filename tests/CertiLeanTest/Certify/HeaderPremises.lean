/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanCertify.Claim
import CertiLeanCertify.Extern

/-!
# The premises of the claims about header functions

A claim about a header function holds of every program, of every choice of different local names of the C function, and
for some functions on 64-bit targets only, which the field `headerRow` of the report states. The report has no further
premise from these (`unlistedPremises`). This test certifies every function with `@[extern]` that has a header row,
as the command does, and reads all the claims that the report lists for it. The claim that the report puts first has no
premise: a row whose tie has a condition on the memory of the caller is also certified on the constructed caller graphs.
-/

namespace CertiLeanTest.Certify.HeaderPremises

open Lean CertiLeanCertify
open CertiLean.Tactic.Certify (headerRow? certified.callerHeaps)
open CertiLean.Tactic.Header (isPlatformPremise)

run_meta do
  let env ← getEnv
  let context : Context :=
    { fileName := "HeaderPremises", fileMap := default, options := certified.callerHeaps.set {} true }
  let mut roles : Std.TreeMap String Nat := {}
  let mut platforms : Nat := 0
  let mut conditional : Array Name := #[]
  for (function, _) in env.constants do
    unless (getExternNameFor env `c function).isSome && (Compiler.getImplementedBy? env function).isNone do continue
    let some row ← headerRow? function | continue
    let some (.certified certified, some after) ← headerVerdict? context env (some env) function
      | throwError "{function} has a header row and no certificate"
    let added := addedTheorems env after
    let claim ← withEnv after do reportedClaim function certified.refines added
    unless claim.premises? == some #[] do conditional := conditional.push function
    let listed := certificateRoles after function certified claim added (some row.row)
    let row := row.ofClaims after listed
    for (role, claim) in listed do
      let some info := after.find? claim | throwError "{claim} is no theorem"
      let unlisted := unlistedPremises after claim info.type
      unless unlisted.isEmpty do throwError "the report names {unlisted} for {claim}"
      if (leadingBinders info.type).any (isPlatformPremise ·.2) then
        unless row.platform do throwError "the header row does not state the platform of {claim}"
        platforms := platforms + 1
      roles := roles.insert role (roles.getD role 0 + 1)
  unless conditional.isEmpty do throwError "the claims of {conditional} have premises"
  -- Each kind of claim is among those read, and so are claims for 64-bit targets.
  for role in ["computes", "total", "refines", "headerRow", "refines_graph"] do
    unless roles.contains role do throwError "no claim has the role {role}: {roles.toList}"
  unless platforms > 0 do throwError "no claim is for 64-bit targets only"

/-! A claim that asks for a 64-bit target although its row does not: the report states it in the header row. -/

/-- The claim of `UInt16.complement` for 64-bit targets only. -/
def function : Name := ``UInt16.complement

run_meta do
  let env ← getEnv
  let context : Context := { fileName := "HeaderPremises", fileMap := default, options := {} }
  let some row ← headerRow? function | throwError "no header row"
  let some (.certified certified, some after) ← headerVerdict? context env (some env) function
    | throwError "no certificate"
  withEnv after do
    let type := (← getConstInfo certified.refines).type
    let platform ← Meta.mkEq (mkConst ``System.Platform.numBits) (mkNatLit 64)
    let name := function ++ `certified.beside
    addDecl <| .thmDecl
      { name, levelParams := [], type := .forallE `platform platform type .default
        value := .lam `platform platform (mkConst certified.refines) .default }
    let after ← getEnv
    let claims := [("computes", certified.refines)]
    unless !row.platform && !(row.ofClaims after claims).platform && (row.ofClaims after (("beside", name) :: claims)).platform do
      throwError "the header row does not state the platform of the claims"

end CertiLeanTest.Certify.HeaderPremises
