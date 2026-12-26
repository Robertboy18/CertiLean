/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Main

/-!
# The entry of a function with `@[implemented_by]`

`replaceImplemented` gives a function with `@[implemented_by]` that the decision rejected with
`replacedReason` the entry of the end of its chain: the compiler IR → C refinement claims of a refinement, without
the return, total and warm-total theorems, or the rejection of the end; an entry whose reason is
another, or whose end has no entry in the report, stays as it is.
-/

namespace CertiLeanTest.ReportImplemented

open Lean CertiLean.Tactic.Certify CertiLeanCertify

def slow (x : UInt32) : UInt32 := x
@[implemented_by slow] def fast (x : UInt32) : UInt32 := x
@[implemented_by fast] def chained (x : UInt32) : UInt32 := x
@[implemented_by slow] opaque opaqueConstant : UInt32 → UInt32
def broken (x : UInt32) : UInt32 := x
@[implemented_by broken] def onBroken (x : UInt32) : UInt32 := x
def computing (x : UInt32) : UInt32 := x
@[implemented_by computing] def onComputing (x : UInt32) : UInt32 := x
def absent (x : UInt32) : UInt32 := x
@[implemented_by absent] def onAbsent (x : UInt32) : UInt32 := x
@[implemented_by slow] def otherReason (x : UInt32) : UInt32 := x

run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let theoremOf (f : Name) (suffix : String) : Name := f ++ `certified ++ Name.mkSimple suffix
  let row (role : String) : Json := Json.mkObj [("role", toJson role)]
  let certified (f : Name) (kind : CertificateKind) : Entry := {
    name := f, externs := #["lean_certify_test (C)"], others := #[], premises := #["p"]
    verdict := .certified {
      fragment := "counted", refines := theoremOf f "refines", kind
      returns? := some (theoremOf f "returns"), returnsAtCalls? := some (theoremOf f "returnsAtCalls")
      total? := some (theoremOf f "total"), axioms := #[], kernelHeartbeats := #[] }
    warmTotal? := some (theoremOf f "warmTotal")
    listedPremises := #[("returns", theoremOf f "returns", some #[]),
      ("total", theoremOf f "total", some #[]), ("headerRow", theoremOf f "row", some #[])]
    statements? := some #[row "refines", row "returns", row "total", row "warmTotal"] }
  let replaced (f target : Name) : Entry := {
    name := f, externs := #[], others := #[]
    verdict := .rejected { phase := "R (record)", reason := replacedReason f target } }
  let entries : Array Entry := #[certified ``slow .refines, replaced ``fast ``slow,
    replaced ``chained ``fast, replaced ``opaqueConstant ``slow,
    { name := ``broken, externs := #[], others := #[]
      verdict := .rejected { phase := "G (residual)", reason := "a hole" } },
    replaced ``onBroken ``broken, certified ``computing .computes,
    replaced ``onComputing ``computing, replaced ``onAbsent ``absent,
    { replaced ``otherReason ``slow with
      verdict := .rejected { phase := "R (record)", reason := "another reason" } }]
  let result := replaceImplemented env entries
  let find (f : Name) : CoreM Entry := do
    let some entry := result.find? (·.name == f) | throwError "no entry of {f}"
    return entry
  let reasonHas (entry : Entry) (part : String) : Bool := match entry.verdict with
    | .certified claims => claims.totalReason?.any fun reason => (reason.splitOn part).length == 2
    | .rejected rejection => (rejection.reason.splitOn part).length == 2
  -- `fast` and `chained` (whose chain ends at `slow`) get the compiler IR → C refinement claims of `slow`.
  for f in [``fast, ``chained] do
    let entry ← find f
    let .certified claims := entry.verdict | throwError "{f} is not certified"
    unless entry.implementation? == some ``slow && claims.refines == theoremOf ``slow "refines" &&
        entry.premises == #["p"] && entry.externs == #["lean_certify_test (C)"] do
      throwError "{f} does not get the level-(1) claims of slow"
    unless claims.returns?.isNone && claims.returnsAtCalls?.isNone && claims.total?.isNone &&
        entry.warmTotal?.isNone && entry.listedPremises.map (·.1) == #["headerRow"] &&
        entry.statements?.map (·.size) == some 1 do
      throwError "{f} keeps a theorem about the definition of slow"
    unless reasonHas entry "no total correctness claim: implemented_by: the claims are about the code of" do
      throwError "{f} has no reason for its missing total correctness claim"
  let entry ← find ``opaqueConstant
  unless entry.verdict matches .certified _ && reasonHas entry "is an opaque constant" do
    throwError "opaqueConstant is not certified with the reason of an opaque constant"
  -- A rejected end, or one certified by a theorem about its definition, leaves `f` rejected.
  for (f, part) in [(``onBroken, "is not certified: G (residual): a hole"),
      (``onComputing, "a theorem about its definition (computes)")] do
    let entry ← find f
    unless entry.verdict matches .rejected _ && reasonHas entry part do
      throwError "{f} does not get the rejection of its end"
  -- Without an entry of the end, or with another reason, the entry stays as it is.
  for f in [``onAbsent, ``otherReason] do
    let entry ← find f
    unless entry.verdict matches .rejected _ && entry.implementation?.isNone do
      throwError "{f} changed"
  unless result.size == entries.size do throwError "entries added or dropped"
  logInfo "checked the entries of implemented_by functions"

end CertiLeanTest.ReportImplemented
