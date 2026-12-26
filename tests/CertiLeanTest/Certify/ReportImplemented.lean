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
the theorems about the definition of that end (`definitionRoles`), or the rejection of the end. An entry whose reason is
another, or whose end has no entry in the report, stays as it is.

The first test has made-up certificates with a theorem in every place where an entry can have one. The second takes a real
one from `certilean`. Both read the JSON of the whole row, so a theorem in any field counts.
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
def counted (x : UInt32) : UInt32 := x
@[implemented_by counted] def onCounted (x : UInt32) : UInt32 := x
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
    listed := #[("returns", "returns"), ("computes", "computes"), ("total", "total"), ("headerRow", "row")].map
      fun (role, suffix) => { role, claim := theoremOf f suffix, reading := { premises? := some #[], scope := "" } }
    otherAssumptions := #[(theoremOf f "total", #[`a]), (theoremOf f "row", #[`b]), (theoremOf f "cell", #[`b])]
    statements? := some #[row "refines", row "returns", row "total", row "warmTotal"] }
  let replaced (f target : Name) : Entry := {
    name := f, externs := #[], others := #[]
    verdict := .rejected { phase := "R (record)", reason := replacedReason f target } }
  -- The theorem about what the body of `counted` computes is in front, and the claim about its code has a premise.
  let ofCode : ClaimReading := { premises? := some #["q"], scope := "the code of counted" }
  let entry := certified ``counted .refines
  let computesFirst := { entry with
    listed := entry.listed.push { role := "refines", claim := theoremOf ``counted "refines", reading := ofCode }
    codeFront? := some (theoremOf ``counted "refines", ofCode) }.withFront (theoremOf ``counted "computes")
      { premises? := some #[], scope := "" }
  let entries : Array Entry := #[certified ``slow .refines, replaced ``fast ``slow,
    replaced ``chained ``fast, replaced ``opaqueConstant ``slow,
    { name := ``broken, externs := #[], others := #[]
      verdict := .rejected { phase := "G (residual)", reason := "a hole" } },
    replaced ``onBroken ``broken, certified ``computing .computes,
    replaced ``onComputing ``computing, computesFirst, replaced ``onCounted ``counted, replaced ``onAbsent ``absent,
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
        entry.warmTotal?.isNone && entry.listed.map (·.role) == #["headerRow"] &&
        entry.otherAssumptions.map (·.1) == #[theoremOf ``slow "row", theoremOf ``slow "cell"] &&
        entry.statements?.map (·.size) == some 1 do
      throwError "{f} keeps a theorem about the definition of slow"
    unless reasonHas entry "no total correctness claim: implemented_by: the claims are about the code of" do
      throwError "{f} has no reason for its missing total correctness claim"
  let entry ← find ``opaqueConstant
  unless entry.verdict matches .certified _ && reasonHas entry "is an opaque constant" do
    throwError "opaqueConstant is not certified with the reason of an opaque constant"
  -- With a theorem about the definition in front, `f` gets the claim about the code in its place.
  let entry ← find ``counted
  unless entry.countedClaim? == some (theoremOf ``counted "computes") && entry.premises.isEmpty do
    throwError "counted does not have the theorem about what it computes in front"
  let entry ← find ``onCounted
  unless entry.reported? == some (theoremOf ``counted "refines") && entry.countedClaim?.isNone &&
      entry.premises == #["q"] && entry.level1Scope == ofCode.scope && entry.listed.map (·.role) == #["headerRow"] do
    throwError "onCounted does not get the claim about the code of counted"
  -- No field of the row of another function names a theorem about the definition of `g`.
  for entry in result do
    let text := (entry.json false).compress
    for g in [``slow, ``computing, ``counted] do
      if entry.name == g then continue
      for suffix in ["returns", "returnsAtCalls", "computes", "total", "warmTotal"] do
        if (text.splitOn (theoremOf g suffix).toString).length > 1 then
          throwError "the row of {entry.name} names {theoremOf g suffix}"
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

/-! ## A real certificate -/

set_option linter.unusedVariables false in
/-- The number 200, whatever the arguments are. Its certificate says what the function returns, what its body computes and
that each call ends. -/
def always (x : UInt8) (y : UInt32) : UInt16 := 200

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean always

set_option linter.unusedVariables false in
/-- The number 0. Compiled code runs `always` for it and returns 200. -/
@[implemented_by always] def never (x : UInt8) (y : UInt32) : UInt16 := 0

-- The row of `always` has all of these theorems, and that of `never` only the claim about the C code.
run_meta do
  let env ← getEnv
  let ns := ``always ++ `certified
  let verdict : Certified := {
    fragment := "straightLine", refines := ns ++ `refines, returns? := some (ns ++ `returns)
    returnsValue? := some (ns ++ `returnsValue), total? := some (ns ++ `total), axioms := #[], kernelHeartbeats := #[] }
  let claims ← rowClaims ``always verdict ((certificateSuffixes.map (ns ++ ·)).toArray.filter env.contains) none
  let entry : Entry := {
    name := ``always, externs := #[], others := #[], verdict := .certified verdict
    listed := claims.listed, codeFront? := claims.codeFront? }
  let rows := replaceImplemented env #[entry.withFront claims.claim.reported claims.front,
    { name := ``never, externs := #[], others := #[]
      verdict := .rejected { phase := "R (record)", reason := replacedReason ``never ``always } }]
  -- This straight-line certificate emits four theorems. Check the exact set
  -- and still look for an unexpected computes in both rows. The counted
  -- fixture above checks that an actual computes claim cannot be transferred.
  let emitted := ["refines", "returns", "returnsValue", "total"]
  let theorems := "computes" :: emitted
  unless theorems.filter (fun suffix => env.contains (ns.str suffix)) == emitted do
    throwError "unexpected straight-line certificate for always"
  let named := rows.map fun row => theorems.filter fun suffix =>
    ((row.json false).compress.splitOn s!"\"{ns}.{suffix}\"").length > 1
  unless named == #[emitted, ["refines"]] do throwError "the rows of always and never name {named}"

end CertiLeanTest.ReportImplemented
