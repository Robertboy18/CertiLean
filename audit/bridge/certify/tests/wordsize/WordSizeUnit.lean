/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegenCertify.Bridge

/-!
# Tests of the value at the point past the opaque platform word size

`LeanCodegenCertify.Bridge.natValue` and `scalarValue` on closed terms
that compute with `System.Platform.numBits`, which is opaque, so Lean's kernel reduces none of them
to a numeral: `USize.toNat 200` (the result of `LeanCodegenTest.Corpus.Random.sample05`, stuck at
`decide (2 ^ numBits ≤ 200)`) and the `UInt64` of a comparison of the `USize` `0` with `4294967295`
(`Random.sample29`, stuck at the projection `.toBitVec.toFin.1`) each have their numeral with an
equation by the cases of `System.Platform.numBits_eq`; each equation is stated as a theorem here, so
the kernel checks it, with its axioms; `USize.toNat 4294967296` is `0` at 32 bits and `4294967296`
at 64 bits, so it has no numeral and is refused with both values; a term the kernel reduces
(`UInt32.toNat 5`) has its numeral with no equation. The values of `RandomSeed9.sample25`
and `sample66` at their points, by `natValue`'s second search (`arithValue?`), each with an
equation, and a sum that wraps at 32 bits only, refused. `scalarValue` gives the `Scalar` literal of the
result `.usize (USize.toUInt64 200)` with an equation, kernel checked, and of `.uint32 7` by the
kernel's reduction. `pointLiteralDoc` writes the docstring of a literal at the
point: "the kernel reduces" where no part needs the cases of the word size, else "equal to by a
theorem, not by the kernel's reduction" with the positions of the parts that do; its four texts
(reduced, one value by the cases, a list with one element by the cases, a list with all) are
tested. The checks are `#guard_msgs` tests, evaluated when this module is elaborated;
`audit/bridge/certify/tests/run.sh` (check `wordsize-unit`) elaborates it with `lake env lean`, and
its check `wordsize` runs `certify --bridge` on `BridgeWordSize.lean`.
-/

namespace LeanCodegenTest.CertifyWordSize

open Lean Meta Elab LeanCodegenCertify.Bridge

/-- `natValue` at `e`: its numeral and how it is found, by the kernel's reduction or with an
equation, stated as the theorem `name` (`e = n`, which the kernel checks) with its axioms; or
`refused` with those of the phrases `facts` that the reason contains. -/
def report (name : Name) (e : Expr) (facts : List String) : MetaM MessageData := do
  try
    let (n, proof) ← natValue e
    let some proof := proof | return m!"{n}, by the kernel's reduction"
    let type ← mkEq e (mkNatLit n)
    unless ← isDefEq (← inferType proof) type do
      return m!"{n}: the proof is of{indentExpr (← inferType proof)}"
    addDecl (.thmDecl { name, levelParams := [], type, value := proof })
    let axioms ← collectAxioms name
    return m!"{n}, with an equation, kernel checked, axioms \
      {axioms.qsort (·.toString < ·.toString)}"
  catch error =>
    let reason ← error.toMessageData.toString
    return m!"refused: {facts.filter fun f => (reason.splitOn f).length > 1}"

/-- `scalarValue` at `e`: the constructor (its last name), the C type and the numeral of its row,
and how they are found, by the kernel's reduction or with the equation `e = scalarLiteral row n`,
stated as the theorem `name` with its axioms. -/
def scalarReport (name : Name) (e : Expr) : MetaM MessageData := do
  let (row, n, proof) ← scalarValue e
  let (constructor, cType, _) := row
  let some proof := proof
    | return m!"{constructor.getString!} ({cType}) {n}, by the kernel's reduction"
  let type ← mkEq e (scalarLiteral row n)
  unless ← isDefEq (← inferType proof) type do
    return m!"{n}: the proof is of{indentExpr (← inferType proof)}"
  addDecl (.thmDecl { name, levelParams := [], type, value := proof })
  return m!"{constructor.getString!} ({cType}) {n}, with an equation, kernel checked, axioms \
    {(← collectAxioms name).qsort (·.toString < ·.toString)}"

/-- The closed term of `stx`, elaborated. -/
def term (stx : Term) : TermElabM Expr := do
  instantiateMVars (← Term.elabTermAndSynthesize stx none)

/-- info: 200, with an equation, kernel checked, axioms [] -/
#guard_msgs in
run_elab do
  logInfo (← report `LeanCodegenTest.CertifyWordSize.result (← term (← `(USize.toNat 200))) [])

/-- info: 1, with an equation, kernel checked, axioms [Classical.choice, Quot.sound, propext] -/
#guard_msgs in
run_elab do
  let e ← term (← `(UInt64.toNat (if (0 : USize) == 4294967295 then 18446744073709551615 else 1)))
  logInfo (← report `LeanCodegenTest.CertifyWordSize.argument e [])

/-- info: refused: [System.Platform.numBits is opaque, at 32 bits, at 64 bits, 4294967296] -/
#guard_msgs in
run_elab do
  let e ← term (← `(USize.toNat 4294967296))
  logInfo (← report `LeanCodegenTest.CertifyWordSize.platform e
    ["System.Platform.numBits is opaque", "at 32 bits", "at 64 bits", "4294967296"])

/-- info: 5, by the kernel's reduction -/
#guard_msgs in
run_elab do
  logInfo (← report `LeanCodegenTest.CertifyWordSize.reduced (← term (← `(UInt32.toNat 5))) [])

/-! The second search (`arithValue?`): the values of `RandomSeed9.sample25` and
`sample66` at their points, whose first search splits at `2 ^ numBits` (two values) and exceeds the
recursion depth; `(2 ^ 32 - 1) &&& 1`, `1` at both word sizes; and `4294967295 + 1` in `USize`,
`0` at 32 bits and `4294967296` at 64 bits, refused by both searches. -/

/-- info: 0, with an equation, kernel checked, axioms [Quot.sound, propext] -/
#guard_msgs in
run_elab do
  let e ← term (← `(UInt64.toNat (USize.toUInt64 ((4294967295 - 7 : USize) &&& 1))))
  logInfo (← report `LeanCodegenTest.CertifyWordSize.parts e [])

/-- info: 199, with an equation, kernel checked, axioms [] -/
#guard_msgs in
run_elab do
  let e ← term (← `(UInt64.toNat (200 - ((if (0 : USize) < 7 then 1 else 0) *
    (let y : USize := 0; 1)))))
  logInfo (← report `LeanCodegenTest.CertifyWordSize.nested e [])

/-- info: 1, with an equation, kernel checked, axioms [Quot.sound, propext] -/
#guard_msgs in
run_elab do
  let e ← term (← `(USize.toNat ((4294967296 - 1 : USize) &&& 1)))
  logInfo (← report `LeanCodegenTest.CertifyWordSize.mask e [])

/-- info: refused: [System.Platform.numBits is opaque, at 32 bits, at 64 bits, 4294967296] -/
#guard_msgs in
run_elab do
  let e ← term (← `(USize.toNat ((4294967295 : USize) + 1)))
  logInfo (← report `LeanCodegenTest.CertifyWordSize.wraps e
    ["System.Platform.numBits is opaque", "at 32 bits", "at 64 bits", "4294967296"])

/-- info: usize (size_t) 200, with an equation, kernel checked, axioms [propext] -/
#guard_msgs in
run_elab do
  let e ← term (← `(LeanCodegen.Runtime.Scalar.usize (USize.toUInt64 200)))
  logInfo (← scalarReport `LeanCodegenTest.CertifyWordSize.scalar e)

/-- info: uint32 (uint32_t) 7, by the kernel's reduction -/
#guard_msgs in
run_elab do
  logInfo (← scalarReport `LeanCodegenTest.CertifyWordSize.scalarReduced
    (← term (← `(LeanCodegen.Runtime.Scalar.uint32 7))))

/-- info: The literal that the kernel reduces `M.f.codegen.bridge.word M.f.codegen.bridge.point` to: the 32-bit word that the entry returns at the point. -/
#guard_msgs in
#eval IO.println (pointLiteralDoc "M.f.codegen.bridge.word M.f.codegen.bridge.point"
  "the 32-bit word that the entry returns at the point" [] 1 "unused.")

/-- info: The literal that `M.f.codegen.bridge.result M.f.codegen.bridge.point` is equal to by a theorem, not by the kernel's reduction: the scalar of the result of `M.f` at the point. The value depends on the opaque platform word size `System.Platform.numBits`, so the kernel reduces it to no literal; both cases of `System.Platform.numBits_eq` (32 and 64 bits) give this literal, and `natValue` proves the equation by those cases. `M.f.codegen.bridge.pointResult_eq` is that equation. -/
#guard_msgs in
#eval IO.println (pointLiteralDoc "M.f.codegen.bridge.result M.f.codegen.bridge.point"
  "the scalar of the result of `M.f` at the point" [0] 1
  "`M.f.codegen.bridge.pointResult_eq` is that equation.")

/-- info: The literal that `M.f.codegen.bridge.arguments M.f.codegen.bridge.point` is equal to by a theorem, not by the kernel's reduction: the scalar arguments of the entry at the point. Its elements at the positions 1 (counted from 0) depend on the opaque platform word size `System.Platform.numBits`, so the kernel reduces them to no literal; both cases of `System.Platform.numBits_eq` (32 and 64 bits) give their literals, and `natValue` proves their equations by those cases (the kernel reduces the other elements to theirs). `M.f.codegen.bridge.runsAtPoint` is proved along it. -/
#guard_msgs in
#eval IO.println (pointLiteralDoc "M.f.codegen.bridge.arguments M.f.codegen.bridge.point"
  "the scalar arguments of the entry at the point" [1] 2
  "`M.f.codegen.bridge.runsAtPoint` is proved along it.")

/-- info: The literal that `M.f.codegen.bridge.arguments M.f.codegen.bridge.point` is equal to by a theorem, not by the kernel's reduction: the scalar arguments of the entry at the point. Its elements at the positions 0, 1 (counted from 0) depend on the opaque platform word size `System.Platform.numBits`, so the kernel reduces them to no literal; both cases of `System.Platform.numBits_eq` (32 and 64 bits) give their literals, and `natValue` proves their equations by those cases. `M.f.codegen.bridge.runsAtPoint` is proved along it. -/
#guard_msgs in
#eval IO.println (pointLiteralDoc "M.f.codegen.bridge.arguments M.f.codegen.bridge.point"
  "the scalar arguments of the entry at the point" [0, 1] 2
  "`M.f.codegen.bridge.runsAtPoint` is proved along it.")

end LeanCodegenTest.CertifyWordSize
