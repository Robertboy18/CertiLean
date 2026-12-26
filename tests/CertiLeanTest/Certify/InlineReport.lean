/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanCertify.Claim
import CertiLeanCertify.Extern
import CertiLeanTest.Certify.InlineRow

/-!
# What certify reports of the claim of an inline body

The report of a row of `Tactic.Header.Inline` names every restriction of its claim. The checks run
the functions of the report on certificates with each kind of tie:

* `Nat.land` and `ByteArray.uget`: the tie is part of the scope, and there is no premise;
* `Array.size`: the arrays, strings and thunks of the state and the counts are premises;
* `ByteArray.set!`: the array has one owner and its elements can be written. The first is in the
  domain, from the source step, and the second is a premise;
* `Array.markLinear`: the same for the header of the object;
* `ByteArray.get!`: a step of its own, with the premise on the byte arrays of the caller;
* `UInt8.ofNatLT` and `Char.ofNatAux`: the calls of the Lean function itself, whose proof is erased.
  The domain is what it proves;
* `Float.toFloat32`: a step that the claim gives, since the function is opaque in Lean. The
  certificate says that it trusts the step.

Every certificate is classified, and a claim about a tie that `tieText?` cannot read is not.

The last checks are about the verdict (`headerVerdict?`) on an extern whose module certify
elaborates again. The row is about the declaration that certify imports. The module's one may use an
auxiliary definition under another name, as those of `String.decEq` and `Array.swap` do, but not
another function.
-/

namespace CertiLeanTest.Certify.InlineReport

open Lean Meta CertiLeanCertify

certilean ByteArray.set!
certilean ByteArray.get!
certilean UInt8.ofNatLT
certilean Char.ofNatAux
certilean Float.toFloat32

/-- What a report has to say of the certificate of `function`: the start of each premise, a text of
the scope, and texts of the domain. -/
structure Expected where
  /-- The extern. -/
  function : Name
  /-- How the premises start. -/
  premises : List String := []
  /-- A part of the scope. -/
  scope : String := "the contracts of the external functions that the body calls"
  /-- Parts of the domain; none when the step is one of the source model. -/
  domain : List String := []
  /-- Whether the certificate trusts its source step, as the function is opaque in Lean. -/
  given : Bool := false

/-- Whether `part` occurs in `text`. -/
def occurs (part text : String) : Bool :=
  (text.splitOn part).length > 1

/-- The certificates. -/
def expected : List Expected := [
  { function := ``Nat.land, scope := "under the MPZ tie at every ghost of the route" },
  { function := ``ByteArray.uget, premises := ["PayloadTie (ScalarArrayCall.Held .byte) caller"] },
  { function := ``Array.size, premises := ["ArrayCall.ArrayTie caller",
      "StringCall.StringTie caller", "ThunkCall.ThunkTie caller", "CountsReady caller"] },
  { function := ``ByteArray.set!
    premises := ["PayloadTie (ScalarArrayCall.Held .byte) caller", "ObjectsTie ("]
    domain := ["singleThreaded 1", "i < n"] },
  { function := ``Array.markLinear, premises := ["ObjectsTie ("], domain := ["singleThreaded 1"] },
  { function := ``ByteArray.get!, premises := ["PayloadTie (ScalarArrayCall.Held .byte) caller"]
    domain := ["arguments = "] },
  { function := ``UInt8.ofNatLT, scope := "under the MPZ tie at every ghost of the route"
    domain := ["n < UInt8.size (Step.guarded)"] },
  { function := ``Char.ofNatAux, scope := "under the MPZ tie at every ghost of the route"
    domain := ["n.isValidChar (Step.guarded)"] },
  { function := ``Float.toFloat32, domain := ["arguments = "], given := true }]

run_meta do
  let env ← getEnv
  for e in expected do
    let refines := e.function ++ `certified ++ `refines
    let some premises := claimPremises env refines | throwError "{refines} is unclassified"
    unless premises.size == e.premises.length &&
        (premises.toList.zip e.premises).all fun (text, start) => text.startsWith start do
      throwError "{refines} has the premises {premises}"
    let scope := claimScope env refines
    unless occurs e.scope scope do throwError "{refines} has the scope {scope}"
    let domains ← rowDomains refines e.function
    unless domains.isEmpty == e.domain.isEmpty &&
        e.domain.all fun part => domains.any (occurs part) do
      throwError "{refines} has the domains {domains}"
    let text := (← findDocString? env refines).getD ""
    unless occurs "and the source step of the claim, since the function is opaque in Lean" text ==
        e.given do
      throwError "{refines} has the description {text}"

/-- A tie that a report cannot name leaves the claim unclassified. -/
example : True := by
  run_tac do
    if (claimPremises (← getEnv) ``unnamed).isSome then throwError "unnamed is classified"
  trivial

/-! ## The extern of a module and the extern of its row -/

/-- The verdict on `Array.usize` when its module, `Init.Data.Array.Basic`, imports `imported`,
declares `helper` and then defines `Array.usize` as Lean does, but for `helper` in the place of
`Array.size` if `renamed`. The environment is built by hand, and the kernel checks both
declarations. -/
def usizeVerdict (imported : Name) (helper : DefinitionVal) (renamed : Bool) : CoreM String := do
  let env ← getEnv
  let some (.defnInfo usize) := env.find? ``Array.usize | throwError "no definition"
  let some data := getExternAttrData? env ``Array.usize | throwError "no extern"
  let value := usize.value.replace fun
    | .const ``Array.size levels => if renamed then some (.const helper.name levels) else none
    | _ => none
  let imports ← importModules #[{ module := imported }] {} (level := .private) (loadExts := false)
  try
    setEnv (imports.setMainModule `Init.Data.Array.Basic)
    addDecl (.defnDecl helper)
    addDecl (.defnDecl { usize with value })
    let module ← ofExcept (externAttr.setParam (← getEnv) ``Array.usize data)
    let context : CertiLeanCertify.Context :=
      { fileName := "InlineReport", fileMap := default, options := {} }
    match ← headerVerdict? context module (some env) ``Array.usize with
    | some (.certified certified, _) => return s!"{certified.refines}"
    | some (.rejected rejection, _) => return rejection.reason
    | none => return "no verdict"
  finally setEnv env

/-- `Array.size` under the name of an auxiliary definition, with the value `value` if one is
given. -/
def auxiliary (value : Option Expr := none) : CoreM DefinitionVal := do
  let .defnInfo size ← getConstInfo ``Array.size | throwError "no definition"
  let name := `Array.usize._aux_1
  return { size with name, all := [name], value := value.getD size.value }

-- An auxiliary definition of another name is no difference.
/-- info: "Array.usize.certified.refines" -/
#guard_msgs in
#eval do usizeVerdict `Init.Data.UInt.BasicAux (← auxiliary) true

-- Another auxiliary definition is one.
/--
info: "extern: implemented by the C function lean_array_size; no header row is about the module's Array.usize: Array.usize differs from the constant imported from Init.Data.Array.Basic in the certifying environment"
-/
#guard_msgs in
#eval do
  let zero ← Meta.MetaM.run' do
    Meta.forallTelescope (← getConstInfo ``Array.size).type fun xs _ =>
      Meta.mkLambdaFVars xs (mkConst ``Nat.zero)
  usizeVerdict `Init.Data.UInt.BasicAux (← auxiliary (some zero)) true

-- The same text is another function when the module declares a function that it calls otherwise.
/--
info: "extern: implemented by the C function lean_array_size; no header row is about the module's Array.usize: Nat.toUSize is a constant of the module, not imported from Init.Data.UInt.BasicAux"
-/
#guard_msgs in
#eval do
  let nat := mkConst ``Nat
  let word := mkConst ``USize
  let zero := mkApp2 (mkConst ``Inhabited.default [.one]) word (mkConst ``instInhabitedUSize)
  usizeVerdict `Init.Prelude {
    name := ``Nat.toUSize, levelParams := [], hints := .abbrev, safety := .safe
    type := .forallE `n nat word .default, value := .lam `n nat zero .default } false

end CertiLeanTest.Certify.InlineReport
