/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Claim
public import CertiLean.Contract.Rows.Inline.FloatTotals
public import CertiLean.Tactic.Certify.HeaderConversions
public import CertiLean.EndToEnd.Claim.ComparisonHeader
public import CertiLean.EndToEnd.Claim.UnaryNumber
public import CertiLean.EndToEnd.Claim.ExactQuotient
public import CertiLean.EndToEnd.Claim.ScalarRead

/-!
# Source certificates for numerical headers

Specialize the family theorem at the code in the inline row. The conclusion
uses the Lean function itself. Agreement on the C symbol alone never suffices
to transfer an equation to another Lean definition.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta
open CertiLean.EmitC
open CertiLean.CompCert.V318.Concrete.Runtime.Contract (NatComparison)
open Header.Inline

/-- Expose the decision of an equality or order instance. A Boolean alias
is used unmodified, so the same kernel check verifies the alias as well. -/
private def testOf (f : Name) : MetaM Expr := do
  let fn := mkConst f
  forallTelescopeReducing (← inferType fn) fun xs result => do
    if result.isConstOf ``Bool then return fn
    let (``Decidable, #[p]) := result.getAppFnArgs
      | throwError "expected a comparison at {.ofConstName f}"
    mkLambdaFVars xs (mkApp2 (mkConst ``Decidable.decide) p (mkAppN fn xs))

/-- Specialize at the signed operation recorded in the row. -/
private def signedHeader (k code : Expr) (f : Name) :
    MetaM (Expr × Expr × TotalScope) := do
  let op ← match (← whnfD k).getAppFnArgs with
    | (``IntArithClight.Kind.neg, #[]) =>
      return (mkApp2 (mkConst ``Code.ComputesUnaryInt) code (mkConst f),
        mkConst ``IntArith.negate, { runtime := .chosen, inputs := [.integer], output := .integer })
    | (``IntArithClight.Kind.binary, #[b]) =>
      pure (mkApp (mkConst ``Header.IntArithBig.contractOp) b)
    | (``IntArithClight.Kind.division, #[d]) =>
      pure (mkApp (mkConst ``IntArithClight.Division.contract) d)
    | _ => throwError "expected a signed header operation at {.ofConstName f}"
  return (mkApp2 (mkConst ``Code.ComputesInt) code (mkConst f), mkApp (mkConst ``IntArith.binary) op,
    { runtime := .chosen, inputs := [.integer, .integer], output := .integer })

/-- Instantiate the natural or signed comparison proof with the exact Lean
test and the actual Clight function. -/
private def comparisonHeader (k code : Expr) (f : Name) :
    MetaM (Expr × Expr × TotalScope) := do
  let domain ← whnfD (mkApp (mkConst ``NatComparison.domain) k)
  let natural := domain.isConstOf ``CompCert.V318.Concrete.Runtime.Contract.NumberDomain.nat
  let number : TotalRepresentation := if natural then .natural else .integer
  let type := mkConst (if natural then ``Nat else ``Int)
  let e := mkConst (if natural then ``Header.Inline.Numbers.nat else ``Header.Inline.Numbers.int)
  let claim := mkApp4 (mkConst ``Code.Tests) type code e (← testOf f)
  let rule := if natural then ``Compare.natural else ``Compare.signed
  return (claim, mkApp2 (mkConst rule) k (← mkEqRefl domain),
    { runtime := .chosen, inputs := [number, number], output := .scalar })

/-- Retain the divisibility proof in the Lean domain of the exact quotient.
In Clight only the two operands remain. -/
private def exactQuotient (k : Expr) : MetaM (Expr × Expr × TotalScope) := do
  let natural := (← whnfD k).isConstOf ``Source.Model.ExactOp.nat
  let number : TotalRepresentation := if natural then .natural else .integer
  let proof := mkConst (if natural then ``ExactDivision.natural else ``ExactDivision.signed)
  return (← inferType proof, proof, { runtime := .chosen, inputs := [number, number], output := number })

/-- Select the proof for a length or element read. The source constant and the
entire code of the inline row must agree, even when two externs use the
same C symbol. A word-sized count keeps the width hypothesis in its type. -/
private def readTotal? (f : Name) (found : Header.Inline.Found) :
    MetaM (Option (Expr × Expr × TotalScope)) := do
  let name ← match found.row.claim with
    | ``Header.Inline.Array.size_refines => pure ``Length.objects
    | ``ScalarArray.byteSize_refines => pure ``Length.bytes
    | ``ScalarArray.floatSize_refines => pure ``Length.floats
    | ``Header.Inline.String.length_refines => pure ``Length.characters
    | ``Header.Inline.String.byteSize_refines => pure ``Length.byteCount
    | ``Header.Inline.Array.usize_refines => pure ``Length.objectsWord
    | ``ScalarArray.byteUsize_refines => pure ``Length.bytesWord
    | ``ScalarArray.floatUsize_refines => pure ``Length.floatsWord
    | ``ScalarArray.byteGet_refines => pure ``ScalarRead.byteGet
    | ``ScalarArray.byteUget_refines => pure ``ScalarRead.byteUget
    | ``ScalarArray.floatGet_refines => pure ``ScalarRead.floatGet
    | ``ScalarArray.floatUget_refines => pure ``ScalarRead.floatUget
    | _ => return none
  let proof := mkConst name
  let type ← inferType proof
  forallTelescope found.statement fun _ row => do
    let (``Header.Inline.Refines, #[_, _, code]) := row.getAppFnArgs | return none
    forallTelescope type fun _ conclusion => do
      let boxed : TotalScope := { runtime := .chosen, inputs := [.boxedCount], output := .taggedNat }
      let (body, fn, scope) ← match conclusion.getAppFnArgs with
        | (``Length.Boxed, #[_, c, _, g]) | (``Length.ByteCount, #[c, g]) => pure (c, g, boxed)
        | (``Length.Unboxed, #[_, c, _, g]) =>
          pure (c, g, { runtime := .chosen, inputs := [.wordCount], output := .scalar })
        | (``ScalarRead.Gets, #[_, _, _, k, form, c, _, _, _, _, g]) =>
          let tag := form.isConstOf ``Source.Model.ScalarIndex.boxed
          let float := k.isConstOf ``Source.Model.ScalarKind.float
          pure (c, g, {
            runtime := .chosen
            inputs := [.indexedArray, if tag then .taggedNat else .scalar]
            output := if float then .float else .scalar })
        | _ => return none
      unless fn.getAppFn.isConstOf f && (← isDefEq code body) do return none
      return some (type, proof, scope)

/-- The exported float operations are unary. A `Float.Model` is
represented by its valid unsigned word. The float input relation
accepts every bit pattern reading as the given value. -/
private def floatRepresentation (t : Expr) : MetaM TotalRepresentation := do
  let t ← whnfR t
  if t.isConstOf ``Float then return .float
  if t.isConstOf ``Float32 then return .float32
  if let some name := t.constName? then
    if [``UInt64, ``UInt32, ``Bool, ``Float.Model, ``Float32.Model].contains name then return .scalar
  throwError "unknown scalar float export type {t}"

/-- Specialize the theorem for the exact operation of the registered row.
Check both the code and the Lean constant, since the model projections and
the bit conversions share C symbols. -/
private def floatTotal? (f : Name) (code k : Expr) :
    MetaM (Option (Expr × Expr × TotalScope)) := do
  unless ← isDefEq code (mkApp (mkConst ``Floats.exported) k) do return none
  let proof := mkApp (mkConst ``Floats.total) k
  let type ← Header.totalRowStatement f ``Floats.total (← inferType proof)
  let .forallE _ domain range _ ← whnfR (← getConstInfo f).type | return none
  let scope : TotalScope := {
    runtime := .every
    inputs := [← floatRepresentation domain]
    output := ← floatRepresentation range }
  return some (type, proof, scope)

/-- Add the total theorem with its input representation and any source
preconditions. The theorem must cover the entire reported domain. -/
def inlineTotal? (f : Name) (found : Header.Inline.Found) :
    MetaM (Option (Expr × Expr × TotalScope)) := do
  if f == found.row.function then
    if let some total ← readTotal? f found then return some total
  -- Preserve the platform premise of the registered claim in both the
  -- generated statement and its proof. No other parameter can be erased.
  if let .forallE _ ty body _ := found.statement then
    unless f == found.row.function && Header.isPlatformPremise ty do return none
    return ← withLocalDeclD `width ty fun h => do
      let (``Header.Inline.Refines, #[step, _, code]) := (body.instantiate1 h).getAppFnArgs
        | return none
      let some (claim, proof, scope) ← conversionTotal? f step code (some h) | return none
      return some (← mkForallFVars #[h] claim, ← mkLambdaFVars #[h] proof, scope)
  let (``Header.Inline.Refines, #[step, _, code]) := found.statement.getAppFnArgs | return none
  if found.row.claim == ``Compare.refines then
    let some k := found.row.member? | return none
    return some (← comparisonHeader k code f)
  if f != found.row.function then return none
  if found.row.claim == ``Floats.exported_refines then
    let some k := found.row.member? | return none
    return ← floatTotal? f code k
  if let some total ← conversionTotal? f step code then return some total
  if found.row.claim == ``intNonneg_refines then
    let proof := mkConst ``nonnegative
    return some (← inferType proof, proof,
      { runtime := .chosen, inputs := [.integer], output := .scalar })
  if found.row.claim == ``ExactDivision.refines then
    let some k := found.row.member? | return none
    return some (← exactQuotient k)
  if found.row.claim == ``pred_refines || found.row.claim == ``natAbs_refines then
    let signed := found.row.claim == ``natAbs_refines
    let proof := mkConst (if signed then ``Magnitude.total else ``predecessor)
    return some (← inferType proof, proof,
      { runtime := .chosen,
        inputs := [if signed then .integer else .natural], output := .natural })
  if found.row.claim == ``IntArith.refines then
    let some k := found.row.member? | return none
    return some (← signedHeader k code f)
  let proof ← if found.row.claim == ``NatArith.refines then do
      let some k := found.row.member? | return none
      let all ← whnfD (mkApp (mkConst ``NatArith.unrestricted) k)
      if !all.isConstOf ``Bool.true then
        unless (← whnfD k).isConstOf ``NatArithClight.Kind.shiftRight do return none
        return some (mkApp2 (mkConst ``NatArith.Shift) code (mkConst f), mkConst ``NatArith.shift,
          { runtime := .chosen, inputs := [.natural, .shiftExponent], output := .natural })
      pure (mkApp2 (mkConst ``NatArith.full) k (← mkEqRefl all))
    else if found.row.claim == ``NatArith.modCore_refines then
      pure (mkConst ``NatArith.modCore_total)
    else return none
  let type := mkApp2 (mkConst ``Code.ComputesNat) code (mkConst f)
  return some (type, proof, { runtime := .chosen, inputs := [.natural, .natural], output := .natural })

end CertiLean.Tactic.Certify
