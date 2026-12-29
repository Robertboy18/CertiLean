/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Certify.Total
public import CertiLean.EndToEnd.Claim.Widen

/-!
# Source certificates for conversion headers

Read the operation from the row. The index determines the C function and the
Lean definition supplies the equation on words. The kernel checks that these
descriptions use exactly the same Clight code, including the callees.
-/

public meta section

namespace CertiLean.Tactic.Certify

open Lean Meta Header.Inline

/-- Build the word equation for a conversion. On a size word, widening to
a natural also uses the equality between the two readings of its bits. -/
private def wordEquation? (ty : Expr) (width? : Option Expr) : MetaM (Option Expr) :=
  forallTelescope ty fun xs goal => do
    let some (_, a, b) := goal.eq? | return none
    if ← isDefEq a b then return some (← mkLambdaFVars xs (← mkEqRefl a))
    -- Platform-dependent rows already quantify over the target width.
    -- Use that exact premise and check the full source equation, including the word kind.
    if let some width := width? then
      for lemmaName in [``OfNat.usize_ofNat, ``OfNat.isize_ofInt, ``ToInt.isize_toInt] do
        let proof := mkApp (mkConst lemmaName) width
        if ← isDefEq (← inferType proof) ty then return some proof
    let #[x] := xs | return none
    unless (← inferType x).isConstOf ``USize do return none
    let eq ← mkEqSymm (mkApp (mkConst ``USize.toNat_toUInt64) x)
    if ← isDefEq (← inferType eq) goal then return some (← mkLambdaFVars xs eq)
    return none

/-- Infer the theorem from the checked body of the conversion. For a
guarded function the record update drops the proof parameter and keeps
the same C definition. -/
def conversionTotal? (f : Name) (step code : Expr) (width? : Option Expr := none) :
    MetaM (Option (Expr × Expr × TotalScope)) := do
  let bounded := step.isAppOf ``Step.guarded
  let body := match code with
    | .letE _ _ src _ _ => if bounded then src else code
    | _ => code
  let fn := mkConst f
  let (rule, input, output) ← match body.getAppFnArgs with
    | (``OfNat.code, #[k, _]) => do
      if bounded then pure (← mkAppM ``OfNat.bounded #[fn], .natural, .scalar)
      else if k.isConstOf ``OfNat.Body.int then pure (← mkAppM ``OfNat.fromInt #[fn], .integer, .scalar)
      else pure (← mkAppM ``OfNat.fromNat #[toExpr (k.isConstOf ``OfNat.Body.signedNat), fn],
        .natural, .scalar)
    | (``ToInt.code, #[_]) => pure (← mkAppM ``ToInt.widens #[fn], .scalar, .integer)
    | (``ToNat.code, #[_]) => pure (← mkAppM ``ToNat.widens #[fn], .scalar, .natural)
    | _ => return none
  let .forallE _ equation _ _ ← inferType rule | return none
  let some eq ← wordEquation? equation width? | return none
  let proof := mkApp rule eq
  let type ← inferType proof
  -- Both family theorems put the code after three implicit arguments.
  -- Use the row's code in the statement, so the kernel also checks the match.
  let args := type.getAppArgs
  let some used := args[3]? | return none
  unless ← isDefEq used code do return none
  let claim := mkAppN type.getAppFn (args.set! 3 code)
  return some (claim, proof, { runtime := .chosen, inputs := [input], output })

end CertiLean.Tactic.Certify
