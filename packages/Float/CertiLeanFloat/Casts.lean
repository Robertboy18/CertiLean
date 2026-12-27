/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLeanFloat.Clight
public import CertiLeanFloat.Numbers
public import CertiLean.Contract.Rows.FloatCast
import all Init.Data.SInt.Float
import all Init.Data.SInt.Float32

/-!
# Integer conversions in the floating-point headers

For each conversion in CertiLean's `floatRows`, the same Clight call computes
FloatLib's rounding of the exact integer, or its truncation and the target integer
type's clamp. The generated statements preserve the original parameter constraints
and signed return encodings. No cast depends on the host floating-point unit.
-/

@[expose] public section

namespace CertiLean.IEEE

open Lean CertiLean.Tactic.Header.Generate
open CertiLean.CompCert.V318 CertiLean.Runtime.Header.Inline
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary

/-- Use the existing header table for the body, binders, value encoding and proof.
Only the description of the rounded or truncated result changes. -/
private meta def castLaw (row : FloatRow) (f : FloatType) (toInteger : Bool)
    (integer : Word ⊕ Signed) : MacroM Command := do
  let (ty, signed, platform, asValue) : String × Bool × Bool × (Term → MacroM Term) :=
    match integer with
    | .inl w => (w.type, false, false, w.value)
    | .inr s => (s.type, true, s.platform, s.value)
  let bin := Name.mkSimple s!"Binary{f.bits.bits}"
  let member (s : String) := mkCIdent (.str (`CertiLean.IEEE ++ bin) s)
  let num (s : String) := mkCIdent (.str (.mkSimple ty) s)
  let x := mkIdent `x
  let ids := row.names.toArray.map fun n => mkIdent (.mkSimple n)
  let body ← row.body ids
  let mut binders ← modelBinders
  for id in ids do
    binders := binders.push (← `(bracketedBinder| {$id : Clight.Ident}))
  let hyp := mkIdent `h
  if platform then
    binders := binders.push (← `(bracketedBinder| ($hyp : System.Platform.numBits = 64)))
  if toInteger && signed then
    binders := binders.push (← `(bracketedBinder| ($hyp : $(ids[0]!) ≠ $(ids[1]!))))
  let T := if toInteger then mkCIdent (`FloatLib.Floats ++ bin) else mkCIdent (.mkSimple ty)
  binders := binders.push (← `(bracketedBinder| ($x : $T)))
  let bits := member "bits"
  let value := member "value"
  let header := mkCIdent row.header
  let (arg, result, eqn, proof) : Term × Term × Ident × Term ←
    if toInteger then do
      let t ← `(CertiLean.IEEE.truncate (toModel $x))
      let cast ← if signed then
          `($(num "ofIntClamp") ($t ($(num "toInt") $(num "minValue")) ($(num "toInt") $(num "maxValue"))))
        else
          `($(num "ofNatClamp") (Int.toNat ($t 0 ($(num "size") - 1 : Int))))
      let call ← if signed then `($header $hyp ($bits $x)) else `($header ($bits $x))
      pure (← `($value ($bits $x)), ← asValue cast, member "decode_truncate", call)
    else do
      let n ← if signed then `($(num "toInt") $x) else `($(num "toNat") $x)
      let call ← if platform then `($header $hyp $x) else `($header $x)
      pure (← asValue x, ← `($value ($bits (ofRat ($n : Rat)))),
        member (if signed then "encode_int" else "encode_nat"), call)
  let law := mkIdent (.str bin ((if toInteger then "to" else "of") ++ ty))
  let note := if toInteger then "truncation toward zero and saturation" else "nearest-even rounding"
  let doc := docComment s!"`{row.symbol}` computes FloatLib {note}."
  `(command| $doc:docComment theorem $law $binders* :
      Computes $(mkIdent `program) $(mkIdent `runtime) $body [$arg] $result := by
    rw [← $eqn:ident]
    exact $proof)

/-- Derive the integer conversions of both floating-point formats from their rows. -/
local macro "float_cast_laws" : command => do
  let mut laws := #[]
  for row in floatRows do
    match row with
    | .ofWord f w => laws := laws.push (← castLaw row f false (.inl w)).raw
    | .ofSigned f s => laws := laws.push (← castLaw row f false (.inr s)).raw
    | .toWord f w => laws := laws.push (← castLaw row f true (.inl w)).raw
    | .toSigned f s => laws := laws.push (← castLaw row f true (.inr s)).raw
    | _ => pure ()
  return ⟨mkNullNode laws⟩

float_cast_laws

end CertiLean.IEEE
