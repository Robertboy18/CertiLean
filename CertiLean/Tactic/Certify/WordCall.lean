/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.WidenCall
public import CertiLean.Tactic.Certify.CallArguments

/-!
# Source results of word conversions

Select a conversion by its actual runtime symbol. The kernel checks both
the emitted wrapper and the result projection in the source telescope.
-/

public meta section

namespace CertiLean.Tactic.Certify.WordCall

open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.EmitC CertiLean.CompCert.V318
open Lean.Elab.Term (TermElabM exprToSyntax)

/-- An unsigned widening with a single unboxed operand. Extern aliases
such as `toBitVec` use precisely the same C conversion as `toNat`. -/
def kind? (d : Decl .impure) : Option Source.ScalarKind := do
  let .code (.let val (.return _)) := d.value | none
  let .fap target _ := val.value | none
  let some #[_] := Direct.positions? d | none
  match Source.canonical target with
  | ``UInt64.toNat => some .uint64
  | ``USize.toNat => some .usize
  | name => Concrete.Runtime.Clight1Literal.narrowToNatKind? name

/-- Recheck the whole body, its argument, and each definition reachable
from the actual header call. -/
private def check (ns : Name) (kind : Source.ScalarKind) (arity index : Nat) : TermElabM Expr := do
  let unit := mkCIdent (ns ++ `input)
  let input ← if kind == .uint64 then `(WidenCall.withAllocator $unit rfl) else `($unit)
  let fn := mkCIdent (ns ++ `function)
  let k ← exprToSyntax (Calls.quote kind)
  let a := Syntax.mkNumLit (toString arity)
  let j := Syntax.mkNumLit (toString index)
  let slots ← if arity == 1 then `(none) else
    `(some (⟨$a, [$j], rfl, by decide +kernel, by decide +kernel⟩ : DirectCall.Slots 1))
  let param ← if arity == 1 then `(rfl) else `(⟨rfl, rfl⟩)
  let proof ← elabClosed (ns ++ `total) (← `((⟨⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    $param, rfl, by
      -- Split the computed list by definitional equality, including helpers hidden behind a wrapper.
      repeat' refine List.cons_subset.mpr ⟨?_, ?_⟩
      all_goals first
        | exact List.nil_subset _
        | exact mem_of_lookup (Source.Claim.lookup_of_lookupKey (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩ :
    WidenCall.Checked $input ((DirectCall.inspect $fn).get (by decide +kernel))
      (($fn).parameters[$j]'(by decide +kernel)).1 $k $slots)))
  if proof.hasSorry then throwError "could not check the word conversion header"
  return proof

/-- Prove the source equation in the original type, including for a machine
size represented in Lean by a `USize` and passed to C as a `UInt64`. -/
def total (spec : Name) (kind : Source.ScalarKind) (result : Certified)
    (arity : Nat := 1) (index : Nat := 0) : DecisionM Certified :=
  withObjectTotal spec result "wordTotal"
    { runtime := .chosen, inputs := Direct.inputScope arity [(index, .scalar)],
      output := .natural } do
    let checked ← check (spec ++ `certified) kind arity index
    Direct.add spec arity #[index] (LeanScalar.row kind).leanType fun fields result => do
      let #[x] := fields | throwError "expected a word"
      let w := if kind == .usize then mkApp (mkConst ``USize.toUInt64) x else x
      let (view, inj) ← Direct.resultView (mkConst ``Nat) result
      let rule := if arity == 1 then ``WidenCall.total else ``WidenCall.totalAt
      let run ← mkAppM rule #[checked, w, view, inj, result]
      if kind == .usize then
        return mkApp run (← mkEqSymm (← mkAppM ``USize.toNat_toUInt64 #[x]))
      Direct.agree run

end CertiLean.Tactic.Certify.WordCall
