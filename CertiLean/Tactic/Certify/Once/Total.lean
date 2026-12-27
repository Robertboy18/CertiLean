/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Claim.OnceTotal
public import CertiLean.EndToEnd.Certify.Total
public import CertiLean.Tactic.Certify.Module
public import CertiLean.Tactic.Certify.Once
public import CertiLean.Tactic.Certify.Once.Dispatch

/-!
# Total correctness from the initializer and the read

After the kernel accepts the initializer, check its value against the Lean
definition and the reachable part of the C program for determinism. A failure
leaves the operational claim intact.
-/

public meta section

namespace CertiLean.Tactic.Certify.Once

open Lean Meta Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd CertiLean.EmitC

/-- The proof applies to any scalar representation with an injective word
encoding. The initializer, slot, function and code all come from this recording. -/
def scalarTotal? (context : Module.Context) (init : Name) : MetaM (Option Expr) := do
  let j :: _ := context.members | return none
  let ev := context.evaluation
  let some root := ev.definitions[j]? | return none
  unless root.declaration.params.isEmpty do return none
  let .code code := root.declaration.value | return none
  let some name := readReturn? code | return none
  let some read := onceRead? ev.functions code | return none
  unless read.name == name && (scalarKind? read.once).isSome do return none
  let .ok sig ← scalarSignature? context.f [] | return none
  let claim ← inferType (mkConst init)
  -- A direct initializer is exactly depth one with no further cells.
  let args := claim.getAppArgs
  let (depth, args) ← if claim.isAppOfArity ``OnceInitialRefines 5 then
      pure (mkNatLit 1, args.extract 0 2 ++ #[args[1]!] ++ args.extract 2 5)
    else if claim.isAppOfArity ``OnceInitialRefinesAt 7 then
      pure (args[1]!, #[args[0]!] ++ args.extract 2 7)
    else return none
  let #[p, table, full, fn, decl, body] := args | return none
  unless table.isAppOfArity ``OnceStatics.mk 2 do return none
  let ns := context.f ++ `certified
  let names ← Calls.namesNodup (mkConst (ns ++ `input))
  let some det ← Calls.onceDeterministic? ev p fn names
    (LP64ClightContext.sourceIdentifier root.definition.name) read.onceCold | return none
  let b := (mkApp sig.fn (mkConst ``Unit.unit)).headBeta
  let value := (mkApp sig.res b).headBeta
  let encoded := mkApp (mkConst ``CertiLean.Runtime.Value.scalar) value
  let proof := mkAppN (mkConst ``OnceTotal.scalar)
    #[p, depth, full, fn, decl, body, sig.resultType, sig.res, b, ← sig.result.injective, toExpr name,
      typeE read, identifierE read.cName, identifierE (read.cName ++ "_once"), table.appArg!,
      mkConst init]
  let .forallE _ present _ _ ← inferType proof | return none
  let proof := mkAppN proof #[← mkDecideProof present, ← mkEqRefl (mkApp table.appArg! (toExpr name)),
      mkConst (ns ++ `refines), ← mkEqRefl encoded,
      mkApp (mkConst ``GeneratedValueType.scalar) value]
  let .forallE _ apart _ _ ← inferType proof | return none
  let mut proof := mkApp proof (← mkDecideProof apart)
  -- Both parameter lists must be empty, and the source must return the recorded slot.
  for _ in [:3] do
    let .forallE _ eq _ _ ← inferType proof | return none
    let some (_, _, rhs) := eq.eq? | return none
    proof := mkApp proof (← mkEqRefl rhs)
  return some (mkApp proof det)

end CertiLean.Tactic.Certify.Once
