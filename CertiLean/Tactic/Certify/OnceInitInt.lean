/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.ClosedIntInit
import CertiLean.Tactic.Certify.OnceInitCalls

/-!
# The initializer of an object once cell whose closed term is a small `Int` literal

At a body whose head reads an object once cell, certify discharges the premise
`EndToEnd.ObjectInitRefines` of the cold claim when the closed term of the cell is built from
constructors only (`Once.objectInitRefines`). This module gives the other case it takes: a closed
term whose body is `let x := n; let y := Int.ofNat x; return y` with `n < 2 ^ 31`
(`EndToEnd.intLiteral?`), such as `def c : Int := 7`:

* `Once.intLiteralAt?`: the literal `n` of the definition of the closed term in the evaluation,
  when its body is such a body;
* `Once.intInitRefines`: the theorems of the call route on the initializer of the cell
  (`Once.initializerComputes` at the meaning `taggedWord n`, the word the initializer returns),
  `scope.certified.computes` among them, and `scope.certified.init_refines`, `ObjectInitRefines` of
  the initializer at the source runs `EndToEnd.ClosedInitRun` of the body
  (`EndToEnd.ObjectInitRefines.of_intLiteral`, with `intLiteral?`, the name of the declaration,
  the word and the emission of the IR type checked by the kernel).

This holds for every such closed term whose initializer the call route takes; the pinned test is
an example.
-/

namespace CertiLean.Tactic.Certify

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The literal `n` of the closed term whose C definition is the definition `index` of
`evaluation`, when its body is `let x := n; let y := Int.ofNat x; return y` with `n < 2 ^ 31`
(`EndToEnd.intLiteral?`), and it has no parameter; `none` otherwise. -/
def Once.intLiteralAt? (evaluation : Evaluation) (index : Nat) : Option Nat := do
  let definition ← evaluation.definitions[index]?
  guard definition.declaration.params.isEmpty
  let .code code := definition.declaration.value | none
  intLiteral? code

/-- The declarations of the initializer of the closed term `c` under `scope.certified`, at the C
definition `index` of `evaluation` (of the record `recordE`, the evaluation `evaluationE`, its
facts `validE` and checks `checksE`, under the configuration `configName`), whose body is the
small `Int` literal `n` (`Once.intLiteralAt?`): the input, the program, the function and the
theorems of the call route at the meaning `taggedWord n` (`Once.initializerComputes`), of which
`scope.certified.computes` says that the initializer computes the Clight value of that word from no
argument at the dispatcher; then `init_refines`, `ObjectInitRefines` of the function at the source
runs `ClosedInitRun` of the declaration and body of the input, at the IR type `type`, by
`ObjectInitRefines.of_intLiteral` (the lists of parameters, `intLiteral?`, the word and the
emission of `type` by `Eq.refl`, the name of the declaration by `decide`). It returns the
function, the source runs, the proof `init_refines` and the kernel's cost of it. The call route
runs with half of the heartbeats left. An error when half of the heartbeats are spent, the call
route gives no `computes` theorem of the initializer, or a check fails. -/
def Once.intInitRefines (c scope configName : Name) (evaluation : Evaluation) (index : Nat)
    (recordE evaluationE validE checksE type : Expr) (n : Nat) :
    Elab.Term.TermElabM (Expr × Expr × Expr × KernelCost) := do
  let spent ← IO.mkRef ((0 : Nat), (#[] : Array StepCost))
  let fail {α : Type} (reason : String) : DecisionM α :=
    throwThe Rejection { phase := "once", reason }
  let ns := scope ++ `certified
  let computes := ns ++ `computes
  let word := mkApp (mkConst ``CompCert.V318.Concrete.Runtime.taggedWord) (mkNatLit n)
  -- The call route may spend at most half of the heartbeats left, so that a failed attempt
  -- leaves the rest of the certification its budget.
  let context ← readThe Core.Context
  let now ← IO.getNumHeartbeats
  let used := now - context.initHeartbeats
  if context.maxHeartbeats != 0 && 2 * used > context.maxHeartbeats then
    throwError "half of the heartbeats are spent before the initializer of {c}"
  let bounded (ctx : Core.Context) : Core.Context :=
    if ctx.maxHeartbeats == 0 then ctx
    else { ctx with initHeartbeats := now, maxHeartbeats := (ctx.maxHeartbeats - used) / 2 }
  -- The total theorem of the initializer may fail where its `computes` theorem stands; the
  -- claim needs the `computes` theorem only.
  if let .error rejection ← withTheReader Core.Context bounded (ExceptT.run
      (Once.initializerComputes spent c scope configName evaluation index recordE evaluationE
        validE checksE word fail)) then
    unless (← getEnv).contains computes do
      throwError "the call route rejects the initializer of {c}: {rejection.reason}"
  let inputE := mkConst (ns ++ `input)
  let programE := mkConst (ns ++ `program)
  let functionE := mkConst (ns ++ `function)
  let declarationE := mkApp (mkConst ``Closing.Input.declaration) inputE
  let codeE := mkApp (mkConst ``Closing.Input.code) inputE
  let mut applied := mkConst computes
  let mut statement ← inferType applied
  if let .forallE _ unit body _ := statement then
    if unit.isConstOf ``Unit then
      applied := mkApp applied (mkConst ``Unit.unit)
      statement := body.instantiate1 (mkConst ``Unit.unit)
  unless statement.isAppOf ``CertiLean.Runtime.Header.Inline.Computes do
    throwError "{computes} is no Computes theorem at the dispatcher:{indentExpr statement}"
  let some wordE := statement.getAppArgs.back? | throwError "{computes} has no result"
  let mut proof := mkAppN (mkConst ``ObjectInitRefines.of_intLiteral)
    #[programE, functionE, declarationE, codeE, type, mkNatLit n, wordE]
  -- The premises in order: the parameters, `intLiteral?`, the name, `computes`, the word and
  -- the emission of `type`; each equation by `Eq.refl` of its right side.
  for premise in [0, 1, 2, 3, 4, 5] do
    let .forallE _ premiseType _ _ ← whnfR (← inferType proof)
      | throwError "unexpected ObjectInitRefines.of_intLiteral"
    let argument ← match premise with
      | 2 => mkDecideProof premiseType
      | 3 => pure applied
      | _ => mkEqRefl premiseType.appArg!
    proof := mkApp proof argument
  let runE := mkApp2 (mkConst ``ClosedInitRun) declarationE codeE
  let kernel ← addTheorem (ns ++ `init_refines) (← inferType proof) proof
    s!"The initializer `{ns ++ `function}` of the once cell of `{c}` refines the source runs of \
      the body of `{c}` (`EndToEnd.ObjectInitRefines` at `EndToEnd.ClosedInitRun`): its body is \
      the small `Int` literal {n} (`EndToEnd.intLiteral?`, by the kernel), and the initializer \
      computes its tagged word (`{computes}`)."
  return (functionE, runE, mkConst (ns ++ `init_refines), kernel)

end CertiLean.Tactic.Certify
