/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.CallSiteLoop
public import CertiLean.Tactic.Certify.Calls

/-!
# The call route of the functions that call themselves in tail position

A Lean function `f` of well-founded recursion whose recursive calls are all in tail position is
lowered to a body `_start: s` in which each recursive call assigns its arguments to the parameters
and jumps back to the label (`goto _start`, `EmitC.Direct.Body.emitTailCall`).
`computesLoopTheoremAt` states and proves its `Computes` theorem, for every argument, by
well-founded induction (`Runtime.Header.Inline.computes_of_callsReturn_loop`) on the relation of
the recursion pulled back to the arguments (`InvImage`, `recursionOf`): the derivation of
`CallsReturn` from the statement of the label (`callsReturnFromWith`) ends each jump with the
induction hypothesis at the arguments of the call (`LoopJump`), with the decreasing proof of the
call by a theorem that `f` uses (`decreasingProof`) at the truth values of the branch of the jump;
the return equations rewrite the body of `f` by its unfold equation (`bodyOf`).

This is a procedure, not a completeness theorem: the `Computes` theorem is stated and proved for
the given function, and the kernel checks it, only when every step below succeeds; otherwise the
route rejects the function with the message of the failed step. It applies to a function whose
value is a well-founded recursion through `WellFounded.fix` (also of several parameters, packed by
`f._unary`) or `WellFounded.Nat.fix` (`recursionOf`), whose parameters are scalars (`LeanScalar`;
no erased parameter and no small `Int` or `Nat`) and whose body starts at the label (no unboxing
before it, `Node.loopLabel?`). Then the derivation of `CallsReturn` must succeed on every branch of
the statement of the label (`callsReturnFromWith`, on the statement forms it supports), and at each
jump `decreasingProof` must find, among the theorems that the functional `F` of its recursion uses
(`Recursion.decreases`), one whose conclusion is the relation at the arguments of the call and
whose premises are all among the truth values of the branch and their propositions
(`branchFacts`, through `of_decide_eq_true` and `of_decide_eq_false`). A structural recursion is
not covered.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify.Calls

open Lean Meta
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Runtime.Header.Inline

/-- The well-founded recursion of a Lean function `f` at its parameters `xs`: the argument `pack`
of the recursion at them (`fun xs => x` of the value `fun xs => WellFounded.fix wf F x`), the
relation `relation` of the recursion and its proof `wf` of well-foundedness, and the theorems that
`F` uses (`decreases`), which prove that its recursive calls decrease. Lean makes a theorem `f._proof_n`
of such a proof, under a private name in a `module`, except of the bare application of a lemma to
variables (`decreasing_by exact lemma h`): there `F` uses the lemma itself. -/
structure Recursion where
  pack : Expr
  relation : Expr
  wf : Expr
  decreases : List Name

/-- The relation `fun y x => r y x` of the functional `F : (x : α) → ((y : α) → r y x → motive y)
→ motive x` of a well-founded recursion. -/
def functionalRelation (functional : Expr) : MetaM Expr := do
  forallBoundedTelescope (← inferType functional) (some 2) fun xs _ => do
    let #[x, recursive] := xs | throwError "the functional {functional} has no recursive binder"
    forallBoundedTelescope (← inferType recursive) (some 2) fun ys _ => do
      let #[y, h] := ys | throwError "the recursive binder of {functional} has no relation"
      mkLambdaFVars #[y, x] (← inferType h)

/-- The well-founded recursion of the Lean function `lean` of `arity` parameters (`Recursion`),
from its value at its parameters: `WellFounded.fix wf F x`, after the unfolding of a packing
`f._unary` of several parameters, or `WellFounded.Nat.fix h F x`, of the relation `measure h`. -/
def recursionOf (lean : Expr) (arity : Nat) : MetaM Recursion := do
  let .const f us := lean.getAppFn | throwError "the Lean function {lean} is not a constant"
  unless ← isRecursiveDefinition f do throwError "{f} is not defined by recursion"
  let value ← instantiateValueLevelParams (← getConstInfo f) us
  forallBoundedTelescope (← inferType lean) (some arity) fun xs _ => do
    unless xs.size == arity do throwError "{f} has fewer than {arity} parameters"
    let body := value.beta (lean.getAppArgs ++ xs)
    let body ← match body.getAppFn with
      | .const g vs =>
        if g != f && f.isPrefixOf g then
          pure ((← instantiateValueLevelParams (← getConstInfo g) vs).beta body.getAppArgs)
        else pure body
      | _ => pure body
    let (relation, wf, functional, x) ← match body.getAppFn, body.getAppNumArgs with
      | .const ``WellFounded.fix _, 6 =>
        pure (body.getArg! 2, body.getArg! 3, body.getArg! 4, body.getArg! 5)
      | .const ``WellFounded.Nat.fix _, 5 => do
        let functional := body.getArg! 3
        let relation ← functionalRelation functional
        let wf ← mkAppOptM ``WellFoundedRelation.wf
          #[body.getArg! 0, ← mkAppM ``measure #[body.getArg! 2]]
        let wf ← mkExpectedTypeHint wf (← mkAppM ``WellFounded #[relation])
        pure (relation, wf, functional, body.getArg! 4)
      | _, _ => throwError "the value of {f} is not a well-founded recursion"
    let decreases ← functional.getUsedConstants.toList.filterM fun c =>
      return (← getConstInfo c) matches .thmInfo _
    return { pack := ← mkLambdaFVars xs x, relation, wf, decreases }

/-- The truth values `hypotheses` of the conditions of a branch, and the propositions of the ones
on `decide p` (`of_decide_eq_true`, `of_decide_eq_false`). -/
def branchFacts (hypotheses : List Expr) : MetaM (List Expr) :=
  hypotheses.foldlM (init := []) fun facts h => do
    let some (_, left, right) := (← instantiateMVars (← inferType h)).eq? | return facts ++ [h]
    unless left.isAppOfArity ``Decidable.decide 2 do return facts ++ [h]
    if right.isConstOf ``Bool.true then return facts ++ [h, ← mkAppM ``of_decide_eq_true #[h]]
    if right.isConstOf ``Bool.false then return facts ++ [h, ← mkAppM ``of_decide_eq_false #[h]]
    return facts ++ [h]

/-- A proof of `goal`, the relation of a recursion at the arguments of a recursive call and at the
parameters, by the first of the theorems `decreases` of the recursion whose conclusion is `goal`
and whose premises are among `facts`. -/
def decreasingProof (decreases : List Name) (goal : Expr) (facts : List Expr) : MetaM Expr := do
  for name in decreases do
    let found? ← withNewMCtxDepth do
      let proof ← mkConstWithFreshMVarLevels name
      let (premises, _, conclusion) ← forallMetaTelescopeReducing (← inferType proof)
      unless ← isDefEq conclusion goal do return none
      for premise in premises do
        unless ← premise.mvarId!.isAssigned do
          let type ← instantiateMVars (← inferType premise)
          let fact? ← facts.findM? fun fact => do isDefEq type (← inferType fact)
          let some fact := fact? | return none
          premise.mvarId!.assign fact
      let proof ← instantiateMVars (mkAppN proof premises)
      return if proof.hasMVar then none else some proof
    if let some proof := found? then return proof
  throwError "no decreasing theorem among {decreases} proves {goal} from the truth values of \
    the branch"

/-- The proof of `ReadsArguments var parameters expected`: for each parameter `(x, t)`, the value
`value` that `var` reads at it (`Eq.refl`, by the kernel) and `argumentEquation` of it and of its
expected value. -/
def readsProof (valueType var : Expr) :
    List (Clight.Ident × Clight.CType) → List Entry → List Expr → MetaM Expr
  | (x, t) :: parameters, entry :: entries, expected :: rest => do
    let some_ := mkApp (mkConst ``Option.some [0]) valueType
    let read ← mkExpectedTypeHint (← mkEqRefl (mkApp some_ entry.value))
      (← mkEq (mkApp2 var (quote x) (quote t)) (mkApp some_ entry.value))
    let head ← mkEqTrans read
      (← mkCongrArg some_ (← argumentEquation entry.value expected entry.word?))
    let tail ← readsProof valueType var parameters entries rest
    return mkApp4 (mkConst ``And.intro) (← inferType head) (← inferType tail) head tail
  | _, _, _ => return mkConst ``True.intro

/-- The label of the start of the body of `node` when the body jumps back to it: the body `L: s`
with a `goto L` in `s` (`jumpsTo`). -/
def Node.loopLabel? (node : Node) : Option Clight.Ident :=
  match node.function.body with
  | .label label statement => if jumpsTo label statement then some label else none
  | _ => none

/-- The statement and proof of the `Computes` theorem of `node`, `∀ runtime a, computesStatement
program runtime node [a.1, ...]` (at `runtime? := some runtime`, `∀ a, ...` at that runtime
interface), when its body `L: s` jumps back to its label `L` (`Node.loopLabel?`) and its Lean
function is a well-founded recursion (`recursionOf`): `computes_of_callsReturn_loop` at the
relation of the recursion pulled back to the arguments (`InvImage`), whose step is the derivation
of `CallsReturn` from `s` (`callsReturnFromWith`, at each constructor of its `Bool` and enumeration
parameters) whose jumps to `L` are the induction hypothesis at the arguments of the jump, the
decreasing proof of the call (`decreasingProof`) and the proof that the reader at the jump reads
those arguments (`readsProof`); the callees `callees`, the header functions `headers`, the external
functions `externals` and the proof `namesNodup` are those of `computesTheoremAt`. -/
def computesLoopTheoremAt (program namesNodup : Expr) (node : Node)
    (callees : List (Clight.Ident × Node)) (headers : List HeaderNode)
    (externals : List ExternalNode := []) (runtime? : Option Expr := none) :
    MetaM (Expr × Expr) := do
  let some label := node.loopLabel? | throwError "the body does not jump back to its start"
  let scalars := node.signature.scalars.toList
  if node.slots.any id || scalars.any (·.isTagged) then
    throwError "a recursion with an erased parameter or a small Int or Nat parameter"
  let recursion ← recursionOf node.lean scalars.length
  let body := node.function.body
  let some (target, targetE, after) ← ClosureRoute.labeled? label body (quote body) []
    | throwError "the body has no label {identifierText label}"
  unless after.isEmpty do throwError "the body has statements after its label"
  let statementType := toTypeExpr Clight.Statement
  let afterE := mkApp (mkConst ``List.nil [0]) statementType
  withLocalDeclD `runtime (mkConst ``Concrete.Runtime.Interface) fun runtimeVar => do
  let runtime := runtime?.getD runtimeVar
  let bound := if runtime?.isSome then #[] else #[runtimeVar]
  let model := mkApp2 (mkConst ``Concrete.clightModel) program runtime
  let functionE := node.functionE
  let valueType := mkApp (mkConst ``ClightSemantics.Model.Value) model
  let tempsType := mkApp (mkConst ``ClightSemantics.TempEnvironment) model
  let varType ← mkArrow (mkConst ``Clight.Ident) (← mkArrow (mkConst ``Clight.CType)
    (mkApp (mkConst ``Option [0]) valueType))
  let parameters := mkApp (mkConst ``Clight.Function.parameters) functionE
  let inputType := node.signature.inputType
  let components (a : Expr) : MetaM (List Expr) := do
    if scalars.isEmpty then return []
    return (← Tactic.Header.tupleComponents a scalars.length).toList
  let pack (parts : List Expr) : Expr :=
    recursion.pack.beta ((scalars.zip parts).map fun (scalar, x) => scalar.value x).toArray
  let reader (arguments : Expr) : Expr :=
    mkAppN (mkConst ``parameterValue?) #[valueType, parameters, arguments]
  let returnedOf (parts : List Expr) : Expr :=
    mkApp (mkConst ``scalarValue) (node.signature.result.encode (node.application parts))
  let callsReturnType (var statementE temps w : Expr) : Expr :=
    mkAppN (mkConst ``CallsReturn) #[program, runtime, functionE, var, statementE, afterE, temps, w]
  let overInput (k : Expr → List Expr → MetaM Expr) : MetaM Expr :=
    withLocalDeclD `a inputType fun a => do mkLambdaFVars #[a] (← k a (← components a))
  let argumentsFn ← overInput fun _ parts => node.arguments parts
  let returnedFn ← overInput fun _ parts => return returnedOf parts
  let readerFn ← overInput fun _ parts => return reader (← node.arguments parts)
  let packFn ← overInput fun _ parts => return pack parts
  let relation ← mkAppM ``InvImage #[recursion.relation, packFn]
  let wf ← mkAppM ``InvImage.wf #[packFn, recursion.wf]
  -- `∀ var, ReadsArguments var parameters (arguments b) → ∀ temps, CallsReturn var s [] temps
  -- (returned b)`, the conclusion of the induction hypothesis at `b`.
  let continues (b : Expr) : MetaM Expr :=
    withLocalDeclD `var varType fun var => do
    withLocalDeclD `hreads (mkAppN (mkConst ``ReadsArguments)
        #[valueType, var, parameters, mkApp argumentsFn b]) fun hreads => do
    withLocalDeclD `temps tempsType fun temps => do
      mkForallFVars #[var, hreads, temps] (callsReturnType var targetE temps (mkApp returnedFn b))
  let hypothesisType (a : Expr) : MetaM Expr :=
    withLocalDeclD `b inputType fun b => do
    withLocalDeclD `hlt (mkApp2 relation b a) fun hlt => do
      mkForallFVars #[b, hlt] (← continues b)
  let (namesProof, byValue) ← node.entryPremises
  let binders := (List.range scalars.length).zip scalars |>.map fun (i, scalar) =>
    (Name.mkSimple s!"x{i}", fun _ => pure scalar.leanType)
  let stepCurried ← withLocalDeclsD binders.toArray fun ys => do
    let goal ← withLocalDeclD `ih (← hypothesisType (← tupleOf ys.toList)) fun ih => do
      withLocalDeclD `temps tempsType fun temps => do
        mkForallFVars #[ih, temps] (callsReturnType (reader (← node.arguments ys.toList)) targetE
          temps (returnedOf ys.toList))
    let splits := (ys.toList.zip scalars).filterMap fun (y, scalar) =>
      scalar.cases?.map fun (casesOn, constructors) => (y, casesOn, constructors)
    let leaf (goal : Expr) : MetaM Expr :=
      forallBoundedTelescope goal (some 2) fun hs conclusion => do
        let #[ih, temps] := hs | throwError "the step has no induction hypothesis"
        let var := conclusion.getArg! 3
        let returned := conclusion.getArg! 7
        let parts := node.decodeArguments (var.getArg! 2)
        withLocalDeclD `memory (mkApp (mkConst ``ClightSemantics.Model.Memory) model)
            fun memory => do
          let context ← node.context program runtime namesNodup callees headers externals
            runtime?.isNone parts returned memory
          let jump (variables : List (Clight.Ident × Clight.CType × Entry)) (var tempsE : Expr)
              (hypotheses : List Expr) : MetaM (Expr × Expr) := do
            let entries ← node.function.parameters.mapM fun (x, _) => do
              let some (_, _, entry) := variables.find? (·.1 == x)
                | throwError "the parameter {identifierText x} has no value at the jump"
              return entry
            let partsB ← (scalars.zip entries).mapM fun (scalar, entry) => argumentOf scalar entry
            let hlt ← decreasingProof recursion.decreases
              (mkApp2 recursion.relation (pack partsB) (pack parts)).headBeta
              (← branchFacts hypotheses)
            let expected ← listElementsWhnf (← node.arguments partsB)
            let hreads ← readsProof valueType var node.function.parameters entries expected
            return (node.application partsB,
              mkAppN ih #[← tupleOf partsB, hlt, var, hreads, tempsE])
          let derivation ← callsReturnFromWith (some { label, jump }) context
            (node.parameterEntries parts) var [] temps target [] targetE afterE
          mkLambdaFVars #[ih, temps] derivation
    mkLambdaFVars ys (← casesProve leaf goal splits)
  let stepFn ← overInput fun _ parts => return mkAppN stepCurried parts.toArray
  -- The entry: the body is the label of the statement `s`, read at the arguments themselves.
  let entryFn ← withLocalDeclD `a inputType fun a => do
    let arguments ← node.arguments (← components a)
    let var := reader arguments
    withLocalDeclD `H (← continues a) fun hypothesis => do
    withLocalDeclD `temps tempsType fun temps => do
      let elements ← listElementsWhnf arguments
      let entries := elements.map fun value => Entry.mk value none none none
      let reads ← readsProof valueType var node.function.parameters entries elements
      let inner := mkAppN hypothesis #[var, reads, temps]
      mkLambdaFVars #[a, hypothesis, temps] (mkAppN (mkConst ``CallsReturn.label)
        #[program, runtime, functionE, var, quote label, targetE, afterE, temps,
          mkApp returnedFn a, inner])
  let lengthFn ← overInput fun _ _ => do mkEqRefl (← mkAppM ``List.length #[parameters])
  let castedFn ← overInput fun _ parts =>
    castedProof program runtime (node.slotsOf parts) (node.function.parameters.map (·.2))
  let readsFn ← overInput fun _ parts => do
    let arguments ← node.arguments parts
    withLocalDecl `x .implicit (mkConst ``Clight.Ident) fun x => do
    withLocalDecl `t .implicit (mkConst ``Clight.CType) fun t => do
    withLocalDecl `u .implicit valueType fun u => do
    withLocalDeclD `h (← mkEq (mkApp2 (reader arguments) x t)
        (mkApp (mkApp (mkConst ``Option.some [0]) valueType) u)) fun h => do
      mkLambdaFVars #[x, t, u, h] (← mkAppM ``And.left #[mkAppN
        (mkConst ``member_of_parameterValue?) #[model, parameters, arguments, x, t, u, h]])
  withLocalDeclD `a inputType fun a => do
    let parts ← components a
    let proof := mkAppN (mkConst ``computes_of_callsReturn_loop)
      #[inputType, program, runtime, functionE, argumentsFn, returnedFn, readerFn, relation, wf,
        targetE, afterE, namesProof, byValue, lengthFn, castedFn, readsFn, entryFn, stepFn, a]
    let value ← mkLambdaFVars (node.erased ++ bound ++ #[a]) proof
    let type ← mkForallFVars (node.erased ++ bound ++ #[a])
      (← computesStatement program runtime node parts)
    return (type, value)

end CertiLean.Tactic.Certify.Calls
