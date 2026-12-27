/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Decide.Failure
public import CertiLean.Tactic.Decide.Fusion
public import CertiLean.Tactic.Decide.Invariant
public import Init.Internal.Order.While

import all Init.Data.Range.Polymorphic.SInt
import all Init.Data.Range.Polymorphic.UpwardEnumerable

/-!
# Proofs of a decision in Lean

The attempts of `certified_decide` that make no claim about C code: the direct check
(`kernelDecision`), symbolic evaluation (`symbolicDecision`) and rewriting (`rewriting`). Each
gives a proof that the kernel has checked and that depends on no axiom but the standard three, or a
`Failure`, which is `Failure.refuted` when the attempt shows that the proposition is false.
`withBudget` limits an attempt.
-/

public meta section

namespace CertiLean.Tactic.Decide

open Lean Meta Elab
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify

/-- Whether `err` is the kernel's limit of steps (option `maxHeartbeats`). Its other limit, the
depth of the recursion, does not depend on an option. -/
private def isStepLimit (err : Exception) : CoreM Bool := do
  unless ← isKernelLimit err do return false
  let timeout ← (Kernel.Exception.deterministicTimeout.toMessageData {}).toString
  return (← err.toMessageData.toString) == timeout

/-- The auxiliary lemma `p` with this proof, checked by the kernel, or why there is none: the limit
of the kernel's steps, or an axiom outside the standard three. Another error of the kernel is
thrown. -/
private def checkedLemma (p proof : Expr) : TermElabM (Except Failure Expr) := do
  let levels := (collectLevelParams (collectLevelParams {} p) proof).params.toList
  let name ← try mkAuxLemmaSync levels p proof catch err =>
    if ← isStepLimit err then return .error (.steps (maxHeartbeats.get (← getOptions)))
    throw err
  unless ← Axioms.standardOnly #[name] do
    if let .error why ← (auditedAxioms [name]).run then
      return .error (.error m!"{why.phase}: {why.reason}")
  return .ok (mkConst name (levels.map mkLevelParam))

/-- The failure of an attempt that finds the value `false` for `decision`: the proposition is false,
as `how` says, once the kernel has checked the proof `eq` of `decision = false` and it uses no axiom
but the standard three. -/
def refutation (decision eq : Expr) (how : MessageData) : TermElabM Failure := do
  match ← checkedLemma (← mkEq decision (mkConst ``Bool.false)) eq with
  | .ok _ => return .refuted how
  | .error why => return why

/-- The attempt `x` with `limit` thousand allocations of its own, within the limit of the
elaboration, and with `limit` thousand steps for each kernel check in it, however much it has
allocated before the check. A step of `cbv` allocates at least once, so its limit of steps is no
other limit. For `0`, which is for the direct check, there is no limit of its own. The recursion may
nest deeper than Lean's default allows, as a long computation does. Reaching a limit is a
`Failure`. -/
def withBudget (limit : Nat) (x : TermElabM (Except Failure α)) : TermElabM (Except Failure α) := do
  let now ← IO.getNumHeartbeats
  let bound (c : Core.Context) := if limit == 0 then c else
    let cap := now - c.initHeartbeats + limit * 1000
    { c with maxHeartbeats := if c.maxHeartbeats == 0 then cap else min cap c.maxHeartbeats }
  let limits (o : Options) :=
    let o := maxRecDepth.set (maxHeartbeats.set o limit) (max recordingRecDepth (maxRecDepth.get o))
    if limit == 0 then o else Tactic.Cbv.cbv.maxSteps.set o (limit * 1000)
  withOptions limits <| withTheReader Core.Context bound <| tryCatchRuntimeEx x fun err => do
    if err.isMaxHeartbeat then return .error (.allocations limit)
    if err.isMaxRecDepth then return .error (.depth (← MonadRecDepth.getMaxRecDepth))
    throw err

/-- The failure of an evaluation that ends at `term`, which can use the local context. -/
private def stoppedTerm (term : Expr) : MetaM Failure :=
  return .stopped (← addMessageContextFull m!"{term}")

/-- Lean's own kernel decision of `p`, the proof of `decide +kernel`: the kernel evaluates
`decide p` while it checks `of_decide_eq_true (Eq.refl true) : p`. No code is compiled, so the proof
says nothing about C code. When the check ends without the value `true`, the kernel evaluates the
decision once more, which takes no longer than the check. For the value `false`, a third evaluation
checks `decide p = false`, which refutes `p`. Otherwise the failure names the constant that the
evaluation waits for, or the limit of the search for it (`kernelStop`). -/
def kernelDecision (p inst : Expr) : TermElabM (Except Failure Expr) := do
  let limit := maxHeartbeats.get (← getOptions)
  let search := if limit == 0 then maxHeartbeats.defValue else limit
  let yes := mkConst ``Bool.true
  let decision := mkApp2 (mkConst ``Decidable.decide) p inst
  let eq := mkExpectedPropHint (← mkEqRefl yes) (← mkEq decision yes)
  let checked ← tryCatchRuntimeEx
    (checkedLemma p (mkApp3 (mkConst ``of_decide_eq_true) p inst eq)) fun err => do
      if err.isInterrupt then throw err
      if err.isRuntime || (← isKernelLimit err) then return .error (.error err.toMessageData)
      return .error (.notTrue search)
  let .error (.notTrue _) := checked | return checked
  -- No record: without a place where the kernel stops, the failure is the one of the check above.
  match ← tryCatchRuntimeEx (kernelStop search decision) fun err =>
      if err.isInterrupt then throw err else pure .unknown with
  | .done v =>
    unless v.isConstOf ``Bool.false do return .error (← stoppedTerm v)
    let how := "Lean's kernel evaluates its decision to `false`"
    return .error (← refutation decision (← mkEqRefl v) how)
  | .blocked constant why => return .error (.blocked constant why)
  | .unknown => return checked

/-- Run Lean's evaluator with its usual expression-sharing mode. In Lean 4.37
`cbvEntry` deliberately skips sharing checks for kernel projections, while
`sym.debug` still demands pointer-identical terms in the low-level builder.
An unrelated debug session can therefore panic even on word comparisons.
This option is local to the evaluator. The kernel checks the resulting equality
and the axiom audit sees the entire proof. -/
private def reduceCbv (e : Expr) : MetaM Sym.Simp.Result :=
  withOptions (fun o => Sym.sym.debug.set o false) (Tactic.Cbv.cbvEntry e)

/-- For `f x = g y`, normalize just the inputs when symbolic evaluation of the full decision
reaches the recursion limit. Congruence gives `f x = f x′` and `g y = g y′`, so the kernel still has
to verify `f x′ = g y′` by conversion when it checks the proof. A side without a step stays as it
is. -/
private def reduceInputs? (p : Expr) : MetaM (Option Expr) := do
  let some (_, lhs, rhs) := p.eq? | return none
  let reduce (e : Expr) : MetaM (Option Expr) := do
    let .app f x := e.consumeMData | return none
    let .step _ h .. ← reduceCbv x | return none
    return some (← mkCongrArg f h)
  match ← reduce lhs, ← reduce rhs with
  | none, none => return none
  | some h, none => return some h
  | none, some h => return some (← mkEqSymm h)
  | some h, some h' => return some (← mkEqTrans h (← mkEqSymm h'))

/-- Why symbolic evaluation ends at `value`, which is no Boolean value: the constant without a value
that `value` waits for, when a short search finds one. A definition by well-founded recursion is no
reason, since symbolic evaluation has equations for it. -/
private def stoppedAt (value : Expr) : TermElabM Failure := do
  match ← withBudget 1000 (.ok <$> stopOf whnf 1000 value) with
  | .ok (.blocked _ .recursion) | .ok (.done _) | .ok .unknown | .error _ => stoppedTerm value
  | .ok (.blocked constant why) => return .blocked constant why

/-- `x` with `rules` besides the rules that `cbv` has (`@[cbv_eval]`). The table of rules changes
only for `x` (`asyncMode := .local`): Lean allows no other change of it in the proof of a theorem,
which it elaborates apart from the file. -/
private def withRules (rules : Array Tactic.Cbv.CbvEvalEntry) (x : TermElabM α) : TermElabM α := do
  let table := Tactic.Cbv.cbvEvalExt.ext
  let before := table.getState (asyncMode := .local) (← getEnv)
  let after := { before with stateStack := before.stateStack.map fun top =>
    { top with state := rules.foldl (·.addEntry ·) top.state } }
  modifyEnv (table.modifyState (asyncMode := .local) · fun _ => after)
  try x finally modifyEnv (table.modifyState (asyncMode := .local) · fun _ => before)

/-- The value of the closed decision `decision` by symbolic evaluation, with a proof of
`decision = value`. -/
private def evaluate (decision : Expr) : TermElabM (Except Failure (Bool × Expr)) := do
  let .step value eq .. ← reduceCbv decision | return .error (← stoppedAt decision)
  if value.isConstOf ``Bool.true then return .ok (true, eq)
  if value.isConstOf ``Bool.false then return .ok (false, eq)
  return .error (← stoppedAt value)

/-- `evaluate` for a decision that depends on the word size of the platform, which Lean leaves open:
once with 32 and once with 64 bits, where the equation for `System.Platform.numBits` is a rule. The
two proofs give one (`System.Platform.numBits_eq`) if the values agree. -/
private def evaluateAtWordSizes (decision : Expr) : TermElabM (Except Failure (Bool × Expr)) := do
  let numBits := ``System.Platform.numBits
  let evaluateAt (n : Nat) : TermElabM (Except Failure (Bool × Expr)) := do
    withLocalDeclD `h (← mkEq (mkConst numBits) (mkNatLit n)) fun h => do
      let rule := { origin := `h, appFn := numBits, thm := ← Sym.Simp.mkTheoremFromExpr h }
      match ← withRules #[rule] (evaluate decision) with
      | .ok (value, eq) => return .ok (value, ← mkLambdaFVars #[h] eq)
      | .error why => return .error why
  match ← evaluateAt 32 with
  | .error why => return .error why
  | .ok (value, eq) => match ← evaluateAt 64 with
    | .error why => return .error why
    | .ok (value', eq') =>
      if value == value' then
        return .ok (value, ← mkAppM ``Or.elim #[mkConst ``System.Platform.numBits_eq, eq, eq'])
      return .error (.error m!"the decision is `{value}` where a word has 32 bits, and `{value'}` \
        where it has 64")

/-- A proof of `p` by Lean's symbolic evaluator `cbv`: it computes `decide p` by proved equations,
so that it also evaluates definitions by well-founded recursion and, by
`repeatM.Internal.eq_of_monadTail`, `while` loops in a monad where they have a least fixed point
(`Lean.Order.MonadTail`), which both stop the kernel. If that gives no value and the word size of
the platform stops this evaluation or the kernel (`atWordSizes`), the decision is evaluated at both
sizes. The value `false`, whose equation the kernel checks too, refutes `p`. When the recursion gets
too deep, only the inputs of an equation are evaluated (`reduceInputs?`), and unless the kernel then
finds the two sides equal, the depth is the reason. -/
def symbolicDecision (p inst : Expr) (atWordSizes := false) : TermElabM (Except Failure Expr) := do
  let decision := mkApp2 (mkConst ``Decidable.decide) p inst
  let evaluation := do
    let result ← evaluate decision
    let .error why := result | return result
    unless atWordSizes || why matches .blocked _ .wordSize do return result
    evaluateAtWordSizes decision
  let loop ← Tactic.Cbv.mkCbvTheoremFromConst ``repeatM.Internal.eq_of_monadTail
  withRules #[loop] do
    match ← tryCatchRuntimeEx (some <$> evaluation) fun err =>
        if err.isMaxRecDepth then pure none else throw err with
    | none =>
      let tooDeep := .error (.depth (← MonadRecDepth.getMaxRecDepth))
      let some proof ← reduceInputs? p | return tooDeep
      -- No record: the evaluation was too deep, and this is the answer.
      try checkedLemma p proof catch _ => return tooDeep
    | some (.ok (true, eq)) => checkedLemma p (mkApp3 (mkConst ``of_decide_eq_true) p inst eq)
    | some (.ok (false, eq)) =>
      let how := "symbolic evaluation proves that its decision is `false`"
      return .error (← refutation decision eq how)
    | some (.error why) => return .error why

/-- Compare a list with a finite specification by inspecting the expected positions
and the first position past the end. No bound on the list being checked is assumed. -/
theorem eqOfPrefix {α : Type u} {xs ys : List α}
    (h : ∀ i : Fin (ys.length + 1), xs[i.val]? = ys[i.val]?) : xs = ys := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i ≤ ys.length
  · exact h ⟨i, by omega⟩
  have e : xs[ys.length]? = none := (h ⟨ys.length, by omega⟩).trans (by simp)
  have := List.getElem?_eq_none_iff.mp e
  rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-! Project machine-word range elements to their natural or signed values so
the same prefix check can be proved for both possible platform widths. -/
section
open Std.PRange

/-- Unsigned successors exist exactly while the sum fits the platform word. -/
theorem usizeSuccMany (x : USize) (n : Nat) :
    (UpwardEnumerable.succMany? n x).map USize.toNat =
    if x.toNat + n < 2 ^ System.Platform.numBits then some (x.toNat + n) else none := by
  simp only [UpwardEnumerable.succMany?, ← USize.size_eq_two_pow]
  split <;> rfl

/-- A nonnegative step from a signed word can overflow only at the upper bound. -/
theorem isizeSuccMany (x : ISize) (n : Nat) :
    (UpwardEnumerable.succMany? n x).map ISize.toInt =
    if x.toInt + n ≤ (2 : Int) ^ (System.Platform.numBits - 1) - 1 then some (x.toInt + n)
    else none := by
  simp only [UpwardEnumerable.succMany?, ← ISize.toInt_maxValue]
  split
  · rename_i h
    have h1 : x.toInt + n ≤ ISize.maxValue.toInt := h
    rw [ite_eq_left h1, Option.map_some, ISize.toInt_ofIntLE]
  · rename_i h
    have h1 : ¬ x.toInt + n ≤ ISize.maxValue.toInt := h
    rw [ite_eq_right h1]
    rfl

/-- Check an exclusive unsigned endpoint after projection to naturals. -/
theorem usizeFilterLT (x : Option USize) (y : USize) :
    (x.filter (· < y)).map USize.toNat = (x.map USize.toNat).filter (· < y.toNat) := by
  exact (Option.filter_map (f := USize.toNat) (p := (· < y.toNat))).symm

/-- Check an inclusive unsigned endpoint after projection to naturals. -/
theorem usizeFilterLE (x : Option USize) (y : USize) :
    (x.filter (· ≤ y)).map USize.toNat = (x.map USize.toNat).filter (· ≤ y.toNat) := by
  exact (Option.filter_map (f := USize.toNat) (p := (· ≤ y.toNat))).symm

/-- An unsigned range with no lower bound starts at zero. -/
theorem usizeLeast : (UpwardEnumerable.least : USize) = 0 := by exact rfl

/-- Check an exclusive signed endpoint after projection to integers. -/
theorem isizeFilterLT (x : Option ISize) (y : ISize) :
    (x.filter (· < y)).map ISize.toInt = (x.map ISize.toInt).filter (· < y.toInt) := by
  exact (Option.filter_map (f := ISize.toInt) (p := (· < y.toInt))).symm

/-- Check an inclusive signed endpoint after projection to integers. -/
theorem isizeFilterLE (x : Option ISize) (y : ISize) :
    (x.filter (· ≤ y)).map ISize.toInt = (x.map ISize.toInt).filter (· ≤ y.toInt) := by
  exact (Option.filter_map (f := ISize.toInt) (p := (· ≤ y.toInt))).symm

/-- A signed range with no lower bound starts at the minimum representable word. -/
private theorem isizeLeast : (UpwardEnumerable.least : ISize) = ISize.minValue := by exact rfl

end

/-- The negative and nonnegative halves together exhaust all bit patterns at either width. -/
private theorem isizeFull (r : Std.Rii ISize) : r.size = 2 ^ System.Platform.numBits := by
  change ((2 : Int) ^ (System.Platform.numBits - 1) - ISize.minValue.toInt).toNat = _
  rw [ISize.toInt_minValue]
  cases System.Platform.numBits_eq with
  | inl h => rw [h]; decide +kernel
  | inr h => rw [h]; decide +kernel

/-- Expose the width in the cardinality of the full unsigned range. -/
theorem usizeFull (r : Std.Rii USize) : r.size = 2 ^ System.Platform.numBits := by rfl

/-- The proof of `p = q` that rewriting used, where `proof` is its proof of `p` from the goal `rest`
that it left, which is `q`. If `simp` changed the goal without such a proof, the two are equal by
definition. -/
private def rewritingEq (p q proof : Expr) (rest : MVarId) : MetaM Expr := do
  let_expr Eq.mpr _ _ eq last := proof | mkExpectedTypeHint (← mkEqRefl p) (← mkEq p q)
  if last == .mvar rest then return eq else mkExpectedTypeHint (← mkEqRefl p) (← mkEq p q)

/-- Reducing an array equation directly can traverse both arrays again at
each index. Project large terms and generated arrays to lists first. On short
literals, setting up the rewrites costs more than the direct comparison.
Lean splits long literals into let bindings, so `arrayLit?` may not recognize
them. The length cutoff only orders the attempts. -/
def preferArrayEquality (p : Expr) : Bool := Id.run do
  let some (ty, _, _) := p.consumeMData.eq? | return false
  unless ty.isAppOf ``Array do return false
  return (p.find? fun e =>
    e.isConstOf ``Array.range || e.isConstOf ``Array.range' || e.isConstOf ``Array.replicate ||
    e.isConstOf ``Array.ofFn ||
    (e.isAppOfArity ``List.toArray 2 && e.arrayLit?.all (fun (_, xs) => xs.length ≥ 24))).isSome

/-- Decide only the base case once induction proves an iteration constant.
A negative answer also requires an audited equality back to the original goal. -/
def invariantDecision (p e : Expr) : TermElabM (Except Failure Expr) := do
  let some (q, eq) ← invariantEq? p e
    | return .error (.noRule "the step does not preserve its initial value")
  let some inst ← synthInstance? (mkApp (mkConst ``Decidable) q)
    | return .error (.noRule "no decision instance for the base case")
  match ← kernelDecision q inst with
  | .ok proof => checkedLemma p (← mkEqMPR eq proof)
  | .error (.refuted how) =>
    return .error <| match ← checkedLemma (← mkEq p q) eq with
      | .ok _ => .refuted m!"induction reduces the goal to `{q}`, and {how}"
      | .error why => why
  | .error why => return .error why

/-- A proof of `p` by rewriting. Rules for the observations of a container (`observationRules`) can
avoid building it, and the alternatives after them compare long ranges position by position and
prove a result about machine words at both word sizes of the platform. If these do not prove the
goal that the rules leave, the kernel and then symbolic evaluation decide it. If it is false, that
refutes `p` only with a checked proof that the two are equal, since a rule can use an instance that
depends on another axiom. A goal that no rule changes is left to the attempts of its own for that,
except with `afterReplay`: then replay has checked the result of the decision, and only a proof in
Lean is missing. -/
def rewriting (p : Expr) (afterReplay := false) : TermElabM (Except Failure Expr) := do
  let goal ← mkFreshExprSyntheticOpaqueMVar p
  -- Propagate a failure before error recovery can insert a placeholder.
  let run (goal : MVarId) (tac : TSyntax `tactic) : TermElabM (List MVarId) :=
    Tactic.run goal <| Tactic.withoutRecover <| Tactic.evalTactic tac
  let close : TermElabM (Except Failure Expr) := do checkedLemma p (← instantiateMVars goal)
  let mut projection : Option MessageData := none
  if preferArrayEquality p then
    -- Push toList through each producer before reducing its arguments. The
    -- projected proof goes through the same kernel and axiom checks as any
    -- other rewrite. On failure, restore the goal and auxiliary lemmas.
    let before ← saveState
    let projected ← try
        let [] ← run goal.mvarId! (← `(tactic| (
          simp only [↓ ← Array.toList_inj, ↓ Array.toList_reverse, List.reverse_reverse,
            ↓ Array.toList_map, ↓ Array.toList_filter, ↓ Array.toList_filterMap,
            ↓ Array.toList_flatMap, ↓ Array.toList_flatten, ↓ Array.toList_extract,
            ↓ List.extract_eq_take_drop, ↓ Array.toList_takeWhile, ↓ Array.toList_zip,
            ↓ Array.toList_zipWith, ↓ Array.toList_append, ↓ Array.toList_push, ↓ Array.toList_pop,
            ↓ Array.toList_eraseIdx, ↓ Array.toList_insertIdx, ↓ Array.toList_range,
            ↓ Array.toList_range', ↓ Array.toList_replicate, ↓ Array.toList_ofFn,
            ↓ List.toList_toArray] <;> decide +kernel)))
          | throwError "incomplete proof after projecting the arrays to lists"
        close
      catch err =>
        if err.isInterrupt then throw err
        pure (.error (.error err.toMessageData))
    let .error why := projected | return projected
    before.restore
    projection := some why.toMessageData
  -- Retain both explanations if neither form of the equation closes.
  let noRule (why : MessageData) : Failure :=
    match projection with
    | none => .noRule why
    | some detail => .noRule m!"projecting arrays to lists: {detail}\n{why}"
  let rules ← (observationRules p).mapM fun n =>
    `(Lean.Parser.Tactic.simpLemma| ↓ $(mkCIdent n):ident)
  -- Keep the goal that the rules leave across all alternatives. Backtracking to the original one
  -- can force a large allocation even when the reduced decision is false.
  -- The signed full-range rule needs a private Lean instance. Its absence must not
  -- disable every other simplification in a modular client.
  let visibleRules (names : Array Name) : TermElabM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) := do
    let env ← getEnv
    (names.filter env.contains).mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident)
  let widths ← visibleRules #[``usizeFull, ``isizeFull]
  let [rest] ← run goal.mvarId! (← `(tactic| try simp only [$widths,*, $rules,*]))
    | close
  let saved ← saveState
  let decideWord ← `(tactic| (
    cases System.Platform.numBits_eq with
    | inl h => rw [h]; decide +kernel
    | inr h => rw [h]; decide +kernel))
  let signedStart ← visibleRules #[``isizeLeast]
  let tac ← `(tactic| (
    first
    | apply eqOfPrefix
      simp only [Std.Rcc.getElem?_toList_eq, Std.Rco.getElem?_toList_eq, Std.Rci.getElem?_toList_eq,
        Std.Roc.getElem?_toList_eq, Std.Roo.getElem?_toList_eq, Std.Roi.getElem?_toList_eq,
        Std.Ric.getElem?_toList_eq, Std.Rio.getElem?_toList_eq, Std.Rii.getElem?_toList_eq]
      decide +kernel
    | rw [String.hash_eq, String.Slice.hash_eq]
      apply congrArg String.hash
      -- A module can use the public equations for slices even when the
      -- implementation of String.Slice.copy does not reduce.
      first
      | rfl
      | rw [String.copy_toSlice]
      | apply String.toList_injective
        simp only [String.Slice.toList_copy_drop, String.Slice.toList_copy_take,
          String.Slice.toList_copy_dropEnd, String.Slice.toList_copy_takeEnd,
          String.copy_toSlice] <;> decide +kernel
    | simp only [← USize.toBitVec_inj, USize.toBitVec_neg, USize.toBitVec_ofNat,
        ← ISize.toBitVec_inj, ← Int8.toBitVec_inj, ← Int16.toBitVec_inj,
        ← Int32.toBitVec_inj, ← Int64.toBitVec_inj, ISize.toBitVec_neg, ISize.toBitVec_ofNat,
        Int8.toBitVec_toISize, Int16.toBitVec_toISize, Int32.toBitVec_toISize,
        Int64.toBitVec_toISize, ISize.toBitVec_toInt8, ISize.toBitVec_toInt16,
        ISize.toBitVec_toInt32, ISize.toBitVec_toInt64]
      $decideWord:tactic
    | first
      | apply (List.map_inj_right (f := USize.toNat) (fun _ _ => USize.toNat_inj.mp)).mp
      | apply (List.map_inj_right (f := ISize.toInt) (fun _ _ => ISize.toInt_inj.mp)).mp
      simp only [List.map_cons, List.map_nil]
      apply eqOfPrefix
      simp only [List.getElem?_map,
        Std.Rco.getElem?_toList_eq, Std.Rcc.getElem?_toList_eq, Std.Rci.getElem?_toList_eq,
        Std.Roc.getElem?_toList_eq, Std.Roo.getElem?_toList_eq, Std.Roi.getElem?_toList_eq,
        Std.Rio.getElem?_toList_eq, Std.Ric.getElem?_toList_eq,
        usizeLeast, usizeFilterLT, usizeFilterLE, usizeSuccMany,
        $signedStart,*, isizeFilterLT, isizeFilterLE, isizeSuccMany,
        ← USize.toNat_toBitVec, USize.toBitVec_neg, USize.toBitVec_add, USize.toBitVec_ofNat,
        ← ISize.toInt_toBitVec, ISize.toBitVec_neg, ISize.toBitVec_add,
        ISize.toBitVec_minValue, ISize.toBitVec_maxValue, ISize.toBitVec_ofNat]
      $decideWord:tactic
    | rfl))
  let why ← try
      let [] ← run rest tac | throwError "certified_decide: incomplete source proof"
      return ← close
    catch err =>
      if err.isInterrupt then throw err
      pure err.toMessageData
  saved.restore
  let changed := rest != goal.mvarId!
  unless changed || afterReplay do return .error (noRule why)
  let q ← instantiateMVars (← rest.getType)
  let some inst ← synthInstance? (mkApp (mkConst ``Decidable) q)
    | return .error (.error m!"the rules leave `{q}`, without a `Decidable` instance{indentD why}")
  let finish : Except Failure Expr → TermElabM (Except Failure Expr)
    | .ok proof => do
      rest.assign proof
      close
    | .error (.refuted how) => do
      unless changed do return .error (.refuted how)
      let eq ← rewritingEq p q (← instantiateMVars goal) rest
      return .error <| match ← checkedLemma (← mkEq p q) eq with
        | .ok _ => .refuted m!"rewriting turns it into `{q}`, and {how}"
        | .error why => why
    | .error why => return .error why
  let direct ← kernelDecision q inst
  let .error why := direct | finish direct
  if why matches .refuted _ then return ← finish direct
  let symbolic ← symbolicDecision q inst (atWordSizes := why matches .blocked _ .wordSize)
  let .error why' := symbolic | finish symbolic
  if why' matches .refuted _ then return ← finish symbolic
  return .error <| if changed then .left q why why'
    else noRule m!"direct check: {why}\nsymbolic evaluation: {why'}"

end CertiLean.Tactic.Decide
