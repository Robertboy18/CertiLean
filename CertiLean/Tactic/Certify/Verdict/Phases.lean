/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.ToClight.Identifier

public import CertiLean.EndToEnd.Evaluation.Batch
public import CertiLean.Tactic.Certify.CheckedDecl
public import CertiLean.ToClight.Identifier

/-!
# Kernel proofs for large recordings

The result is the same evaluation constant and equation consumed by the
other checks. Separate declarations let the kernel release the intermediate
reductions before starting the next proof.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify

open Lean Lean.Meta CertiLean.EndToEnd

/-- Share the quoted identifier bits before replacing them by their source
names so that each identifier needs decoding only once. -/
def quoteEvaluationNames (literal : Expr) : Expr :=
  Quote.quoteSourceIdentifiers (_root_.ShareCommon.shareCommon' literal)

/-- Suffixes of the independent checks, in the order of the premises
of `evaluate_of_phases`. The certificate reader recognizes these names. -/
def evaluationParts : List Name :=
  [`resolved, `definitions, `emitted, `initialized, `lowered]

/-- The forms of the parts of the pipeline in the stages, in the order of
`evaluate_of_phases`, each with the theorem that it is the same function. -/
def phaseForms : Array (Name × Name) :=
  #[(``EmitC.FunctionSectionReadiness.checkOnce, ``EmitC.FunctionSectionReadiness.checkOnce_eq),
    (``evaluateFunctionsInKernel, ``evaluateFunctionsInKernel_eq),
    (``initializationTextInKernel, ``initializationTextInKernel_eq),
    (``buildInKernel, ``buildInKernel_eq),
    (``lowerWithDefinitionsInKernel, ``lowerWithDefinitionsInKernel_eq)]

/-- Auxiliary equations for a split of the definitions phase have the original
phase name followed by a natural number. Their numbers are consecutive in
breadth-first order, followed by pairs for heavy leaves. The original five
stages retain their names and types. -/
def evaluationPartNames (parts : Name) : CoreM (List Name) := do
  let env ← getEnv
  let base := parts ++ `definitions
  let mut parts' := evaluationParts.map (parts ++ ·)
  let mut n := 0
  while env.contains (.num base n) do
    parts' := .num base n :: parts'
    n := n + 1
  return parts'

/-- Split the quoted function list near half the work. Leave at least
one function for each leaf below the cut. A missing weight table gives
the ordinary split by length. This choice affects only proof size. -/
def splitAtWeight (sums : Array Nat) (offset count leaves : Nat) : Nat := Id.run do
  if sums.size ≤ offset + count || 2 * leaves > count then return count / 2
  let total := sums[offset]! + sums[offset + count]!
  for i in [leaves:count - leaves] do
    if total ≤ 2 * sums[offset + i]! then
      if i == leaves || total > sums[offset + i - 1]! + sums[offset + i]! then
        return i
      return i - 1
  return count - leaves

/-- Split the declaration list by cost. When a single definition dominates a
leaf, split the leaf again at the intermediate surface syntax. Each child
theorem states the exact equation needed by its parent. -/
def checkDefinitionGroups (root : Name) (doc : String) (depth count : Nat)
    (type : Expr) (sums : Array Nat := #[]) : MetaM KernelCost := do
  -- Reserve the binary tree's non-root names. Append any extra equations
  -- consecutively so that `evaluationPartNames` finds every declaration.
  return (← go depth count 0 0 type (2 ^ (depth + 1) - 2)).1
where
  /-- A leaf equation must reduce to the proposed right side. -/
  checkSide (name : Name) (type : Expr) : MetaM KernelCost := do
    let some (_, lhs, _) := type.eq? | throwError "expected an equation at {name}"
    addTheorem name type (← mkEqRefl lhs) doc
  /-- The next free index follows the auxiliary proofs in the left and right subtrees. -/
  go (depth count index offset : Nat) (type : Expr) (next : Nat) : MetaM (KernelCost × Nat) := do
    let name := if index == 0 then root else .num root (index - 1)
    if depth == 0 then
      let heavy := sums.size > offset + count && (Array.range count).any fun i =>
        sums[offset + i + 1]! - sums[offset + i]! ≥ 90 * 1024
      unless heavy do return (← checkSide name type, next)
    let some (_, lhs, rhs) := type.eq? | throwError "expected the definitions equation"
    let #[ctx, base, ds, start] := lhs.getAppArgs
      | throwError "expected the arguments of evaluateFunctionsInKernel"
    let half := splitAtWeight sums offset count (2 ^ (depth - 1))
    let (step, child) := if depth == 0 then
        (mkApp5 (mkConst ``evaluateFunctionsInKernel_of_pair) ctx base ds start rhs.appArg!, next)
      else
        (mkApp6 (mkConst ``evaluateFunctionsInKernel_split)
          ctx base ds start rhs.appArg! (mkRawNatLit half), 2 * index)
    let .forallE _ first rest _ ← inferType step | throwError "expected the first equation"
    let (left, next) ← match depth with
      | 0 => pure (← checkSide (.num root child) first, next + 1)
      | k + 1 => go k half (child + 1) offset first next
    let firstProof := mkConst (.num root child)
    let .forallE _ last _ _ := rest.instantiate1 firstProof | throwError "expected the second equation"
    let (right, next) ← match depth with
      | 0 => pure (← checkSide (.num root (child + 1)) last, next + 1)
      | k + 1 => go k (count - half) (child + 2) (offset + half) last next
    let proof := mkApp2 step firstProof (mkConst (.num root (child + 1)))
    let cost ← addTheorem name type proof doc
    return (⟨left.heartbeats + right.heartbeats + cost.heartbeats,
      left.milliseconds + right.milliseconds + cost.milliseconds⟩, next)

/-- Choose a balanced partition from the size of the shared quotation.
Only a literal list is partitioned. The indices are proposals checked by
the equations, so an incorrect quote cannot change the resulting theorem. -/
def checkDefinitionList (part : Name) (doc : String) (literal type : Expr) :
    MetaM KernelCost := do
  unless literal.isAppOfArity ``Evaluation.mk 5 do
    return ← checkDefinitionGroups part doc 0 0 type
  let some (_, fs) := literal.appArg!.listLit?
    | return ← checkDefinitionGroups part doc 0 0 type
  let weight ← literal.appArg!.numObjs
  -- Many small definitions also cost a reduction each, even when their
  -- quoted values share most of their nodes.
  let load := max (fs.length / 112) (weight / (192 * 1024))
  let depth := min (Nat.log2 fs.length) (Nat.log2 (1 + load))
  if depth == 0 && weight < 90 * 1024 then return ← checkDefinitionGroups part doc 0 fs.length type
  -- Count the C definition without the incoming and outgoing string
  -- tables. Those tables may share a large prefix across all functions.
  let mut sums := #[0]
  for f in fs do
    let body := f.getAppArgs[1]?.getD f
    sums := sums.push (sums.back! + 512 + (← body.numObjs))
  checkDefinitionGroups part doc depth fs.length type sums

/-- Check each grouped equation in the forms `phaseForms`, then
instantiate the assembly theorem. `equation` is the equation of the single
check, `evaluateInKernel cfg record = .ok name`. The equation of a stage is
named `parts ++ stage`. -/
def checkPhases (cfg record proposed : Expr) (name equation parts : Name)
    (doc : String) : MetaM (Nat × Nat) := do
  let literal := _root_.ShareCommon.shareCommon' (quoteEvaluationNames proposed)
  addDefinition name (mkConst ``Evaluation) literal doc
  let start ← IO.monoMsNow
  let mut heartbeats := 0
  let mut proof := mkAppN (mkConst ``evaluate_of_phases) <| #[cfg, record, mkConst name] ++
    phaseForms.map (mkConst ·.1) ++ phaseForms.map (mkConst ·.2)
  let mut goal ← inferType proof
  for phase in evaluationParts do
    let .forallE _ type rest _ := goal | throwError "missing evaluation stage {phase}"
    let some (_, lhs, _) := type.eq? | throwError "expected an equation at {phase}"
    let part := parts ++ phase
    let stageDoc := s!"The {phase} stage of `{name}`."
    let cost ← if phase == `definitions then
        checkDefinitionList part stageDoc literal type
      else addTheorem part type (← mkEqRefl lhs) stageDoc
    trace[CertiLean.kernel] "{part} in {cost.milliseconds} ms, {cost.heartbeats}k heartbeats"
    heartbeats := heartbeats + cost.heartbeats
    proof := mkApp proof (mkConst part)
    goal := rest.instantiate1 (mkConst part)
  let some (type, _, result) := goal.eq? | throwError "incomplete evaluation proof for {name}"
  let form := mkApp2 (mkConst ``evaluateInKernel) cfg record
  let cost ← addTheorem equation (mkApp3 (mkConst ``Eq [1]) type form result)
    (mkApp4 (mkConst ``evaluateInKernel_of) cfg record (mkConst name) proof)
    s!"The pipeline computed `{name}`."
  return (heartbeats + cost.heartbeats, (← IO.monoMsNow) - start)

end CertiLean.Tactic.Certify
