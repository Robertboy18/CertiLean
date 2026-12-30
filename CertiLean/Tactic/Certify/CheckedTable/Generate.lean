/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Tactic.Certify.CheckedTable.Header
public meta import CertiLean.Tactic.Certify.CheckedTable.Witness
public import CertiLean.Tactic.Certify.CheckedTable.Check

/-!
# Generating checked modules

The body witnesses are hints for reducing the checker. Every equality in
the resulting proof is checked against the same recorded program. Calls are
resolved by name in the file's actual target list.
-/

public meta section

namespace CertiLean.Tactic.Certify.TableRoute

open Lean Elab Meta Compiler.LCNF
open Lean.Elab.Term (TermElabM)
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EndToEnd

/-- All the data shared by the entry, layout and body certificates. -/
structure Prepared where
  first : Expr
  file : Expr
  targets : HeaderTargets
  members : Array Module.Member
  witnesses : Array Expr
  opType : Expr
  /-- Extra memory facts read by this operation, including its initialized objects. -/
  adjust : RouteConfig → RouteConfig
  /-- Replay the source once, including any checks on its result. -/
  replayOrdered : Name := ``CertiLean.EndToEnd.OrderedRuns.replay

/-- Attach the same checked wrapper equality as the ordinary counted route
when the actual member bodies use the tag primitive. -/
private def tagProof (input : Expr) (enabled : Bool) : MetaM Expr := do
  let condition := mkApp (mkConst ``CheckedTable.TagWrapper) input
  let lifted := mkApp (mkConst ``PLift [.zero]) condition
  unless enabled do return mkApp (mkConst ``Option.none [.zero]) lifted
  let some wrapper ← unfoldDefinition? condition | throwError "cannot unfold the tag wrapper"
  let some (_, lhs, rhs) := wrapper.eq? | throwError "expected the object-tag wrapper equality"
  let proof ← Body.kernelProveEq lhs rhs
  return mkApp2 (mkConst ``Option.some [.zero]) lifted
    (mkApp2 (mkConst ``PLift.up [.zero]) condition proof)

/-- The checked external table can be the only table called by the
selected bodies. Its containing file still declares ordinary array
operations. Reads need the array layout. Allocation and updates also
need the release and write rules. -/
private def needsForArrays (keys : List TableKey) (need : RouteConfig) : RouteConfig :=
  if keys.isEmpty then need else
    let reads := { need with arrays := true }
    if keys.all (·.supported reads []) then reads else
      { reads with drops := true, writes := true }

/-- Build entry checks only once. Keep each member in the order of its
declaration, so an internal tail call uses its verified target position. -/
def prepare (hooks : Module.Hooks) (ctx : Module.Context) (ns : Name)
    (recording : Recording) (input : Expr) (opType : Expr) (op? : Name → Option Expr)
    (adjust : RouteConfig → RouteConfig) (internal : Bool) : TermElabM Prepared := do
  let (members, facts) ← CountedRoute.prepareEntries hooks ctx ns input
  CountedRoute.addEntryGroups hooks (ns ++ `entries) facts 32
  let inputs ← mkListLit (mkConst ``Closing.Input) (members.toList.map (·.input))
  let decls := CountedRoute.declarationsOf ctx.evaluation ctx.members
  let small := CountedRoute.takesDefaults decls
  let targets ← headerTargets hooks ctx ns recording input members inputs small internal
  let plan := targets.selected.plan
  let present := CountedRoute.tableFunctions ctx.evaluation
  let arrayKeys := present.filter (·.table == .array)
  let adjust := fun need => needsForArrays arrayKeys (adjust need)
  let need := adjust (CountedRoute.needsOf ctx.evaluation plan.bodies)
  let flags := CountedRoute.needsExpr need
  -- A declaration elsewhere in the compilation unit may require extra
  -- runtime support. Exclude its family only if no selected body calls
  -- any member. Every checked body still validates these exclusions.
  let excluded := if present.all (·.supported need []) then [] else
      CountedRoute.excludedFamilies ctx.evaluation need plan.bodies
  -- Try the smaller checks first. Only the last one needs heap validity at
  -- a constructor branch. The kernel checks the chosen policy on the file.
  let fields := mkApp (mkConst ``CertiLean.Runtime.DeleteReads.fields) ∘ toExpr (α := Bool)
  let fieldReads := if CertiLean.Runtime.declsInPlace decls then fields false
    else if CertiLean.Runtime.declsInPlaceWith true decls then fields true
    else mkConst ``CertiLean.Runtime.DeleteReads.tags
  let args := #[input, inputs, plan.globalsE, targets.functionsE, targets.moduleE,
    flags, toExpr small, fieldReads, ← mkListLit (mkConst ``Name) (excluded.map toExpr),
    ← mkListLit (mkApp (mkConst ``Decl) (mkConst ``Purity.impure)) [],
    ← tagProof input (CountedRoute.callsObjectTag plan.bodies)]
  let file := mkAppN (mkConst ``CheckedTable.File.mk) args
  let key := ns ++ `checkedFile
  hooks.addDefinition key (mkApp (mkConst ``CheckedTable.File) input) file
    "The declarations, stored values and call targets of the checked program."
  let target? (name : Name) := targets.table.targetNames.findIdx? (· == some name)
  let witnesses ← decls.mapM fun d => do
    bodyWitness opType op? targets.selected.reads target? d
  return ⟨input, mkConst key, targets, members, witnesses.toArray, opType, adjust, ``CertiLean.EndToEnd.OrderedRuns.replay⟩

/-- Supply the recorded member at each existential and let the kernel
check the expected lookup and the complete witness by reduction. -/
def discharge (goal : Expr) (hints : List Expr) : MetaM Expr := do
  match hints with
  | [] => Calls.reflProof goal
  | hint :: rest =>
    let .app (.app (.const ``Exists levels) ty) p := goal
      | throwError "expected an existential proof of a checked body"
    let mut sub := p.beta #[hint]
    let mut facts := #[]
    while let some (eq, next) := sub.and? do
      facts := facts.push (eq, next)
      sub := next
    let mut proof ← discharge sub rest
    for (eq, next) in facts.reverse do
      proof := mkApp4 (mkConst ``And.intro) eq next (← Calls.reflProof eq) proof
    return mkApp4 (mkConst ``Exists.intro levels) ty p hint proof

/-- The ordinary body predicate for this linked file. -/
def Prepared.bodyTarget (p : Prepared) (table bindings value apply runtime ghost layers : Expr) :
    Expr :=
  mkAppN (mkConst ``CheckedTable.File.Bodies)
    #[p.first, p.opType, runtime, ghost, p.file, table, bindings, value, apply,
      RunCheck.trueRefl, layers]

/-- Collect the exact predicate and member proofs for a body checker
over this file. The witnesses do not choose the arguments or a branch
of an execution. -/
def Prepared.bodyProofsAt (p : Prepared) (target runtime : Expr) :
    MetaM (Expr × List (Expr × Expr)) := do
  let predicate ← Module.memPredicate (← whnf target)
  let program := mkApp (mkConst ``Closing.Input.program) p.first
  let same ← mkEqRefl (mkApp (mkConst ``CheckedProgram.input) program)
  let mut checked := []
  for m in p.members, wit in p.witnesses do
    let memberProgram := mkApp (mkConst ``Closing.Input.program) m.input
    let common := mkApp3 (mkConst ``Closing.Input.SameInput.mk) program memberProgram same
    let callee := mkAppN (mkConst ``Closing.Input.RouteCalleeReady.callee)
      #[m.input, m.ready, program, runtime, common]
    let proof ← discharge (predicate.beta #[m.input]) [callee, wit]
    checked := (m.input, proof) :: checked
  return (predicate, checked.reverse)

/-- Check all bodies as a single expression when the caller needs a local proof. -/
def Prepared.bodies (p : Prepared) (table bindings value apply runtime ghost layers : Expr) :
    MetaM Expr := do
  let target := p.bodyTarget table bindings value apply runtime ghost layers
  let (predicate, facts) ← p.bodyProofsAt target runtime
  Module.forallMem (mkConst ``Closing.Input) predicate facts

/-- Supply the exact declaration-membership proofs and validate the
layout against every operation of the additional table. -/
def Prepared.layout (p : Prepared) (table value ops all outside typed : Expr) : MetaM Expr := do
  let proof := mkAppN (mkConst ``CheckedTable.File.layout_of_check)
    #[p.first, p.file, value, p.opType, table, ops, all, outside, RunCheck.trueRefl, typed]
  let type ← inferType proof
  let .forallE _ premise _ _ := type | throwError "expected the entry facts of the file"
  let predicate ← Module.memPredicate premise
  let proofs ← p.members.toList.mapM fun m => do
    let recorded := mkApp (mkConst ``Closing.Input.declaration_mem) m.input
    return (m.input, ← mkAppM ``And.intro #[m.ready, recorded])
  return mkApp proof (← Module.forallMem (mkConst ``Closing.Input) predicate proofs)

end CertiLean.Tactic.Certify.TableRoute
