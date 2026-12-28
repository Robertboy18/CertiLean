/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Imported
public import CertiLean.Tactic.Certify.Publication.Assemble
public import CertiLean.Tactic.Certify.Publication.LocalReader
public import CertiLeanCertify.Generate

/-! # Attach the registered supplying file to an imported reader

Only an existing, newly generated graph proof can nominate a slot. Check
the supplying module against its build before linking its dependencies.
The extra claim is reported separately from the original reader.
-/

public meta section

namespace CertiLeanCertify.Supplier

open Lean Lean.Meta Lean.Elab Lean.Compiler.LCNF
open CertiLean.EndToEnd CertiLean.Tactic.Certify

/-- The graph and import selected by the reader's actual conclusion. -/
structure Request where
  reader : Name
  graph : Name
  key : Expr
  global : Name
  initializer : Name
  /-- A second proof of this same installation with noninterleaved operations. -/
  access : Bool
  /-- The complete reader including ordinary tables and scheduled persistent operations. -/
  scheduled : Bool

/-- The name of the additional proof beside the reader. -/
def Request.claim (q : Request) : Name := q.reader ++ `refines_supplied_graph

/-- Only a fresh, fully recognized reader of a registered import can
receive this supplementary proof. Never consume a copied certificate. -/
def request? (source before env : Environment) (copied : NameSet) (name : Name) :
    Option Request := do
  let ns := name ++ `certified
  let fresh (n : Name) := env.contains n && !before.contains n && !copied.contains n
  guard (fresh (ns ++ `record) && fresh (ns ++ `refines))
  guard (!env.contains (ns ++ `refines_supplied_graph))
  let some graph := [ns ++ `refines_defined_graph, ns ++ `refines_imported_graph,
    ns ++ `refines_graph].find? fresh | none
  let .thmInfo thm ← env.find? graph | none
  let tail := thm.type.getForallBody.consumeMData
  let owns := tail.isAppOfArity ``LiveRoot.Origin.Runs 10 ||
    tail.isAppOfArity ``LiveRoot.Origin.Ordered 19
  guard (owns || tail.isAppOfArity ``LiveRoot.Runs 9 || tail.isAppOfArity ``LiveRoot.Ordered 18)
  guard ((ImportScope.form? env thm.type).isSome)
  let key := tail.getArg! (if owns then 5 else 4)
  let global ← (key.getArg! 2).name?
  let initializer ← getInitFnNameFor? source global
  guard ((source.getModuleIdxFor? global).isSome &&
    getInitFnNameFor? env global == some initializer)
  let additional (installed check claimed : Name) (accept : Expr → Bool) :=
    fresh (ns ++ installed) && fresh (ns ++ check) && fresh (ns ++ `persistent.checkedFile) &&
    !env.contains (ns ++ claimed) && (env.find? (ns ++ installed)).any fun candidate =>
      let claim := candidate.type.getForallBody.consumeMData
      claim.isApp && claim.appFn! == tail.appFn! && accept claim &&
        (ImportScope.form? env candidate.type).isSome
  let access := additional `refines_persistent_graph `persistent.verified
    `refines_supplied_persistent_graph fun claim =>
      claim.appArg!.isAppOfArity ``AfterCells.graphs 8 &&
        (claim.appArg!.getArg! 4).isAppOf ``PersistentRef.prims
  let scheduled := additional `refines_scheduled_graph `persistent.scheduled
    `refines_supplied_scheduled_graph ImportScope.scheduled
  return ⟨ns, graph, key, global, initializer, access, scheduled⟩

/-- Check a fresh supplied file, in its own namespace and under the
existing linked-declaration bounds. A cut recording cannot be used. -/
private def establish (source : Environment) (q : Request) : DecisionM (Name × KernelCost) := do
  let ns := q.reader ++ `registered
  let phase := "registered initializer"
  let env ← getEnv
  for suffix in [`record, `input, `refines, `refines_built, `initializer_runs,
      `refines_initial_cells, `source_frontier, `supplier_units, `supplier_order, `supplier, `established] do
    if env.contains (ns ++ suffix) then reject phase "supplier name already in use"
  let recording ← inPhase phase <| withEnv source <|
    Imported.recordImportedSection #[q.initializer, q.global] (ClosureSection.direct q.initializer)
      Once.maxLinkedDeclarations Once.maxLinkedDeclarations (passesCustomized? <$> getEnv)
  if recording.isCut then reject phase "cut supplier recording"
  let (_, recorded) ← addRecorded recording (ns ++ `record)
  Registration.establish ns q.global q.initializer q.key recorded

/-- A previous reader in this invocation can share the checked file
only when the original key, including the emitted symbol, agrees. -/
private def previous? (env : Environment) (q : Request) (cache : NameMap Name) : Option Name := do
  let name ← cache.find? q.global
  let .thmInfo info ← env.find? name | none
  guard (info.type.isAppOfArity ``IOPublication.Supplier.Checked 2 && info.type.appArg! == q.key)
  return name

/-- Check agreement of the two compiled sections at the actual names
read from the initializer attribute and both C symbols. -/
private def sameModule (file input key : Expr) : MetaM Expr := do
  let mut proof := mkApp3 (mkConst ``IOPublication.Supplier.Matches.mk) file input key
  for _ in getStructureFields (← getEnv) ``IOPublication.Supplier.Matches do
    let .forallE _ type _ _ ← inferType proof | throwError "missing module check"
    let some (_, _, rhs) := type.eq? | throwError "missing module equation"
    proof := mkApp proof (← mkEqRefl rhs)
  return proof

/-- Keep all reader binders in their original order and reuse the
proof verbatim, including its runtime and callback argument. -/
private def compose (q : Request) (known graphName claimName : Name) : Term.TermElabM KernelCost := do
  let checked := (← getConstInfo known).type
  let file := checked.getArg! 0
  let graph := mkConst graphName
  let proof ← forallTelescope (← inferType graph) fun xs claim => do
    let theoremName := if claim.isAppOfArity ``LiveRoot.Runs 9 then
        ``IOPublication.Supplier.Checked.reader
      else if claim.isAppOfArity ``LiveRoot.Ordered 18 then ``IOPublication.Supplier.Checked.ordered
      else if claim.isAppOfArity ``LiveRoot.Origin.Runs 10 then ``IOPublication.Supplier.Checked.defined
      else ``IOPublication.Supplier.Checked.definedAfter
    let own := claim.isAppOf ``LiveRoot.Origin.Runs || claim.isAppOf ``LiveRoot.Origin.Ordered
    let args := claim.getAppArgs
    let fields := if own then args.extract 1 args.size else args
    let start := mkAppN (mkConst theoremName) (#[file] ++ fields ++ #[mkConst known])
    let start ← if own then do pure (mkApp start (← sameModule file fields[1]! q.key))
      else pure start
    mkLambdaFVars xs (mkApp start (mkAppN graph xs))
  let type ← inferType proof
  let cost ← addTheorem claimName type proof
    "The linked reader at the checked supplier's result. Errors return before the slot store."
  unless (ImportScope.form? (← getEnv) type).isSome do
    throwError "unrecognized supplied reader"
  return cost

/-- Check a supplementary claim and audit it before exposing it to the
reporter. Count the cost of a shared supplier only on its first use. -/
def attach (source : Environment) (q : Request) (cache : NameMap Name) (result : Certified) :
    DecisionM (Certified × Name) := do
  let mark ← Mark.now
  let before ← getEnv
  let (known, spent) ← match previous? before q cache with
    | some proof => pure (proof, {})
    | none => establish source q
  let extra ← inPhase "supplied reader" (compose q known q.graph q.claim)
  let access ← if q.access then
      inPhase "supplied persistent reader" (compose q known (q.reader ++ `refines_persistent_graph)
        (q.reader ++ `refines_supplied_persistent_graph))
    else pure ({} : KernelCost)
  let scheduled ← if q.scheduled then
      inPhase "supplied scheduled reader" (compose q known (q.reader ++ `refines_scheduled_graph)
        (q.reader ++ `refines_supplied_scheduled_graph))
    else pure ({} : KernelCost)
  let proofs := (addedTheorems before (← getEnv)).toList
  let used ← auditedAxioms proofs
  let cost : KernelCost :=
    ⟨spent.heartbeats + extra.heartbeats + access.heartbeats + scheduled.heartbeats,
      spent.milliseconds + extra.milliseconds + access.milliseconds + scheduled.milliseconds⟩
  let step ← StepCost.since mark "suppliedGraph" proofs cost
  return ({ result with
    axioms := result.axioms ++ used.filter (!result.axioms.contains ·)
    kernelHeartbeats := result.kernelHeartbeats.push ("suppliedGraph", cost.heartbeats)
    costs := result.costs.push step }, known)

end CertiLeanCertify.Supplier
