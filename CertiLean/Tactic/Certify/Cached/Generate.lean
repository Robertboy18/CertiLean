/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Evaluation.Cached.LeanData
public import CertiLean.Tactic.Certify.Cached.WithoutStatics
public import CertiLean.Tactic.Certify.Cached.Startup
public import CertiLean.Tactic.Certify.GroundReader
public import CertiLean.Tactic.Certify.Initializer
public import CertiLean.Tactic.Certify.ObjectIndexRoute
public import CertiLean.Tactic.Certify.Route.Claim

/-! # Source correctness of checked warm once getters -/

public meta section

namespace CertiLean.Tactic.Certify.CachedRoute

open Lean Meta Elab Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EndToEnd CertiLean.EndToEnd.Cached
open CertiLean.EmitC

/-- Supply the least runtime of the linked initializer theorem. Keep all
foreign answers universally quantified when the route has those tables. -/
private def atReplay {α : Type} (ns : Name) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let initial := mkConst (ns ++ `refines_initial_cells)
  let ty ← inferType initial
  let n := if ty.isForall && ty.bindingDomain!.isConstOf ``Source.Model.ForeignAnswers then 1 else 0
  forallBoundedTelescope ty (some n) fun params remaining => do
    let .forallE _ _ (.forallE _ scope _ _) _ := remaining
      | throwError "expected a linked initializer certificate"
    let (``RouteRuntime, #[program, _, externs, asked]) := scope.getAppFnArgs
      | throwError "expected the runtime of a checked route"
    let args := #[asked, externs, program]
    let proof := mkApp2 (mkAppN initial params)
      (mkAppN (mkConst ``headerRouteBaseAt) args) (mkAppN (mkConst ``RouteRuntime.least) args)
    k params proof

/-- Read the layout of the initializer theorem and build the corresponding
link proof. For direct constants the replay order is constants followed by cells. -/
private def replayParts (input read ran fuel : Expr) : MetaM (Expr × (Expr → Expr)) := do
  let claim ← inferType ran
  -- The counted statement specializes the continuation of the same
  -- initializer run. Unfold just that wrapper, leaving replay data shared.
  let claim ← if claim.isAppOf ``CountedEvaluatedCellRuns then
      pure ((← unfoldDefinition? claim (ignoreTransparency := true)).getD claim)
    else pure claim
  match claim.getAppFnArgs with
  | (``EvaluatedCellRuns, #[base, program, ids, decls, strings, members, _, units, inits,
      own, pointers, _, after]) =>
    let data := mkApp2 (mkConst ``Replay.withoutStatics) units fuel
    return (data, fun _ => mkAppN (mkConst ``Linked.withoutStatics) #[input, base,
      program, ids, decls, strings, members, inits, own, pointers, after, units, fuel, read, ran])
  | (``EvaluatedConstantRuns, #[base, program, ids, decls, strings, members, _, constants,
      cells, inits, own, pointers, _, after]) =>
    let units ← mkAppM ``List.append #[constants, cells]
    let data := mkApp2 (mkConst ``Replay.withoutStatics) units fuel
    return (data, fun _ => mkAppN (mkConst ``Linked.assigned) #[input, base, program,
      ids, decls, strings, members, inits, own, pointers, after, constants, cells, fuel, read, ran])
  | (``EvaluatedStaticRuns, #[base, program, items, ids, plan, names, members, cells,
      inits, own, pointers, _, after]) =>
    let data := mkApp5 (mkConst ``Replay.mk) plan items names cells fuel
    return (data, fun p => mkAppN (mkConst ``Linked.cells) #[input, p, read, base, program,
      ids, members, inits, own, pointers, after, ran])
  | (``EvaluatedStaticConstantRuns, #[base, program, ids, items, plan, names, members,
      constants, cells, inits, own, pointers, _, after]) =>
    let ordered ← mkAppM ``List.append #[constants, cells]
    let data := mkApp5 (mkConst ``Replay.mk) plan items names ordered fuel
    let order ← mkEqRefl ordered
    return (data, fun p => mkAppN (mkConst ``Linked.constants) #[input, p, read, base,
      program, ids, members, constants, cells, inits, own, pointers, after, ran, order])
  | (``EvaluatedOrderedRuns, #[base, program, ids, items, plan, names, members, units,
      order, inits, own, pointers, _, after]) =>
    let data := mkApp5 (mkConst ``Replay.mk) plan items names units fuel
    return (data, fun p => mkAppN (mkConst ``Linked.ordered) #[input, p, read, base,
      program, ids, members, order, inits, own, pointers, after, ran])
  | _ => throwError "expected the checked replay of installed statics and once cells"

/-- Reuse the checker's replay fuel. Successful decoding supplies a kernel
equation with the named Lean definition as its right hand side. -/
def add (spec : Name) (functions : Resolve.FunctionTable) (code : Code .impure)
    (decode : Expr) : TermElabM KernelCost := do
  let ns := spec ++ `certified
  let read ← addRead ns functions code
  let input := mkConst (ns ++ `input)
  let value := mkConst spec
  let sourceType ← inferType value
  let fuel := mkRawNatLit 512
  let replayName := ns ++ `cached_replay
  let key := ns ++ `cached_readback
  let body ← getter ns read
  atReplay ns fun params ran => do
    let (raw, link) ← replayParts input read ran fuel
    let replay ← mkLambdaFVars params raw
    addDefinition replayName (← inferType replay) replay
      "The static plan, items, names and ordered initializer units of the checked replay."
    let apply (claim : Name) := mkAppN (mkConst claim) params
    let p := apply replayName
    let head := mkConst ``Readback.of_replay
    let mut args := #[input, sourceType, p, read, decode, value, link p, mkConst (ns ++ `refines)]
    for _ in [:3] do
      args := args.push (← Place.evaluatedE (← Once.nextBinder head args))
    let source ← mkLambdaFVars params (mkAppN head args)
    let first ← addTheorem key (← inferType source) source
      s!"The ordered replay decodes to `{spec}`. Its graph can be placed and published from \
        the actual global image. This placement is independent of the C initializer executions."
    let warmKey := ns ++ `total_warm
    let warm ← mkLambdaFVars params (← mkAppM ``Readback.warm #[apply key, body])
    let next ← addTheorem warmKey (← inferType warm) warm
      s!"In every runtime, a call from any warm cell holding the checked replayed graph returns \
        a word decoding to `{spec}` in the final memory. `{key}` supplies an inhabited domain."
    let proof ← mkLambdaFVars params (← mkAppM ``WarmTotal.constructed #[apply warmKey])
    let last ← addTheorem (ns ++ `total) (← inferType proof) proof
      s!"Every runtime and call continuation after placement of the source graph and \
        publication from the initial globals. The result decodes to `{spec}`. Cold execution \
        of the generated initializers is separate."
    return ⟨first.heartbeats + next.heartbeats + last.heartbeats,
      first.milliseconds + next.milliseconds + last.milliseconds⟩

/-- Additional initializer proofs are optional. If any check stops, leave
the earlier source claims and the selected record exactly as they were. -/
private def initialized (spec : Name) (recording : Recording)
    (functions : Resolve.FunctionTable) (code : Code .impure) (result : Certified) :
    TermElabM Certified :=
  attemptOr (do
    let mark ← Mark.now
    let costs ← IO.mkRef ({} : KernelCost)
    let checked ← IO.mkRef ([] : List Name)
    let hooks : Module.Hooks := {
      addDefinition := fun n t v d => addDefinition n t v d
      addTheorem := fun n t v d => do
        let step ← addTheorem n t v d
        checked.modify (n :: ·)
        costs.modify fun c => ⟨c.heartbeats + step.heartbeats, c.milliseconds + step.milliseconds⟩
        return step.heartbeats }
    startup hooks spec recording functions code
    let names ← checked.get
    let used ← match ← (auditedAxioms names).run with
      | .ok used => pure used
      | .error why => throwError "{why.summary}"
    let kernel ← costs.get
    let step ← StepCost.since mark "cachedInitialization" names kernel
    return { result with
      axioms := result.axioms ++ used.filter (!result.axioms.contains ·)
      kernelHeartbeats := result.kernelHeartbeats.push ("total_after_cells", kernel.heartbeats)
      costs := result.costs.push step })
    fun error => do
      claimFails (spec ++ `certified.total_after_cells) error
      return result

/-- Select a nullary getter with an existing source initializer replay. Each
reported representation uses the corresponding full decoder. -/
def total (spec root : Name) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  let ns := spec ++ `certified
  -- Leave an open publication search to the linked retry. Its stronger
  -- certificate must be selected before adding a claim about the Lean definition.
  if result.publicationHelper?.isSome || !result.publicationImports.isEmpty then return result
  let env ← getEnv
  if env.contains (ns ++ `total_warm) then return result
  unless env.contains (ns ++ `refines_initial_cells) && env.contains (ns ++ `refines) do
    return result
  let some info := env.find? spec | return result
  let some d := recording.internalized.declarations.find? (·.name == root) | return result
  unless d.params.isEmpty do return result
  let .code code := d.value | return result
  let some decoder ← objectDecoder? info | return result
  let output := if info.type.isConstOf ``Lean.Syntax then TotalRepresentation.cachedSyntax
    else if info.type.isConstOf ``Lean.ParserDescr then .cachedParser
    else .cachedData
  let .ok functions := Resolve.resolveFunctionTable recording.emitEnvironment
      recording.internalized.declarations recording.otherModuleDeclarations | return result
  let result ← withObjectTotal spec result "cachedTotal" { runtime := .every, inputs := [], output }
    (add spec functions code decoder)
  if result.total?.isNone then return result
  liftM <| initialized spec recording functions code result

end CertiLean.Tactic.Certify.CachedRoute
