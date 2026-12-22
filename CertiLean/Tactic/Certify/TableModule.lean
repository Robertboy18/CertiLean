/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.ArrayModule
import CertiLean.Tactic.Certify.ScalarIndex
import CertiLean.Tactic.Certify.JoinContract
import CertiLean.Tactic.Certify.TableRoute

/-!
# Certifying functions that call local helpers with external contracts

Check the reachable declarations together. A helper can use a scalar array
or number operation even if the exported wrapper calls only the helper.
This route handles the straight-line fragment with the linked header rows.
-/

namespace CertiLean.Tactic.Certify.TableModule

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.Source.Model (RuntimeTable ScalarKind)

/-- Select one table covering the module. An ordinary byte read can also be
checked with a write, but on its own it needs no writable buffer. -/
def candidate (bodies : List (Code .impure)) : Option RuntimeTable := do
  let calls := (bodies.flatMap Module.codeCalls).filterMap Body.ExternTable.ofName?
  let .runtime kind ← Body.ExternTable.cover? calls | none
  guard (bodies.all (ScalarLine.check (kind == .bytes || kind == .floats) [] []))
  return kind

/-- The numeric headers are needed only for readers that actually call one of them. -/
private def indexCalls (kind : RuntimeTable) (bodies : List (Code .impure)) : List Name :=
  if kind != .bytes && kind != .floats then [] else
    (bodies.flatMap Module.codeCalls).filter fun name =>
      (Contract.NatComparison.ofSource? name).isSome ||
      (Source.externNames.contains name &&
        let target := Source.canonical name
        NatArithClight.Kind.all.any fun op =>
          op != .mod && target == (Tactic.Header.NatArithRun.kindOp op).source)

/-- Choose the projection header before generating the program. This also
covers a single declaration that deconstructs a record before an external read. -/
def headerCandidate (compiled : Option (Except Evaluation.Error Evaluation)) (f : Name) : Bool :=
  match compiled with
  | some (.ok evaluation) => Id.run do
    let some i := evaluation.definitions.findIdx? (·.declaration.name == f) | return false
    let some indices := Module.members? evaluation i true | return false
    let bodies := ArrayModule.bodies evaluation indices
    let some kind := candidate bodies | return false
    return bodies.any Module.projects || !(indexCalls kind bodies).isEmpty ||
      !(bodies.all (ContractLine.check [] []))
  | _ => false

/-- Quote the selected table directly so its indices reduce in the kernel. -/
private def quoteTable : RuntimeTable → Expr
  | .bytes => mkConst ``RuntimeTable.bytes
  | .writes => mkConst ``RuntimeTable.writes
  | .floats => mkConst ``RuntimeTable.floats
  | .numbers => mkConst ``RuntimeTable.numbers
  | .ip => mkConst ``RuntimeTable.ip

/-- Use a type hint for equality by reduction, to avoid rechecking a large term
in the elaborator. Every use is checked by the kernel. -/
private def checked (test : Expr) : MetaM Expr := do
  let yes := mkConst ``Bool.true
  mkExpectedTypeHint (← mkEqRefl yes) (← mkEq test yes)

/-- The proof terms and extra call targets for computing or checking array indices. -/
private structure IndexCalls where
  layout : Expr
  selection : Expr
  checked : Expr
  compares : List Calls.ContractNode
  arithmetic : List Calls.NatArithNode

/-- Reuse the contract route's checked slices and lists of aliases. -/
private def indexCalls? (kind : RuntimeTable) (context : Module.Context)
    (input program nodup : Expr) : MetaM (Option IndexCalls) := do
  let bodies := ArrayModule.bodies context.evaluation context.members
  let names := indexCalls kind bodies
  if names.isEmpty && bodies.all (ContractLine.check [] []) then return none
  let (arithmetic, compares) ← JoinShaped.calleeNodes context.evaluation input nodup names
  let (chosen, ids, slices) ← Calls.contractSelection compares program nodup true
  let (ops, proofs) ← Calls.natArithSelection input arithmetic
  let noMod ← mkDecideProof (mkNot (← mkAppM ``Membership.mem
    #[ops, mkConst ``NatArithClight.Kind.mod]))
  let selection := mkApp3 (mkConst ``ScalarTable.Selection.mk) chosen ids ops
  let checked := mkAppN (mkConst ``ScalarTable.Selection.Checked.mk)
    #[selection, program, slices, noMod, proofs]
  let layout := mkConst (if kind == .bytes then ``ScalarKind.byte else ``ScalarKind.float)
  return some { layout, selection, checked, compares, arithmetic }

/-- Validate the body for an arbitrary ghost. The list of targets is shared
between the members, with the header targets following the local functions. -/
private def checkMember (hooks : Module.Hooks) (member : Module.Member)
    (route : Verdict.TableRoute) (kind : Expr) (inline : Bool) (index : Option IndexCalls)
    (ghost nodup globals functions decls prims : Expr)
    (targets : Expr → List Expr) (names : Array (Option Name)) : TermElabM (Expr × Nat) := do
  let program := mkApp (mkConst ``Closing.Input.program) member.input
  let cert := mkApp (mkConst ``Closing.Input.programCertificate) member.input
  let runtime := match index with
    | none => mkApp4 (mkConst ``EndToEnd.runtimeFor) kind (toExpr inline) program ghost
    | some ix => mkApp3 (mkConst ``ScalarTable.withIndex) ix.layout program ghost
  let ids := mkApp (mkConst ``EndToEnd.tableIds) (toExpr inline)
  let callee ← Module.generatedCalleeE true member.input member.ready program runtime
  let profile ← if inline then do
      let enabled ← checked (mkApp (mkConst ``Closing.Input.inlineClosure) member.input)
      let (create, tag) := match index with
        | none => (``BodyProfile.headerTable, kind)
        | some ix => (``ScalarTable.profile, ix.layout)
      pure (mkAppN (mkConst create) #[tag, member.input, enabled, globals, ghost, nodup])
    else
      Module.profileAtInput member.input (mkApp4 (mkConst route.profile) program globals ghost nodup)
  let calls := mkApp3 (mkConst ``BodyModule.ofTargets) program functions
    (← mkListLit (mkApp2 (mkConst ``CallTarget) program functions) (targets program))
  let code := mkApp (mkConst ``Closing.Input.code) member.input
  let search : Body.SearchContext :=
    { profile, module := calls, P := decls, callee, targetNames := names, checkNodes := true }
  let (witness, holes) ← (Body.search search code).run #[]
  unless holes.isEmpty do
    throwError "unresolved call in {member.name} with {route.calls}"
  let valid ← mkAppM ``BodyModule.validate
    #[profile, calls, decls, callee, ← Body.witnessExpr witness, code]
  let type ← mkAppM ``CalleeBodyReady #[cert, program, runtime, ids, decls, prims, functions, callee, code]
  let goal ← mkFreshExprMVar type
  Body.applyWith goal.mvarId! ``BodyModule.validate_sound #[← checked valid]
  let proof ← instantiateMVars goal
  let cost ← hooks.addTheorem member.bodyReady (← mkForallFVars #[ghost] type)
    (← mkLambdaFVars #[ghost] proof)
    s!"The body of `{member.name}` checks with {route.calls} and its local callees at every ghost."
  let ready := mkAppN (mkConst ``Closing.Input.LineCalleeReady.readyCallee)
    #[member.input, member.ready, program, runtime, ids, decls, prims, functions,
      Module.lookupOf member, mkApp (mkConst member.bodyReady) ghost]
  return (mkApp2 (mkConst ``Nonempty.intro [1]) (← inferType ready) ready, cost)

/-- The module proof uses one validator application per member and checked
lookups for every external the unit defines. -/
def certify (hooks : Module.Hooks) (context : Module.Context) (kind : RuntimeTable)
    (inline : Bool) :
    TermElabM (Array (Name × Nat)) := do
  let route := Verdict.TableRoute.of (.runtime kind)
  let ns := certileanNamespace (← getEnv) context.f
  let first : Module.Member :=
    ⟨context.f, mkConst (ns ++ `input), mkConst (ns ++ `ready), ns ++ `body_ready⟩
  let (rest, costs) ← Module.addMembers hooks context inline
  let members := #[first] ++ rest
  let inputs := members.toList.map (·.input)
  let inputType := mkConst ``Closing.Input
  let list ← mkListLit inputType inputs
  let declarations ← mkAppM ``List.map #[mkConst ``Closing.Input.declaration, list]
  let globals := mkApp (mkConst ``GlobalInfo.ofDecls) declarations
  let prims := mkApp2 (mkConst ``CertiLean.Runtime.Primitives.withPartialApply)
    (mkConst ``Source.Model.prims) globals
  let (links, linked) := context.links?.getD
    (mkApp (mkConst ``List.nil [0]) Calls.linkType, Calls.externLinksNil)
  let cert := mkApp (mkConst ``Closing.Input.programCertificate) first.input
  let nodup ← mkAppM ``EmitC.Program.Certificate.definitionNamesNodup #[cert]
  let program := mkConst (ns ++ `program)
  let index ← if inline then indexCalls? kind context first.input program nodup else pure none
  let functions := match index with
    | none => mkApp2 (mkConst ``Closing.moduleLinkedFunctions) list links
    | some ix => mkApp3 (mkConst ``ScalarTable.functions) ix.selection list links
  let localTargets ← Module.memberTargets members functions nodup
  let targets := fun p => localTargets p ++ context.headerTargets p functions nodup ++
    match index with
    | none => []
    | some ix => ix.compares.flatMap (·.targets p functions nodup) ++
        ix.arithmetic.flatMap (·.targets p functions nodup)
  let more : List Name := match index with
    | none => []
    | some ix => ix.compares.flatMap Calls.ContractNode.names ++
        ix.arithmetic.flatMap (Calls.natArithNames ∘ Calls.NatArithNode.kind)
  let names := members.map (some ·.name) ++ context.headerNames ++ more.toArray.map some
  let checks ← route.check context.evaluation first.input program nodup
  let ready ← Module.forallMem inputType (mkConst ``Closing.Input.LineCalleeReady)
    (members.toList.map fun m => (m.input, m.ready))
  let kindE := quoteTable kind
  let premise := match index with
    | none => mkAppN (mkConst ``Closing.runtimeModuleRefines)
        #[kindE, toExpr inline, first.input, list, links, nodup, checks, ready, linked]
    | some ix => mkAppN (mkConst ``ScalarTable.indexedRefines)
        #[ix.layout, ix.selection, first.input, list, links, nodup, checks, ix.checked, ready, linked]
  let (proofs, bodyCosts) ← withLocalDeclD `ghost (mkConst ``MpzGhost) fun ghost => do
    let .forallE _ (.forallE _ _ body _) _ _ ← inferType premise |
      throwError "missing body premise for {context.f}"
    let motive ← Module.memPredicate (body.instantiate1 ghost)
    let results ← members.mapM fun member =>
      checkMember hooks member route kindE inline index ghost nodup globals functions declarations prims targets names
    let proofs ← Module.forallMem inputType motive (inputs.zip (results.toList.map Prod.fst))
    return (← mkLambdaFVars #[ghost] proofs, members.zipWith (fun m r => (m.bodyReady, r.2)) results)
  let validated ← checked (mkApp4 (mkConst ``Closing.tableChecks) kindE (toExpr index.isSome) list functions)
  let proof := mkApp4 premise proofs validated (← Module.memAt inputType inputs 0) (Module.lookupOf first)
  let name := ns ++ `refines
  let head := match index with
    | none => mkApp2 (mkConst ``EndToEnd.RuntimeModuleRefines) kindE (toExpr inline)
    | some ix => mkApp (mkConst ``ScalarTable.IndexedRefines) ix.layout
  let claim := mkAppN head #[program, declarations, mkConst (ns ++ `function),
    mkConst (ns ++ `declaration), mkConst (ns ++ `code)]
  let (claim, proof) ← route.borrowed context.evaluation program declarations
    (mkConst (ns ++ `function)) (mkConst (ns ++ `declaration)) (mkConst (ns ++ `code))
    (mkApp (mkConst ``EndToEnd.tableIds) (toExpr inline)) claim proof
  let cost ← hooks.addTheorem name claim proof
    s!"The function `{context.f}` refines its impure body and local callees with {route.calls}, \
      under {route.tie}."
  return (costs ++ bodyCosts).push (name, cost)

end CertiLean.Tactic.Certify.TableModule
