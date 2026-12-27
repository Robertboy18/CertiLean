/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Counted.Member
public import CertiLean.Tactic.Certify.Wrapper

/-!
# Counted members of a body with field reads

A body with field reads whose calls are tail calls of one member, a counted body with self tail
calls (`Shaped.countedCandidate?`), is certified at `counted = true`: from the scalar heap
relation and the counts at headroom `0` (`ScalarCallReady true`). `route?` adds, for the member
`g` of the module of `f`, under `f.certified.callee.g`: its input and readiness
(`Module.addMembers`), its function, declaration and body, and the theorems of the counted route
with self tail calls (`Shaped.tailCandidate?`), the last `f.certified.callee.g.refines`, a
`CountedShapedCallRefines`. Its claim of a member is `CountedShapedCallRefines.memberCallRefines`
at every claim context. The calls of members of `f` are `Closing.Input.memberCallsOf` at the
module of the members, `counted = true`, with the signature of their shape contexts and the empty
claim context of each (`Wrapper.memberSignature`).

The closing theorem `Closing.Input.scalarShapedCallRefinesWith_of_memberCalls` holds for every body
and module of these forms; the route instantiates it at the body at hand. `route?` returns `none`
when the module is not of this form.
-/

public meta section

namespace CertiLean.Tactic.Certify.CountedMembers

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.EmitC
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap (ClaimContext ObjectShape ShapeContext)

/-- The claim context that claims nothing. -/
def emptyClaims : Expr :=
  let pathType := mkApp2 (mkConst ``Prod [0, 0]) (mkApp (mkConst ``List [0]) (mkConst ``Nat))
    (mkConst ``ObjectShape)
  .lam `_ (mkConst ``FVarId) (mkApp (mkConst ``List.nil [0]) pathType) .default

/-- The proof of `∃ body, input.declaration.value = .code body ∧ q body` for the predicate `p` of
the premise `memberRefines` of `Closing.Input.memberCallsOf` at the input `input`, from the claim
`refines` of a counted member: `CountedShapedCallRefines.memberCallRefines` at the claim context
of `q` (`Wrapper.codeClaim`). -/
def countedClaim (p input refines : Expr) : MetaM Expr := do
  let unexpected := m!"counted members: unexpected premise of the claims of the members"
  let .app (.app (.const ``Exists _) _) predicate := (mkApp p input).headBeta
    | throwError unexpected
  let .app (.app (.const ``And []) _) claimType :=
      (mkApp predicate (mkApp (mkConst ``Closing.Input.code) input)).headBeta
    | throwError unexpected
  let some claimsE := claimType.getAppArgs[7]? | throwError unexpected
  Wrapper.codeClaim p input (← mkAppOptM ``CountedShapedCallRefines.memberCallRefines
    #[none, none, none, none, none, some claimsE, none, none, none, some refines])

/-- The calls of members for the body of `f` with the input `inputE` whose one member after `f`
(`module.members`) is a counted body (`Shaped.countedCandidate?`), as a member route
(`Shaped.MemberRoute`) at `counted = true`, with the theorems that certify the member; `none` when
the module has another member count, or the member is not a candidate of `Shaped.tailCandidate?`
with the tree shape or the counted route does not take it. -/
def route? (hooks : Module.Hooks) (module : Module.Context) (inputE : Expr) :
    TermElabM (Option Shaped.MemberRoute) := do
  let f := module.f
  let ns := certileanNamespace (← getEnv) f
  -- A counted claim is a member claim of the module of its own declaration alone
  -- (`CountedShapedCallRefines.memberCallRefines`).
  unless module.members.length == 2 do return none
  let (members, memberCosts) ← Module.addMembers hooks module true
  let mut theorems := memberCosts
  let mut contexts : Array (Name × Expr × Expr) := #[]
  for member in members do
    let calleeNs := ns ++ `callee ++ member.name
    for (suffix, projection, text) in [(`function, ``Closing.Input.function, "Clight function"),
        (`declaration, ``Closing.Input.declaration, "impure LCNF declaration"),
        (`code, ``Closing.Input.code, "impure LCNF body")] do
      let value := mkApp (mkConst projection) member.input
      hooks.addDefinition (calleeNs ++ suffix) (← inferType value) value
        s!"The {text} of the C definition of `{member.name}`, a counted member of the module of \
          `{f}`."
    let some definition := module.evaluation.definitions.find? (·.declaration.name == member.name)
      | return none
    let some candidate ← Shaped.tailCandidate? definition.declaration
      | return none
    -- A member with the shape `ObjectShape.treeAt` (`Shaped.Candidate.treeEntries`) is not taken.
    unless candidate.treeEntries.isEmpty do return none
    let some outcome ← Shaped.certify? hooks
        { f := member.name, line := true, candidate, inputE := member.input,
          functionE := mkConst (calleeNs ++ `function),
          declarationE := mkConst (calleeNs ++ `declaration),
          codeE := mkConst (calleeNs ++ `code), readyName := calleeNs ++ `ready,
          refinesName := calleeNs ++ `refines, ns? := some calleeNs }
      | return none
    unless outcome.counted do return none
    theorems := theorems ++ outcome.theorems
    let refinesType ← instantiateMVars (← inferType (mkConst (calleeNs ++ `refines)))
    unless refinesType.isAppOfArity ``CountedShapedCallRefines 8 do return none
    contexts := contexts.push (member.name, refinesType.getAppArgs[4]!, emptyClaims)
  let inputs := (members.map (·.input)).toList
  let membersListE ← mkListLit (mkConst ``Closing.Input) inputs
  let moduleP ← mkAppM ``List.map #[mkConst ``Closing.Input.declaration, membersListE]
  let inputNames := members.map fun other => ns ++ `callee ++ other.name ++ `input
  let moduleText := s!"the declarations of `{inputNames.toList}`"
  -- The calls of members of `f` (`Closing.Input.memberCallsOf`): the members, decided by the
  -- kernel to have distinct names that no modeled extern has; the callees, which are the members;
  -- their signature (`Wrapper.memberSignature`) and no result shape; `counted = true`;
  -- `checkModuleKeeping`, which at `counted = true` checks every body, by one kernel evaluation;
  -- no `storeFreeBodies`; the claims of the members; the call table of the members over their
  -- function map.
  let memberCallsE (inlineE claimsE type : Expr) : MetaM Expr := do
    let unexpected := m!"counted members: unexpected statement of Closing.Input.memberCallsOf"
    let premise (partialE : Expr) : MetaM Expr := do
      let .forallE _ premise _ _ ← whnfR (← inferType partialE) | throwError unexpected
      return premise
    let trueE := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    let mut partialE := mkAppN (mkConst ``Closing.Input.memberCallsOf)
      #[inputE, inlineE, membersListE]
    for _ in [0:2] do
      partialE := mkApp partialE (← mkDecideProof (← premise partialE))
    partialE := mkApp partialE membersListE
    let mut subsetProofs := #[]
    for k in [0:members.size] do
      subsetProofs := subsetProofs.push
        (members[k]!.input, ← Module.memAt (mkConst ``Closing.Input) inputs k)
    partialE := mkApp partialE (← Module.forallMem (mkConst ``Closing.Input)
      (← Module.memPredicate (← premise partialE)) subsetProofs.toList)
    let (signatureE, claimsOfE) ← Wrapper.memberSignature contexts
    partialE := mkAppN partialE #[signatureE, claimsOfE]
    let results ← forallTelescope (← premise partialE) fun binders body => do
      let some (_, _, right) := body.eq? | throwError unexpected
      mkLambdaFVars binders (← mkExpectedTypeHint (← mkEqRefl right) body)
    partialE := mkAppN partialE #[results, mkConst ``Bool.true, trueE, trueE]
    let p ← Module.memPredicate (← premise partialE)
    let claimProofs ← members.mapM fun member => do
      pure (member.input, ← countedClaim p member.input
        (mkConst (ns ++ `callee ++ member.name ++ `refines)))
    partialE := mkApp partialE (← Module.forallMem (mkConst ``Closing.Input) p claimProofs.toList)
    let #[programE, functionsE] := (← premise partialE).getAppArgs | throwError unexpected
    let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
      #[none, none, none, none, none, none, none, none,
        mkApp (mkConst ``Closing.Input.programCertificate) inputE]
    let targetType := mkApp2 (mkConst ``CallTarget) programE functionsE
    let tableE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
      (← mkListLit targetType ((← Module.memberTargets members functionsE namesNodupE) programE))
    mkAppOptM ``Option.some #[type.appArg!, mkAppN partialE #[tableE, claimsE]]
  return some
    { P := moduleP, names := members.map (·.name), memberCalls := memberCallsE,
      text := moduleText, counted := true, theorems }

end CertiLean.Tactic.Certify.CountedMembers
