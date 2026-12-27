/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Closure.ContractLet
public import CertiLean.EndToEnd.Closing.Closure.Contracts
public import CertiLean.EndToEnd.Rows.NatArithClosureClaim
public import CertiLean.Tactic.Certify.Closure.Steps
public import CertiLean.Tactic.Certify.Nat.ArithCalls

/-!
# The contract prefix of a closure body

A body of the line route at the inline-closure header whose owned head starts with natural
literals and calls of comparisons of the contract registry (`let y := Nat.decEq a b`), then a
`cases` block, is certified by `ClosureCasesReadyOn` over the contract functions of the claim
`Closing.Input.LineCalleeReady.headerEntryClosureContractsRefines`. This module builds the proof
of the prefix in front of the proof of the rest, for every such body:

* `contractPrefix?`: the steps up to the last contract call (`ClosureStep.contractLet`), when they
  are natural literals and contract calls only, and the steps after them;
* `contractTail?`: the `cases` block after such a head, which the witness search reads in place
  of the body;
* `natClosure`: whether an arm of that block starts with a `Nat.sub` let before the closure
  application that consumes its result, which the route reads only with `natApplies`, or reaches
  one whose result the code after it holds up to the closure applications that consume it
  (`natHeld`, `bigApplied`); with no contract prefix, whether a contract call in an arm comes
  before such a path (`natArmContract`);
* `contractSearched?`: the body that the witness search reads in place of such a body;
* `withEntries`: the entry world and the entry heap of the claim's premises that hold for every
  entry world and entry heap, as locals;
* `prefixOwned`: the owned locals after the prefix (its natural literals are owned);
* `prefixReady`: the proof of the body from the proof of the code after the prefix, one
  `ClosureCasesReadyOn.natural` per literal (at the literal header of the inline-closure header,
  the premises by `Eq.refl` and `decide`) and one `ClosureCasesReadyOn.contractLet_of_check` per
  contract call (its call check `BodyModule.contractCall` and freshness check
  `ClosureContractLetFresh` reduced to `true` by the kernel);
* `contractClaim?`, `contractProfile`, `prefixAfter`, `contractCalls` and `contractReady`: the
  claim, the profile, the code after the prefix, the profile and call table of its calls and the
  proof of the body that the counted route's closure claims take for a body with such a prefix;
  with a `Nat.sub` let in front of a closure application after the prefix
  (`ClosureStep.natArithApply`), the claim `headerEntryClosureContractsRefinesOver` at the
  contract map with `Nat.sub` (`natContractClaim`).
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify.Counted

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The steps of `steps` up to its last contract call (`ClosureStep.contractLet`) and the steps
after it, when the former are natural literals and contract calls only; otherwise none. -/
def contractPrefix? (steps : Array ClosureStep) : Option (Array ClosureStep × Array ClosureStep) :=
  match (steps.toList.zipIdx.filter fun | (.contractLet .., _) => true | _ => false).getLast? with
  | none => none
  | some (_, last) =>
    let before := steps.extract 0 (last + 1)
    if before.all (fun | .natural .. | .contractLet .. => true | _ => false) then
      some (before, steps.extract (last + 1) steps.size)
    else none

/-- The `cases` block after the head of the impure body `code` when that head is natural literals
below `UInt32.size` with an object-represented destination and at least one call of a comparison
of the contract registry (`CallResultType.contractNames`), the shape of the steps that
`contractPrefix?` takes; otherwise none. The witness search reads this block in place of the body
before the counted route tries the prefix. -/
def contractTail? (code : Code .impure) (called : Bool := false) : Option (Code .impure) :=
  match code with
  | .let declaration next =>
    match declaration.value with
    | .lit (.nat literal) =>
      if literal < UInt32.size && EmitC.Direct.isObjectType declaration.type then
        contractTail? next called
      else none
    | .fap name _ =>
      if Source.canonical name ∈ CallResultType.contractNames then contractTail? next true
      else none
    | _ => none
  | .cases .. => if called then some code else none
  | _ => none

/-- Whether a path of the body `code` through releases `dec x 1 c false none`, natural literals
below `UInt32.size` with an object-represented destination and `cases` blocks reaches a
`let r := Nat.sub a b` whose result the body after it holds up to the closure applications that
consume it (`bigApplied`), not right before one (`natSubApplied`). -/
partial def natHeld : Code .impure → Bool
  | .let declaration next =>
    match declaration.value with
    | .lit (.nat literal) =>
      literal < UInt32.size && EmitC.Direct.isObjectType declaration.type && natHeld next
    | .fap name arguments =>
      name == ``Nat.sub && arguments.size == 2 && !natSubApplied declaration.fvarId next &&
        bigApplied declaration.fvarId next
    | _ => false
  | .dec _ count _ persistent objects next _ =>
    count == 1 && !persistent && objects.isNone && natHeld next
  | .cases ⟨_, _, _, alternatives⟩ => alternatives.any fun alternative => natHeld alternative.getCode
  | _ => false

/-- Whether a path of the body `code` through releases `dec x 1 c false o` (`o` none or below
`2 ^ 32`), nonpersistent increments by at most `0x10000`, field projections with an
object-represented destination, natural literals below `UInt32.size` with an object-represented
destination and `cases` blocks reaches a call of a comparison of the contract registry
(`CallResultType.contractNames`), and after it (`called`), through the same nodes and more such
calls, a `Nat.sub` let that `natHeld` takes: a contract call in an arm of an object `cases` block,
before the `Nat.sub` tree of `natTree`, which reads the same nodes. -/
partial def natArmContract (called : Bool) : Code .impure → Bool
  | .let declaration next =>
    match declaration.value with
    | .lit (.nat literal) =>
      literal < UInt32.size && EmitC.Direct.isObjectType declaration.type &&
        natArmContract called next
    | .oproj .. => EmitC.Direct.isObjectType declaration.type && natArmContract called next
    | .fap name _ =>
      if Source.canonical name ∈ CallResultType.contractNames then natArmContract true next
      else called && natHeld (.let declaration next)
    | _ => false
  | .inc _ count _ persistent next _ =>
    count ≤ 0x10000 && !persistent && natArmContract called next
  | .dec _ count _ persistent objects next _ =>
    count == 1 && !persistent && objects.all (· < 2 ^ 32) && natArmContract called next
  | .cases ⟨_, _, _, alternatives⟩ =>
    alternatives.any fun alternative => natArmContract called alternative.getCode
  | _ => false

/-- Whether the `cases` block after the head of the impure body `code` that `contractTail?` takes
has an arm whose head the closure route reads only with its `Nat.sub` lets
(`closureTailWith? true true false`): a `let r := Nat.sub a b` right before a closure application that
names `r` once, as in the splitter of a `match` on `0` and `k + 1`, or a path to a `Nat.sub` let
whose result the body after it holds up to the closure applications that consume it
(`natHeld`); with no such head, whether a contract call in an arm comes before such a path
(`natArmContract`). -/
def natClosure (code : Code .impure) : Bool :=
  match contractTail? code with
  | some tail =>
    natHeld tail ||
      match closureTailWith? true true false tail, closureTailWith? true false false tail with
      | some read, some plain => read.size < plain.size
      | some _, none => true
      | none, _ => false
  | none => natArmContract false code

/-- The body that the witness search reads in place of the impure body `code` at the
inline-closure header: the `cases` block after the head that `contractTail?` takes, after the
closure applications at its head (`closureTail`, with the `Nat.sub` lets when `natClosure`), or,
with no such head, when a contract call in an arm comes before a `Nat.sub` path
(`natArmContract`), the body after the closure applications, natural literals, `Nat.sub` lets and
calls of comparisons of the contract registry at its head and in its arms. -/
def contractSearched? (code : Code .impure) : Option (Code .impure) :=
  match contractTail? code with
  | some tail => some (closureTail tail true (natClosure code))
  | none => if natArmContract false code then some (closureTail code true true true) else none

/-- Runs `k` with locals of the first two binders of the type of `premise` (the entry world and
the entry heap of a premise that holds for every one) when `entries`, with none otherwise. -/
def withEntries {α : Type} (entries : Bool) (premise : Expr) (k : Array Expr → TermElabM α) :
    TermElabM α := do
  if !entries then return ← k #[]
  forallBoundedTelescope (← inferType premise) (some 2) fun locals _ => do
    unless locals.size == 2 do
      throwError "counted: the premise {premise} does not hold for every entry world and heap"
    k locals

/-- The owned locals `owned` after the natural literals of `steps`, each owned in front. -/
def prefixOwned (owned : Expr) (steps : Array ClosureStep) : MetaM Expr :=
  steps.foldlM (init := owned) fun owned step => do
    match step with
    | .natural declaration .. => mkAppM ``List.cons #[← mkAppM ``LetDecl.fvarId #[declaration], owned]
    | _ => pure owned

/-- The proof of `ClosureCasesReadyOn` at the parameters `parameters` (the 21 arguments before
the indices) and the indices `owned`, `borrowed`, `tagged`, `shared` and `after` of the
code of the steps `steps` (`contractPrefix?`) in front of the code after them, from the proof
`nextReady` of the latter at the owned locals `prefixOwned owned steps`: per natural literal
`ClosureCasesReadyOn.natural`, at the literal header of the inline-closure header that `built`
builds and the literal steps `prims_withPartialApply_literalRefinement globals`; per contract call
`ClosureCasesReadyOn.contractLet_of_check` at the profile `profile` and the call table `module`,
the primitive calls by `Eq.refl`, the call and freshness checks by the kernel. -/
def prefixReady (parameters : Array Expr) (owned borrowed tagged shared after : Expr)
    (built globals profile module : Expr) (steps : Array ClosureStep) (nextReady : Expr) :
    TermElabM Expr := do
  let mut owneds := #[owned]
  for step in steps do
    owneds := owneds.push (← prefixOwned owneds.back! #[step])
  let profileType ← whnfR (← inferType profile)
  let profileArgs := profileType.getAppArgs
  unless profileType.isAppOfArity ``BodyProfile 5 do
    throwError "counted: unexpected profile {profileType}"
  let some (_, _, builtRight) := (← instantiateMVars (← inferType built)).eq?
    | throwError "counted: unexpected build {built} of the inline-closure header"
  let header := mkAppN
    (mkConst ``EmitC.GeneratedMain.InlineRuntimeHeaderClight.literalCertificate_of_build)
    #[mkConst ``EmitC.LP64ClightContext.context, mkApp (mkConst ``List.nil [0]) (mkConst ``String),
      builtRight.appArg!, built]
  let literalHeader (headerType : Expr) : MetaM Expr := do
    return mkApp2 (mkConst ``Classical.choice [← getLevel headerType]) headerType header
  let mut proof := nextReady
  for step in steps.reverse, owned in (owneds.extract 0 steps.size).reverse do
    match step with
    | .natural declaration next literal =>
      proof ← letReady ``ClosureCasesReadyOn.natural (parameters.push (mkConst ``Bool.false))
        #[after, owned, borrowed, tagged, shared, declaration, next, literal]
        #[] #[literalHeader, fun _ => pure (mkApp (mkConst ``prims_withPartialApply_literalRefinement) globals),
          reflOfEquation, mkDecideProof, reflOfEquation, mkDecideProof, mkDecideProof,
          mkDecideProof, mkDecideProof, mkDecideProof] proof
    | .contractLet declaration next function =>
      proof ← letReady ``ClosureCasesReadyOn.contractLet_of_check parameters
        #[owned, borrowed, tagged, shared, declaration, next, after, profileArgs[3]!,
          profileArgs[4]!, profile, module]
        #[] #[reflOfEquation, reflOfEquation, kernelTrueEq s!"the call check of {function}",
          kernelTrueEq s!"the freshness check of {function}"] proof
    | _ => throwError "counted: a step of the contract prefix that is not a literal or a \
        contract call"
  return proof

/-- The claim `Closing.Input.LineCalleeReady.headerEntryClosureContractsRefinesOver` at the
arguments `arguments` of `headerEntryClosureContractsRefines` before the selection (the input up
to `untagged`), over the base runtimes `NatArithRun.extend (DataRuntime …) ghost` and the contract
map `input.contractFunctionsNat links selection false intIds [.sub]` of the selection that
`sliced` slices, with the program slice `natSliced` of `Nat.sub`: as a function of the closure
calls `call` and the code map `code`, its premise `refines` given by
`Closing.Input.CalleeEntryReady.headerClosureNatRefineAt` at
`Contract.IntOfNat.lp64Identifiers`. -/
def natContractClaim (arguments : Array Expr) (sliced natSliced : Expr) : TermElabM Expr := do
  let #[input, ready, inline, links, linked, members, globals, keep, tagged, shared, spines, room,
      closures, sharedClosures, applies, untagged] ← arguments.mapM Term.exprToSyntax
    | throwError "counted: unexpected arguments of the contracts claim"
  let slicedS ← Term.exprToSyntax sliced
  let natSlicedS ← Term.exprToSyntax natSliced
  let intIds ← Term.exprToSyntax (mkConst ``Contract.IntOfNat.lp64Identifiers)
  let claim ← Term.elabTerm (← `(fun {call} {code} =>
    CertiLean.EndToEnd.Closing.Input.LineCalleeReady.headerEntryClosureContractsRefinesOver
      (input := $input) (members := $members) (globals := $globals) (call := call)
      (code := code) $ready $inline $links $linked $keep $tagged $shared $spines $room $closures
      $sharedClosures $applies $untagged
      (fun entry entryHeap =>
        CertiLean.EndToEnd.Closing.Input.CalleeEntryReady.headerClosureNatRefineAt
          ($ready).toCalleeEntryReady $inline $links $linked $slicedS $natSlicedS $intIds code
          entry entryHeap))) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let claim ← instantiateMVars claim
  if claim.hasMVar then
    throwError "counted: the contracts claim with Nat.sub has unassigned arguments: {claim}"
  return claim

/-- With the contract prefix `steps`, the comparison nodes that `comparisons` gives at the
functions of its contract calls and `nodup` (the distinct definition names of the program), and
the claim `Closing.Input.LineCalleeReady.headerEntryClosureContractsRefines` at the inline-closure
header `inline`: its arguments `arguments inline`, then the selection of those comparisons, its
slices and `Contract.IntOfNat.lp64Identifiers`; with the `Nat.sub` node `natSub?`, the claim
`natContractClaim` at those arguments, the slices and the slice of the node, with no further
arguments. Without a prefix, none. It throws when the body after the prefix is not an owned head
(`ownedHead`) or no comparison node is named. -/
def contractClaim? (f : Name) (steps? : Option (Array ClosureStep)) (inline? : Option Name)
    (comparisons? : Option (List Name → Expr → MetaM (List Calls.ContractNode × Expr × Expr)))
    (ownedHead : Bool) (nodup : Expr) (arguments : Expr → Array Expr)
    (natSub? : Option Calls.NatArithNode := none) :
    TermElabM (List Calls.ContractNode × Option (Expr × Array Expr)) := do
  let some steps := steps? | return ([], none)
  let (some inline, some comparisons) := (inline?, comparisons?)
    | throwError "counted: the contract prefix of {f} is not at the inline-closure header"
  unless ownedHead do
    throwError "counted: the contract prefix of {f} is not before an owned head"
  let names := steps.toList.filterMap fun | .contractLet _ _ name => some name | _ => none
  let (nodes, selection, sliced) ← comparisons names nodup
  if nodes.isEmpty then
    throwError "counted: no comparison node of the lowered file of {f} is named by {names}"
  if let some node := natSub? then
    return (nodes, some (← natContractClaim (arguments (mkConst inline)) sliced node.slice, #[]))
  return (nodes, some (mkConst ``Closing.Input.LineCalleeReady.headerEntryClosureContractsRefines,
    arguments (mkConst inline) ++ #[selection, sliced, mkConst ``Contract.IntOfNat.lp64Identifiers]))

/-- The profile `BodyProfile.closureHeaderAt` of the inline-closure header that `built` builds,
at the runtime `runtime` of the contracts claim, its data runtime layers by
`closureDataIncludes`. -/
def contractProfile (certificate built globals call runtime program ids : Expr) :
    TermElabM Expr := do
  let data ← Term.elabTermEnsuringType
    (← closureDataIncludes (← Term.exprToSyntax program) true (some runtime))
    (some (mkApp3 (mkConst ``DataRuntimeIncludes) runtime program ids))
  Term.synthesizeSyntheticMVarsNoPostponing
  mkAppM ``BodyProfile.closureHeaderAt #[certificate, ← mkListLit (mkConst ``String) [], built,
    globals, mkApp (mkConst ``MatchedApplyClosure) call, ← instantiateMVars data]

/-- The owned locals (`prefixOwned`) and the code after the contract prefix `steps` of a body
`code` of `f` whose owned locals are `owned`: with no steps, `owned` and `code`. -/
def prefixAfter (f : Name) (owned code : Expr) (steps : Array ClosureStep) :
    MetaM (Expr × Expr) := do
  if steps.isEmpty then return (owned, code)
  let some (.contractLet _ next _) := steps.back?
    | throwError "counted: the contract prefix of {f} ends with no contract call"
  return (← prefixOwned owned steps, next)

/-- The profile `Closing.Input.headerClosureContractProfile` of the entry world and entry heap
`entries` (`Closing.Input.headerClosureNatProfile` with the `Nat.sub` node `natSub?`), the call
table `BodyModule.ofTargets` over the contract functions `contracts` of the targets of the
comparison nodes `nodes`, then of the node `natSub?` (`Calls.NatArithNode.targets`), and the
number of those targets. -/
def contractCalls (input inline globals program nodup : Expr) (entries : Array Expr)
    (contracts : Expr) (nodes : List Calls.ContractNode)
    (natSub? : Option Calls.NatArithNode := none) : MetaM (Expr × Expr × Nat) := do
  let profile := mkAppN (mkConst (if natSub?.isSome then ``Closing.Input.headerClosureNatProfile
      else ``Closing.Input.headerClosureContractProfile))
    #[input, inline, globals, entries[0]!, entries[1]!]
  let targets := nodes.flatMap (·.targets program contracts nodup) ++
    ((natSub?.map (·.targets program contracts nodup)).getD [])
  let module := mkApp3 (mkConst ``BodyModule.ofTargets) program contracts
    (← mkListLit (mkApp2 (mkConst ``CallTarget) program contracts) targets)
  return (profile, module, targets.length)

/-- The proof of a body with the contract prefix `steps` from the proof `proof` of the code
after it (`prefixReady`), where `on` are the arguments of the body's `ClosureCasesReadyOn`: at the
profile and the call table of `contractCalls` at the contract functions of `on`, the comparison
nodes `nodes` and the `Nat.sub` node `natSub?`. -/
def contractReady (input inline globals program nodup built : Expr) (entries on : Array Expr)
    (nodes : List Calls.ContractNode) (steps : Array ClosureStep) (proof : Expr)
    (natSub? : Option Calls.NatArithNode := none) : TermElabM Expr := do
  let (profile, module, _) ← contractCalls input inline globals program nodup entries on[20]!
    nodes natSub?
  prefixReady (on.extract 0 21) on[21]! on[22]! on[23]! on[24]! on[26]! built globals
    profile module steps proof

end CertiLean.Tactic.Certify.Counted
