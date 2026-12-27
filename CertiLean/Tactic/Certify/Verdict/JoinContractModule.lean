/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Join.ContractModule
public import CertiLean.Tactic.Certify.Join.Contract
public import CertiLean.Tactic.Certify.JoinedModule
public import CertiLean.Tactic.Certify.Verdict.JoinShaped
public import CertiLean.Tactic.Certify.Wrapper

/-!
# The contract route of a body of the join route that calls members of its module

The block `JoinContractModule.refines?` of `Verdict.joinCallsRefines` for a body of the join route
with call `let`s whose calls outside the header rows are calls of the comparisons of the contract
registry (`JoinShaped.calleeNodes`) and calls of other definitions of its evaluation, the
members: the definitions it calls and those they reach, in an order in which each member calls
only earlier members (`memberOrder?`), no function with a header row and no Nat arithmetic,
besides comparisons of the contract registry. The theorem `f.certified.refines` is then the claim
`HeaderContractMemberCallRefines` of
`Closing.Input.CalleeEntryReady.joinContractMembersDataRefines_linked` at the module of the
members, with the members as callees, and each member has the claim of the same theorem at the
same module with the earlier members it calls as callees. A member or caller that calls no
comparison states its claim at the comparison nodes of the other members. The body may declare
join points, or none when it or a member has an object `cases` on a parameter (`candidate`):


* `memberCalls`: the full applications of a list of names in a body, with their arguments;
* `leafShapes`: the parameter shapes of a leaf, those of the join route (`JoinShaped.claims?`,
  `JoinFields.shapes?`);
* `callerShapes`: the shapes of the caller's arguments of the member calls: an argument that is a
  parameter gets the shape of the member's parameter, and a read `let y := proj[i] x` of a
  parameter `x` passed at a parameter with a constructor shape gives `x` the fields shape at `i`
  and `y` that constructor shape (`ObjectShape.fields`), besides the claims of the join route;
* `applyNamed` and `premise`: a theorem applied to arguments given by binder name, with the
  remaining premises proved by the kernel's evaluation;
* `memberOrder?`, `compares` and `candidate`: the members of a body, in an order in which each
  calls only earlier ones, and whether the route may take it, for the selection of the join route
  (`Verdict.routeFlagsWithRoots`), also for a body with no join point whose module has an object `cases`
  on a parameter and a comparison;
* `route` and `refines?`: the route itself, `none` (with the environment restored) when it does
  not take the body.

It is meta code and states no theorem itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.JoinContractModule

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap (ObjectShape ConstructorLayout)

/-- The full applications `let y := g x₁ … xₙ` of the names `names` in `code`, each as `g` with its
arguments, through every node of the body and the bodies of its join points and local
functions. -/
partial def memberCalls (names : List Name) : Code .impure → List (Name × Array (Arg .impure))
  | .let declaration next =>
      let here := match declaration.value with
        | .fap name arguments => if names.contains name then [(name, arguments)] else []
        | _ => []
      here ++ memberCalls names next
  | .fun declaration next _ | .jp declaration next =>
      memberCalls names declaration.value ++ memberCalls names next
  | .cases cases => cases.alts.toList.flatMap (memberCalls names ·.getCode)
  | .oset _ _ _ next _ | .uset _ _ _ next _ | .sset _ _ _ _ _ next _ | .setTag _ _ next _
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ | .del _ next _ => memberCalls names next
  | .jmp .. | .return _ | .unreach _ => []

/-- The parameter shapes of the join route for a body with the parameters `parameters`: the
constructor shapes of the claims `claims` (`JoinShaped.claims?`) and the field claims `fields`
(`JoinFields.shapes?`), the first shape of a local first, as `JoinFields.shapesE` states them. -/
def leafShapes (claims : List (FVarId × Name × List CtorInfo))
    (fields : List (FVarId × ObjectShape)) : List (FVarId × ObjectShape) :=
  claims.map (fun (localId, _, constructors) =>
    (localId, ObjectShape.constructor (constructors.map ConstructorLayout.ofInfo))) ++ fields

/-- The shapes of the caller with the parameters `parameters`, the claims `claims` and the field
claims `fields` of the join route, for its calls `calls` (`memberCalls`) of the leaves `leaves`
(each a name with its parameters and parameter shapes, `leafShapes`): for each variable argument
passed at a parameter with a shape, a parameter of the caller gets that shape, and a read
`let y := proj[i] x` (`JoinFields.projections` of `code`) of a parameter `x` passed at a parameter
with the constructor shape of the layouts `L` gives `x` the fields shape at `i` with `L` and `y`
that constructor shape. The result is the field claims for `JoinFields.shapesE` at `claims`:
the fields shapes first, then the constructor shapes of the reads and the shapes of the passed
parameters. `none` when two calls ask different shapes of one local, a passed parameter has a
claim of another shape, or an argument with a required shape is neither a parameter nor such a
read. -/
def callerShapes (parameters : Array (Param .impure)) (claims : List (FVarId × Name × List CtorInfo))
    (fields : List (FVarId × ObjectShape)) (code : Code .impure)
    (leaves : List (Name × Array (Param .impure) × List (FVarId × ObjectShape)))
    (calls : List (Name × Array (Arg .impure))) : Option (List (FVarId × ObjectShape)) := Id.run do
  let parameterIds := parameters.toList.map (·.fvarId)
  let claimed := leafShapes claims []
  let reads := JoinFields.projections code
  let mut positions : Array (FVarId × Array (Nat × List ConstructorLayout)) := #[]
  let mut readShapes : Array (FVarId × ObjectShape) := #[]
  let mut passed : Array (FVarId × ObjectShape) := #[]
  -- The field claims of the join route: their positions and their reads.
  for (localId, shape) in fields do
    match shape with
    | .fields known =>
        positions := positions.push (localId, known.toArray)
    | _ => readShapes := readShapes.push (localId, shape)
  for (name, arguments) in calls do
    let some (_, leafParameters, shapes) := leaves.find? (·.1 == name) | return none
    for k in [0:arguments.size] do
      let .fvar argument := arguments[k]! | continue
      let some parameter := leafParameters[k]? | continue
      let some required := shapes.lookup parameter.fvarId | continue
      if parameterIds.contains argument then
        if let some shape := claimed.lookup argument then
          unless shape == required do return none
          continue
        match passed.find? (·.1 == argument) with
        | some (_, shape) => unless shape == required do return none
        | none => passed := passed.push (argument, required)
        continue
      let some (_, index, root) := reads.find? (·.1 == argument) | return none
      unless parameterIds.contains root && (claimed.lookup root).isNone do return none
      let .constructor layouts := required | return none
      match readShapes.find? (·.1 == argument) with
      | some (_, shape) => unless shape == required do return none
      | none => readShapes := readShapes.push (argument, required)
      match positions.findIdx? (·.1 == root) with
      | some j =>
          let known := positions[j]!.2
          match known.find? (·.1 == index) with
          | some (_, other) => unless other == layouts do return none
          | none => positions := positions.set! j (root, known.push (index, layouts))
      | none => positions := positions.push (root, #[(index, layouts)])
  if passed.any fun (localId, _) => positions.any (·.1 == localId) then return none
  return some (positions.toList.map (fun (root, known) => (root, ObjectShape.fields known.toList)) ++
    readShapes.toList ++ passed.toList)

/-- The term `value` of the type `type` applied to its arguments in order: the argument of a
binder named in `named` is the term given there, and every other argument is `prove` at the
binder's name and its type after the earlier arguments. -/
partial def applyNamedTo (named : List (Name × Expr)) (prove : Name → Expr → MetaM Expr)
    (value type : Expr) : MetaM Expr := do
  match type with
  | .forallE binder domain body _ =>
      let argument ← match named.lookup binder with
        | some term => pure term
        | none => prove binder domain
      applyNamedTo named prove (mkApp value argument) (body.instantiate1 argument)
  | _ => return value

/-- The theorem `theoremName` (without universe parameters) applied to its arguments in order
(`applyNamedTo`). -/
def applyNamed (theoremName : Name) (named : List (Name × Expr))
    (prove : Name → Expr → MetaM Expr) : MetaM Expr := do
  applyNamedTo named prove (mkConst theoremName) (← getConstInfo theoremName).type

/-- `Eq.refl true` at the type `type` of a Boolean check (`e = true`), an expected-type hint that
the kernel checks by evaluating `e`. -/
def isTrue (type : Expr) : MetaM Expr :=
  mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    type

/-- The proofs of the premises of `Closing.Input.CalleeEntryReady.joinContractMembersDataRefines_linked`
that its data determine, at the members `inputs` (list literal `inputsE`), the callees `callees`
(a prefix-free sublist of `inputs` given by their positions) and the proofs `claimsOf` of the
claims of the callees: the distinct names and the names outside the modeled externs by `decide`,
the unmapped names, the module check and the shape check of the body by the kernel's evaluation,
the subset of the callees by `List.mem_cons`, the result shapes by `rfl`, the claims of the
callees (`Wrapper.codeClaim`), and the body facts (`JoinShaped.callsBodyE` at the evaluation
`evaluationBits` with its proof `evaluationBitsEq`). -/
def premise (inputE shapesE : Expr) (inputs : List Expr) (callees : List Nat)
    (claimsOf : List Expr) (evaluationBits evaluationBitsEq : Expr) (binder : Name)
    (type : Expr) : MetaM Expr := do
  let inputType := mkConst ``Closing.Input
  match binder with
  | `nodup | `notExtern => mkDecideProof type
  | `unmapped | `shaped | `shapedBody => isTrue type
  | `subset => do
      let p ← Module.memPredicate type
      Module.forallMem inputType p (← callees.mapM fun k => do
        pure (inputs[k]!, ← Module.memAt inputType inputs k))
  | `results =>
      forallTelescope type fun binders body => do
        let some (_, _, right) := body.eq? | throwError "unexpected premise {type}"
        mkLambdaFVars binders (← mkExpectedTypeHint (← mkEqRefl right) body)
  | `memberRefines => do
      let p ← Module.memPredicate type
      Module.forallMem inputType p (← (callees.zip claimsOf).mapM fun (k, claim) => do
        pure (inputs[k]!, ← Wrapper.codeClaim p inputs[k]! claim))
  | `body =>
      pure (JoinShaped.callsBodyE inputE shapesE type.appArg! evaluationBits evaluationBitsEq).2
  | _ => throwError "joinContractModule: no proof of the premise {binder} : {type}"

/-- A member of the module: its name, its input, its parameters, the claims and field claims of
the join route (with the shapes its calls of earlier members ask, `callerShapes`), the comparison
nodes of its calls and the positions of the earlier members it calls. -/
structure Leaf where
  name : Name
  input : Expr
  parameters : Array (Param .impure)
  claims : List (FVarId × Name × List CtorInfo)
  fields : List (FVarId × ObjectShape)
  nodes : List Calls.ContractNode
  callees : List Nat

/-- The theorem `name : input.inlineClosure = true` for the input `inputE` evaluated with the
inline-closure header, by `rfl`. -/
def addInline (hooks : Module.Hooks) (name : Name) (inputE : Expr) (doc : String) :
    TermElabM Expr := do
  discard <| hooks.addTheorem name
    (← mkEq (mkApp (mkConst ``Closing.Input.inlineClosure) inputE) (mkConst ``Bool.true))
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)) doc
  return mkConst name

/-- The definitions of the evaluation `evaluation` other than `f` that the calls `start` name
and the definitions those reach through calls (`Module.codeCalls`), each once, in an order in which
each calls only definitions before it: so none calls itself, `f` or a later one (an extern calls
none). `none` when the calls among them have a cycle or one of them calls `f`. -/
def memberOrder? (evaluation : Evaluation) (f : Name) (start : List Name) : Option (List Nat) :=
  Id.run do
  let names := evaluation.definitions.map (·.declaration.name)
  let callsOf (j : Nat) : Option (List Nat) := do
    let definition ← evaluation.definitions[j]?
    let .code code := definition.declaration.value | some []
    some ((Module.codeCalls code).filterMap fun name => names.findIdx? (· == name)).eraseDups
  let some top := names.findIdx? (· == f) | return none
  let mut reached : Array Nat := #[]
  let mut pending : List Nat :=
    (start.filterMap fun name => if name == f then none else names.findIdx? (· == name)).eraseDups
  for _ in [0:names.length] do
    let j :: rest := pending | break
    pending := rest
    reached := reached.push j
    let some calls := callsOf j | return none
    if calls.contains top then return none
    pending := pending ++ calls.filter fun k => !reached.contains k && !pending.contains k
  unless pending.isEmpty do return none
  let mut order : Array Nat := #[]
  for _ in [0:reached.size] do
    let ready := reached.filter fun j => !order.contains j &&
      ((callsOf j).getD [j]).all order.contains
    if ready.isEmpty then break
    order := order ++ ready
  if order.size == reached.size then some order.toList else none

/-- Whether `code` calls a comparison of the contract registry (`ContractShaped.comparisonNames`,
through `Module.codeCalls`). -/
def compares (code : Code .impure) : Bool :=
  (Module.codeCalls code).any fun name => ContractShaped.comparisonNames.contains (some name)

/-- Whether the definition `f` of the evaluation `compiled?` under `Config.lp64` is a body of the
contract route with calls of members: it has the parameters of the callee route and calls other
definitions of the evaluation, which call others in an order without cycles (`memberOrder?`).
With a join point, it has no object `cases` on a parameter (`JoinShaped.claims?` gives no claim;
the join route with object `cases` on parameters asks the claims first). With none, it or one of
those members has an object `cases` on a parameter and one of them calls a comparison of the
contract registry (`compares`), and no other route may take it (`others` is false, see
`Verdict.routeFlagsWithRoots`): the route's body check `JoinBodyReady.checkWith` takes such a body, which
the validator of the call route does not take (it takes `cases` on `UInt8` only). -/
def candidate (compiled? : Option (Except Evaluation.Error Evaluation)) (f : Name)
    (others : Bool) : MetaM Bool := do
  let some (.ok evaluation) := compiled? | return false
  let some definition := evaluation.definitions.find? (·.declaration.name == f) | return false
  let .code code := definition.declaration.value | return false
  let parameters := definition.declaration.params
  unless (calleeParameterRejection parameters.toList).isNone do return false
  let some claims ← JoinShaped.claims? parameters code | return false
  let some order@(_ :: _) := memberOrder? evaluation f (Module.codeCalls code) | return false
  unless CodeJoinFree.check code do return claims.isEmpty
  if others then return false
  let mut cased := !claims.isEmpty
  let mut compared := compares code
  for j in order do
    let some member := evaluation.definitions[j]? | return false
    let .code memberCode := member.declaration.value | continue
    let memberClaims := (← JoinShaped.claims? member.declaration.params memberCode).getD []
    cased := cased || !memberClaims.isEmpty
    compared := compared || compares memberCode
  return cased && compared

/-- The route of `refines?` at the parameters `parameters` of `f`, the definition `index` of
`evaluation`, with the body `code` whose callees outside the header rows are `untargeted`, and
the leaves at the positions `leafIndices`. -/
def route (f ns : Name) (inputE : Expr) (code : Code .impure) (headers : List Calls.HeaderNode)
    (linkedE evaluationBits evaluationBitsEq : Expr) (evaluation : Evaluation)
    (parameters : Array (Param .impure)) (index : Nat) (leafIndices : List Nat)
    (untargeted : List Name) : TermElabM (Option (KernelCost × List Name)) := do
  let refinesName := ns ++ `refines
  let kernel ← IO.mkRef ({} : KernelCost)
  let hooks : Module.Hooks :=
    { addDefinition := fun name type value doc => addDefinition name type value doc
      addTheorem := fun name type value doc => do
        let cost ← addTheorem name type value doc
        if name == refinesName then kernel.set cost
        return cost.heartbeats }
  let context : Module.Context :=
    { f, evaluation, members := index :: leafIndices, recordE := mkConst (ns ++ `record),
      evaluationE := mkConst (ns ++ `evaluation), validE := mkConst (ns ++ `valid),
      checksE := mkConst (ns ++ `checks), evaluationBits, evaluationBitsEq }
  let mut added : Array Name := #[]
  -- The members, in their order: no header row, no Nat arithmetic, calls of earlier members and
  -- comparisons of the contract registry only.
  -- The comparison callees of the members: a member or caller that calls none states its claim at
  -- the comparison nodes of these.
  let memberNames := leafIndices.filterMap fun j =>
    (evaluation.definitions[j]?).map (·.declaration.name)
  let compared := (leafIndices.flatMap fun j => match evaluation.definitions[j]? with
    | some definition => match definition.declaration.value with
      | .code leafCode => (Calls.untargetedCallees [] leafCode).filter (!memberNames.contains ·)
      | .extern _ => []
    | none => []).eraseDups
  let mut leaves : Array Leaf := #[]
  for j in leafIndices do
    let some leafDefinition := evaluation.definitions[j]? | return none
    let .code leafCode := leafDefinition.declaration.value | return none
    let leafParameters := leafDefinition.declaration.params
    let some leafClaims ← JoinShaped.claims? leafParameters leafCode | return none
    let ownFields := (← JoinFields.shapes? leafParameters (leafClaims.map (·.1)) leafCode).getD []
    let (name, calleeNs, leafInput) ← Module.addMemberInput hooks context true j
    added := added.push (calleeNs ++ `input)
    unless (← Calls.lineHeaders evaluation j leafInput).isEmpty do return none
    let earlier := leaves.toList.map (·.name)
    let earlierEntries := leaves.toList.map fun leaf =>
      (leaf.name, leaf.parameters, leafShapes leaf.claims leaf.fields)
    let calls := memberCalls earlier leafCode
    let some leafFields := if calls.isEmpty then some ownFields
        else callerShapes leafParameters leafClaims ownFields leafCode earlierEntries calls
      | return none
    let leafUntargeted := (Calls.untargetedCallees [] leafCode).filter (!earlier.contains ·)
    let nodes ← JoinShaped.comparisonNodes evaluation leafInput
      (if leafUntargeted.isEmpty then compared else leafUntargeted)
    unless leafUntargeted.isEmpty || !nodes.isEmpty do return none
    let callees := (List.range earlier.length).filter fun k => calls.any (·.1 == earlier[k]!)
    leaves := leaves.push
      { name, input := leafInput, parameters := leafParameters, claims := leafClaims,
        fields := leafFields, nodes, callees }
  let leafNames := leaves.toList.map (·.name)
  -- The caller's own calls outside the members: comparisons of the contract registry.
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none,
      mkApp (mkConst ``Closing.Input.programCertificate) inputE]
  let rest := untargeted.filter (!leafNames.contains ·)
  let (natNodes, nodes) ← JoinShaped.calleeNodes evaluation inputE namesNodupE rest
  unless natNodes.isEmpty && (rest.isEmpty || !nodes.isEmpty) do return none
  let nodes ← if rest.isEmpty then JoinShaped.comparisonNodes evaluation inputE compared
    else pure nodes
  -- The shapes of the caller.
  let some claims ← JoinShaped.claims? parameters code | return none
  let fields := (← JoinFields.shapes? parameters (claims.map (·.1)) code).getD []
  let leafEntries := leaves.toList.map fun leaf =>
    (leaf.name, leaf.parameters, leafShapes leaf.claims leaf.fields)
  let some callerFields :=
      callerShapes parameters claims fields code leafEntries (memberCalls leafNames code)
    | return none
  -- The members, the shape signature and the member claims.
  let inputType := mkConst ``Closing.Input
  let inputs := leaves.toList.map (·.input)
  let membersE ← mkListLit inputType inputs
  let noClaimsE ← JoinShaped.noClaimsE
  let mut contexts : Array (Name × Expr × Expr) := #[]
  for leaf in leaves do
    let calleeNs := ns ++ `callee ++ leaf.name
    hooks.addDefinition (calleeNs ++ `shapes)
      (mkConst ``CertiLean.Simulation.Concrete.Heap.ShapeContext)
      (← JoinFields.shapesE leaf.claims leaf.fields)
      (JoinFields.shapesDoc leaf.name (calleeNs ++ `input) leaf.claims leaf.fields)
    added := added.push (calleeNs ++ `shapes)
    contexts := contexts.push (leaf.name, mkConst (calleeNs ++ `shapes), noClaimsE)
  let (signatureE, memberClaimsE) ← Wrapper.memberSignature contexts
  let moduleText := s!"the module of the definitions {leafNames} of the evaluation of `{f}`"
  -- The claim at the input `input` with the shapes `shapes`, readiness `ready`, inline
  -- closure `inline`, the links, the comparison nodes `nodes` and the callees at
  -- `calleeIndices` with their claims `claimsOf`.
  let claim (input shapesE readyE inlineE linksE linkedE : Expr)
      (nodes : List Calls.ContractNode) (calleeIndices : List Nat) (claimsOf : List Expr) :
      MetaM Expr := do
    let inputNamesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
      #[none, none, none, none, none, none, none, none,
        mkApp (mkConst ``Closing.Input.programCertificate) input]
    let headerTargets := if input == inputE then
        fun programE functionsE => headers.map (·.target programE functionsE inputNamesNodupE)
      else fun _ _ => []
    let (_, terms) ← JoinShaped.contractTerms input shapesE readyE inlineE linksE linkedE nodes []
      inputNamesNodupE headerTargets
    let programE := mkApp (mkConst ``Closing.Input.program) input
    let calleesE ← mkListLit inputType (calleeIndices.map (inputs[·]!))
    let functionsE := mkApp (mkConst ``Closing.moduleFunctions) calleesE
    let calleeMembers := (calleeIndices.map fun k =>
      ({ name := leafNames[k]!, input := inputs[k]!,
         ready := mkConst (ns ++ `callee ++ leafNames[k]! ++ `ready),
         bodyReady := ns ++ `callee ++ leafNames[k]! ++ `ready } : Module.Member)).toArray
    let targetsE ← mkListLit (mkApp2 (mkConst ``CallTarget) programE functionsE)
      ((← Module.memberTargets calleeMembers functionsE inputNamesNodupE) programE)
    let moduleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE targetsE
    applyNamed ``Closing.Input.CalleeEntryReady.joinContractMembersDataRefines_linked
      [(`input, input), (`shapes, shapesE), (`ready, terms[2]!), (`inline, terms[3]!),
        (`links, terms[4]!), (`linked, terms[5]!), (`selection, terms[6]!),
        (`sliced, terms[7]!), (`intIds, terms[8]!), (`members, membersE),
        (`callees, calleesE), (`signature, signatureE), (`memberClaims, memberClaimsE),
        (`calls, terms[9]!), (`module, moduleE), (`claims, noClaimsE)]
      (premise input shapesE inputs calleeIndices claimsOf evaluationBits evaluationBitsEq)
  -- The members' entry facts and claims, in their order, each with the earlier members it calls as
  -- callees.
  let mut leafClaims : Array Expr := #[]
  for leaf in leaves do
    let calleeNs := ns ++ `callee ++ leaf.name
    discard <| JoinedModule.addEntryReady hooks context leaf.name (calleeNs ++ `ready) leaf.input
    let inlineName := calleeNs ++ `inline_closure
    let leafInline ← addInline hooks inlineName leaf.input
      s!"The input `{calleeNs ++ `input}` of `{leaf.name}`, a member of the module of `{f}`, is \
        evaluated with the inline-closure header (`Config.lp64InlineClosure`)."
    let value ← claim leaf.input (mkConst (calleeNs ++ `shapes)) (mkConst (calleeNs ++ `ready))
      leafInline (mkApp (mkConst ``List.nil [0]) Calls.linkType) Calls.externLinksNil
      leaf.nodes leaf.callees (leaf.callees.map (leafClaims[·]!))
    let leafRefines := calleeNs ++ `refines
    discard <| hooks.addTheorem leafRefines (← instantiateMVars (← inferType value)) value
      s!"The Clight function of `{leaf.name}`, a member of the module of `{f}`, refines its \
        impure LCNF body in the model of the closed calls of {moduleText} \
        (`HeaderContractMemberCallRefines`), from arguments with the parameter shapes of \
        `{calleeNs ++ `shapes}`; its body calls only the members \
        {leaf.callees.map (leafNames[·]!)} of the module and comparisons of the contract \
        registry. The kernel evaluates the body check `Closing.Input.joinShapedCallsBodyWith` \
        with the `let` check `Closing.Input.joinContractMembersCheck` \
        (`Closing.Input.CalleeEntryReady.joinContractMembersDataRefines_linked`)."
    added := added ++ #[calleeNs ++ `ready, inlineName, leafRefines]
    leafClaims := leafClaims.push (mkConst leafRefines)
  -- The caller's claim, with the members as callees.
  let shapesName := ns ++ `member_shapes
  hooks.addDefinition shapesName (mkConst ``CertiLean.Simulation.Concrete.Heap.ShapeContext)
    (← JoinFields.shapesE claims callerFields)
    s!"The shape context of the contract route of `{f}` with calls of members: the parameters \
      {claims.map (·.1.name)} of its object `cases` have the constructor shapes of their \
      inductive types, the parameters and the field reads that it passes to the members \
      {leafNames} have the shapes of the parameters they are passed at, and the parameters read \
      there have the fields shape (`ObjectShape.fields`) at those positions; no other local has \
      a shape."
  let inlineE ← addInline hooks (ns ++ `inline_closure) inputE
    s!"The input `{ns ++ `input}` of `{f}` is evaluated with the inline-closure header \
      (`Config.lp64InlineClosure`)."
  let linksE := if headers.isEmpty then mkApp (mkConst ``List.nil [0]) Calls.linkType
    else mkConst (ns ++ `links)
  let linkedE := if headers.isEmpty then Calls.externLinksNil
    else Calls.externLinked headers linksE linkedE
  let value ← claim inputE (mkConst shapesName) (mkConst (ns ++ `ready)) inlineE linksE linkedE
    nodes (List.range leaves.size) leafClaims.toList
  discard <| hooks.addTheorem refinesName (← instantiateMVars (← inferType value)) value
    s!"The Clight function of `{f}` in the program of its input at the inline-closure header \
      refines its impure LCNF body `{ns ++ `code}`, which declares join points and calls the \
      members {leafNames} of its module and comparisons of the contract registry, in the model \
      of the closed calls of {moduleText} (`HeaderContractMemberCallRefines`), from arguments \
      with the parameter shapes of `{shapesName}`, at every entry world and entry heap. The \
      kernel evaluates the body check `Closing.Input.joinShapedCallsBodyWith` with the `let` \
      check `Closing.Input.joinContractMembersCheck`, the module check `checkModule` of the \
      members and the shape check of the body \
      (`Closing.Input.CalleeEntryReady.joinContractMembersDataRefines_linked`)."
  added := added ++ #[shapesName, ns ++ `inline_closure, refinesName]
  return some (← kernel.get, added.toList)

/-- The theorem `ns ++ refines` of the contract route of a module for `f` (see the module
docstring) at the input `inputE` evaluated with the inline-closure header and its entry facts
`ns ++ ready`, whose body `code` calls the functions `headers` with a header row (links
`ns ++ links` with their proof `linkedE`), over the evaluation `evaluation` of the recording
`ns ++ record` (`ns ++ evaluation`, `ns ++ valid`, `ns ++ checks`) at the evaluation
`evaluationBits` with its proof `evaluationBitsEq`: the kernel's cost of `refines` and the names
it adds (for each member `g`, `ns.callee.g.input`, `shapes`, `ready`, `inline_closure` and
`refines`; then `ns.member_shapes`, `ns.inline_closure` and `ns.refines`). `none`, with the
environment restored, when the body calls no other definition of its evaluation outside the header
rows, the calls among those and the definitions they reach have a cycle or reach `f`
(`memberOrder?`), or the route does not take the module. -/
def refines? (f ns : Name) (inputE : Expr) (code : Code .impure) (headers : List Calls.HeaderNode)
    (linkedE evaluationBits evaluationBitsEq : Expr) (evaluation : Evaluation) :
    TermElabM (Option (KernelCost × List Name)) := do
  let untargeted := Calls.untargetedCallees headers code
  let names := evaluation.definitions.map (·.declaration.name)
  let some index := names.findIdx? (· == f) | return none
  let some definition := evaluation.definitions[index]? | return none
  let some leafIndices := memberOrder? evaluation f untargeted | return none
  if leafIndices.isEmpty then return none
  let saved ← Term.saveState
  try
    let outcome? ← route f ns inputE code headers linkedE evaluationBits evaluationBitsEq
      evaluation definition.declaration.params index leafIndices untargeted
    if outcome?.isNone then saved.restore
    return outcome?
  catch error =>
    saved.restore
    stepFails (ns.str "contract route of the joined module") error
    return none

end CertiLean.Tactic.Certify.JoinContractModule
