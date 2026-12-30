/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.ClaimDispatcher
public import CertiLean.Contract.Runtime.CallIndex
public import CertiLean.Tactic.Certify.Instruction.Nodes

/-!
# The call graph of the call route, and its total correctness proof

The call route of `certify` (`Tactic.Certify.callsTotal`) builds, for a function `f` whose C
definition calls functions of its C file, one `Calls.Node` per function of its call graph, callees
first and `f` last, and proves the total correctness claim of `f` from the `Computes` theorem of `f` at
the runtime interface with no external call. This file has the two parts that do not depend on
the theorems the route adds, which the route and a second client both use, so that they build the
same nodes and the same proof:

* `Calls.graph`: the nodes of the call graph of the definition `index` of an evaluation, whose
  declarations are under `ns = f.certified` (the inputs `ns.input` and `ns.callee.g.input`, the
  theorems `ns.computes` and `ns.callee.g.computes`), where a call of one of the given header
  functions (`Calls.HeaderNode`, a function of `lean.h` whose body the C file takes from
  `UIntHeaderClight.definitions`) is a leaf;
* `Calls.silentTotal`: the proof, for a runtime interface, of `Source.Claim.TotalCorrect` over the
  Clight system of the program for the function `fn` from the `Computes` theorem of the root at
  the runtime interface with no external call (`Header.totalCorrect_of_computes_silent`), with no
  hypothesis on the bodies of the functions of the graph or of the header functions they call.

`callsTotal` passes the header nodes of the C file (`Calls.headerNodes`) and its instruction
nodes (`Calls.instructionNodes`, the `lean_unsigned_to_nat` of a `Nat` literal) to `Calls.graph`.
`Tactic.Decide.callsConstantTotal?` uses both for the observation of `certified_decide` on the
call route, with the same header and instruction nodes. A function of the C file that the call
route certifies with another kind of node has to be added here, so that both clients see it.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify.Calls

open Lean Meta
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EndToEnd

/-- The name of the input of the node of the declaration `declName` in the call graph whose
declarations are under `ns`: `ns.input` for the root, `ns.callee.declName.input` otherwise. -/
def nodeInputName (ns declName : Name) (isTarget : Bool) : Name :=
  if isTarget then ns ++ `input else ns ++ `callee ++ declName ++ `input

/-- The name of the `Computes` theorem of the node of the declaration `declName` in the call graph
whose declarations are under `ns`: `ns.computes` for the root, `ns.callee.declName.computes`
otherwise. -/
def nodeComputesName (ns declName : Name) (isTarget : Bool) : Name :=
  if isTarget then ns ++ `computes else ns ++ `callee ++ declName ++ `computes

/-- The name of the specialization cache of the compiler (`specCacheExt`, private to
`Lean.Compiler.LCNF.Specialize`). -/
def specializationCacheName : Name :=
  mkPrivateNameCore `Lean.Compiler.LCNF.Specialize `Lean.Compiler.LCNF.Specialize.specCacheExt

/-- The specialization cache of the compiler, the value of the constant `specializationCacheName`:
the cache is private to its module, so this evaluates it by its name. -/
def specializationCache : CoreM (SimplePersistentEnvExtension
    Compiler.LCNF.Specialize.CacheEntry Compiler.LCNF.Specialize.Cache) :=
  unsafe evalConst (SimplePersistentEnvExtension Compiler.LCNF.Specialize.CacheEntry
    Compiler.LCNF.Specialize.Cache) specializationCacheName

/-- The key of the entry of the specialization cache (`specializationCache`) that names `declName`,
among the entries of the imported modules and those of the current module, or `none` when no entry
names it. -/
def specializationKey? (declName : Name) : CoreM (Option Expr) := do
  let cache ← specializationCache
  let env ← getEnv
  for module in [0:env.header.moduleNames.size] do
    for entry in cache.getModuleEntries env module do
      if entry.declName == declName then return some entry.key
  return ((cache.getEntries env).find? (·.declName == declName)).map (·.key)

/-- The signature of the specialization `declName` (`f._at_.….spec_<n>`, which is no declaration,
`Lean.Compiler.LCNF.specialize`) with the impure parameters `parameters`: the scalar signature and
the Lean function `fun ys xs => f.{us} …`, from the key `fun ys => f.{us} a₁ … aₖ` of its entry of
the specialization cache (`specializationKey?`). The specializer keeps in the key the arguments
`a₁ … aₖ` at the fixed parameters of `f` (those that `Lean.Compiler.LCNF.getSpecEntry?` does not
mark `other`), in order, over the new parameters `ys` they depend on, and gives the specialization
the parameters `ys` and then the other parameters `xs` of `f`; the Lean function applies `f` to the
`aᵢ` at the fixed parameters and to the `xs` at the others. It has no erased parameters or slots.
Or why there is none: no entry names `declName`, the key is universe polymorphic, is not an
application of a constant `f` with specialization information, does not give every fixed parameter
of `f` or is not a kernel term (the arguments of a key are compiler terms, which can contain
`cases`, join points or erased types), or the function has no scalar signature
(`parameterSignatureOf?`). The `Computes` theorem of the node checks this function against the
Clight body of the specialization, and the `Computes` theorem of a caller uses it at its calls of
`declName`. -/
def specializationSignature? (declName : Name) (parameters : List (Compiler.LCNF.Param .impure)) :
    MetaM (Except String RootSignature) := do
  let some key ← specializationKey? declName
    | return .error s!"{declName} is not a declaration, and no entry of the specialization cache \
        names it"
  if key.hasLevelParam then
    return .error s!"the specialization key of {declName} is universe polymorphic"
  let function? : Except String (Expr × Expr) ← lambdaTelescope key fun ys body => do
    let .const f us := body.getAppFn
      | return .error s!"the specialization key of {declName} is not an application of a constant"
    let some entry ← Compiler.LCNF.getSpecEntry? f
      | return .error s!"{f}, specialized as {declName}, has no specialization information"
    let fixed := body.getAppArgs
    unless fixed.size == (entry.paramsInfo.filter (!· matches .other)).size do
      return .error s!"the specialization key of {declName} does not give every fixed parameter \
        of {f}"
    let some info := (← getEnv).find? f | return .error s!"{f} is not a declaration"
    let type ← instantiateTypeLevelParams info.toConstantVal us
    forallBoundedTelescope type entry.paramsInfo.size fun xs _ => do
      unless xs.size == entry.paramsInfo.size do
        return .error s!"{f} has fewer parameters than its specialization information"
      let others := (xs.zip entry.paramsInfo).filterMap fun (x, info) =>
        if info matches .other then some x else none
      let fixedXs := (xs.zip entry.paramsInfo).filterMap fun (x, info) =>
        if info matches .other then none else some x
      let fn ← mkLambdaFVars ys
        ((← mkLambdaFVars others (mkAppN (.const f us) xs)).replaceFVars fixedXs fixed)
      -- No record: the answer says it. The arguments of a key are compiler terms, which can be no kernel terms.
      try check fn
      catch _ => return .error s!"the specialization key of {declName} is not a kernel term"
      return .ok (fn, ← inferType fn)
  let (fn, type) ← match function? with
    | .ok function => pure function
    | .error reason => return .error reason
  let signature ← match ← parameterSignatureOf? fn type parameters with
    | .ok signature => pure signature
    | .error reason => return .error reason
  match ← signature.scalarSignature? with
  | .ok signature => return .ok { signature, lean := fn, erased := #[], slots := [] }
  | .error reason => return .error reason

/-- Whether `declName`, a definition of a C file with the parameters `parameters`, is a
specialization `f._at_.….spec_<n>` whose node in the call graph has a signature: it is no
declaration of the environment and no `_redArg` auxiliary, and `specializationSignature?` gives
its signature. The route selection keeps a body that calls such a specialization for the call
route, as it does a body whose callees are declarations with a scalar signature. -/
def specializationNode (declName : Name) (parameters : List (Compiler.LCNF.Param .impure)) :
    MetaM Bool := do
  if (← getEnv).contains declName || declName matches .str _ "_redArg" then return false
  return (← specializationSignature? declName parameters) matches .ok _

/-- The Lean function of the declaration `f` in its node of the call graph: `f`, or, when its
result is `Decidable p`, the `Bool` function `fun xs => decide p (f xs)`, as in its signature
(`parameterSignatureWith?`). -/
def declarationLean (f : Name) : MetaM Expr := do
  let f := specName (← getEnv) f
  let some info := (← getEnv).find? f | return mkConst f
  let type ← match info.type.getAppFn.constName? with
    | some head => if ← isReducible head then whnfR info.type else pure info.type
    | none => pure info.type
  forallTelescope type fun xs result => do
    unless result.isAppOfArity ``Decidable 1 do return mkConst f
    mkLambdaFVars xs (mkApp2 (mkConst ``Decidable.decide) result.appArg! (mkAppN (mkConst f) xs))

/-- The node of the definition `j` of `evaluation` in the call graph of the definition `index`,
whose declarations are under `ns`, or why there is none: the declaration has no scalar signature
(`scalarSignature?`). The root has the signature `root?` when it is given, and then so does its
auxiliary `f._redArg` without the erased parameters (`RootSignature.reducedArity?`); any other
callee `g._redArg` that is no declaration has the signature of the Lean function that applies `g`
to `default` at the parameters it drops (`reducedAuxiliarySignature?`), and any other callee that
is no declaration, a specialization `f._at_.….spec_<n>`, the signature of the Lean function that
applies `f` to the arguments of its specialization key (`specializationSignature?`). A callee that
is not the root may return a `Nat` (`LeanScalar.taggedNatResult`). -/
def nodeOf? (ns : Name) (evaluation : Evaluation) (index j : Nat)
    (root? : Option RootSignature := none) : MetaM (Except String Node) := do
  let some definition := evaluation.definitions[j]?
    | return .error s!"no definition {j} in the evaluation"
  let declName := definition.declaration.name
  let isTarget := j == index
  let rootName := (evaluation.definitions[index]?.map (·.declaration.name)).getD .anonymous
  let parameters := definition.declaration.params.toList
  let reduced? := if isTarget then none else
    root?.bind (·.reducedArity? rootName declName parameters)
  -- A callee `g._redArg` without the unused parameters of `g` (`reducedAuxiliarySignature?`), or
  -- a specialization `f._at_.….spec_<n>` (`specializationSignature?`).
  let root? ← if isTarget then pure root? else if reduced?.isSome then pure reduced?
    else if (← getEnv).contains declName then pure none
    else match ← (if declName matches .str _ "_redArg" then
        reducedAuxiliarySignature? declName parameters
      else specializationSignature? declName parameters) with
      | .ok root => pure (some root)
      | .error reason => return .error s!"the callee {declName}: {reason}"
  let signature ← match root? with
    | some root => pure root.signature
    | none => match ← scalarSignatureWith? true declName parameters (taggedResult := !isTarget) with
      | .ok signature => pure signature
      | .error reason => return .error s!"the callee {declName}: {reason}"
  let lean ← match root? with
    | some root => pure root.lean
    | none => declarationLean declName
  return .ok {
    name := declName, index := j, function := definition.lowered.function
    identifier := LP64ClightContext.sourceIdentifier definition.definition.name
    input := mkConst (nodeInputName ns declName isTarget), signature
    computes := nodeComputesName ns declName isTarget
    lean, erased := root?.elim #[] (·.erased)
    slots := root?.elim [] (·.slots) }

/-- The nodes of the call graph of the definition `index` of `evaluation`, whose declarations are
under `ns`, callees first and the root last (`callOrder`, where a call of a function of `headers`
is a leaf and `describe` says what a called identifier that is neither a definition of the C file
nor a function of `headers` or of `leaves` is), up to the first function of the order that has
no node (`nodeOf?`, with the signature `root?` of the root), and why it has none; no nodes and the
reason when there is no order. A call of an identifier of `leaves` (the external nodes of the
route, `ExternalNode`) is a leaf too. -/
def graphAt (ns : Name) (evaluation : Evaluation) (index : Nat) (describe : Clight.Ident → String)
    (headers : List HeaderNode) (root? : Option RootSignature := none)
    (leaves : List Clight.Ident := []) : MetaM (Array Node × Option String) := do
  let isHeader (identifier : Clight.Ident) :=
    headers.any (·.identifier == identifier) || leaves.contains identifier
  let order ← match callOrder evaluation index describe isHeader with
    | .ok order => pure order
    | .error reason => return (#[], some reason)
  let mut nodes : Array Node := #[]
  for j in order do
    match ← nodeOf? ns evaluation index j root? with
    | .ok node => nodes := nodes.push node
    | .error reason => return (nodes, some reason)
  return (nodes, none)

/-- The nodes of the call graph of the definition `index` of `evaluation`, callees first and the
root last, and why a function of the order has none: `graphAt` with no leaves. -/
def graph (ns : Name) (evaluation : Evaluation) (index : Nat) (describe : Clight.Ident → String)
    (headers : List HeaderNode) (root? : Option RootSignature := none) :
    MetaM (Array Node × Option String) :=
  graphAt ns evaluation index describe headers root?

/-- The proof `Program.Certificate.definitionNamesNodup` of the program certificate of the input
`input` (`Closing.Input.programCertificate`). -/
def namesNodup (input : Expr) : MetaM Expr :=
  mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none,
      mkApp (mkConst ``Closing.Input.programCertificate) input]

/-- The encodings of the root `target` of a call graph in the total correctness claims (`silentTotal`,
`layeredTotal`): `args`, the Clight values of the arguments of `a` (`Node.arguments` over the
components of `a` when a parameter of the root is erased, otherwise the `scalarValue`s of the
scalars of `a`), `out`, the Clight value of the scalar of `b`, and the proof that `out` is
injective (`ScalarSignature.result`). -/
def rootEncodings (target : Node) : MetaM (Expr × Expr × Expr) := do
  let signature := target.signature
  let argsE ← withLocalDeclD `a signature.inputType fun a => do
    if target.slots.any id then
      let parts ← if signature.scalars.isEmpty then pure #[]
        else Tactic.Header.tupleComponents a signature.scalars.size
      return ← mkLambdaFVars #[a] (← target.arguments parts.toList)
    mkLambdaFVars #[a] (mkApp4 (mkConst ``List.map [0, 0])
      (mkConst ``CertiLean.Runtime.Scalar) (mkConst ``Concrete.Value)
      (mkConst ``scalarValue) (mkApp signature.enc a).headBeta)
  let outE ← withLocalDeclD `b signature.resultType fun b => do
    mkLambdaFVars #[b] (mkApp (mkConst ``scalarValue) (mkApp signature.res b).headBeta)
  return (argsE, outE, ← signature.result.injective)

/-- For the root `target` of a call graph in the program `program`, the proof of
`∀ runtime, Source.Claim.TotalCorrect ...` over the Clight system of `program` on the Clight
function `functionE` of the root (`Closing.Input.function` of its input, or a constant defined as
it) for the function `fn` of the root's signature, from `computes runtime`, the proof that the
root's function `Computes` the Clight value of the scalar of `fn` on every argument in the runtime
interface `runtime`: `Header.totalCorrect_of_computes_silent` from `computes runtime.silent`, at the
runtime interface with no external call (`Concrete.Runtime.Interface.silent`), whose runs are
internal runs of every runtime interface (`Concrete.InternalSteps.ofSilent`). The proof needs no
closure under calls of the functions of the graph and the header functions they call: a call of
an external function in a branch that the arguments do not take is not on the run. -/
def silentTotal (program : Expr) (target : Node) (functionE fn : Expr)
    (computes : Expr → Expr) : MetaM Expr := do
  let signature := target.signature
  let (argsE, outE, injE) ← rootEncodings target
  withLocalDeclD `runtime (mkConst ``Concrete.Runtime.Interface) fun runtime => do
    let silent := mkApp (mkConst ``Concrete.Runtime.Interface.silent) runtime
    let proof := mkAppN (mkConst ``Header.totalCorrect_of_computes_silent)
      #[signature.inputType, signature.resultType, program, runtime, functionE, argsE, outE,
        injE, fn, computes silent]
    mkLambdaFVars #[runtime] proof

/-- The identifiers of the internal functions of `definitions` that the function at `root` reaches
by calls (`Clight.Statement.calleeIdentifiers`), `root` first, each once: the functions of
`layeredTotal`, closed under calls when `definitions` are the definitions of its program. -/
partial def reachedFunctions (definitions : List (Clight.Ident × Clight.GlobDef))
    (root : Clight.Ident) : List Clight.Ident :=
  go [root] []
where
  go : List Clight.Ident → List Clight.Ident → List Clight.Ident
  | [], seen => seen.reverse
  | identifier :: rest, seen =>
    if seen.contains identifier then go rest seen else
      match definitions.lookup identifier with
      | some (.function (.internal function)) =>
        go (rest ++ function.body.calleeIdentifiers) (identifier :: seen)
      | _ => go rest seen

/-- The proofs of the closed propositions of `checks`, each given with a proof that the kernel
checks by evaluation (`mkDecideProof`, or `Eq.refl` at its expected type), as the components of
ONE auxiliary lemma, their conjunction `p₀ ∧ (p₁ ∧ … ∧ pₙ)` (`mkAuxLemma`, whose cache returns the
lemma of the same statement when the environment has it, so that the total correctness claim of a root and
its observation `root.observed` (`Tactic.Decide.addObservation`), whose builders take the same
checks of the same program, take one kernel check of them, in which the kernel shares the work of
the checks, instead of one each: `layeredTotal` and `ClosureRoute.closureTotal`). The lemma is
checked when it is added (`Elab.async` off), under the caller's recursion limit; its kernel check
counts toward the heartbeats of the step that builds the claim (the elaboration part of
`StepCost`, as the auxiliary lemmas of `decide +kernel` do) and of the goal (`maxHeartbeats`), not
toward the `KernelCost` of the theorems that take it. When the kernel rejects the conjunction,
`mkAuxLemmaSync` restores the environment and the error is thrown, as `addTheorem` does. With fewer than two
checks, or a free variable or metavariable in one, the proofs are returned unchanged. -/
def sharedChecks (checks : Array (Expr × Expr)) : MetaM (Array Expr) := do
  if checks.size < 2 || checks.any (fun (type, proof) =>
      type.hasFVar || type.hasMVar || proof.hasFVar || proof.hasMVar) then
    return checks.map (·.2)
  let n := checks.size
  let types := checks.map (·.1)
  -- `conjunctions[i]` is `types[i] ∧ … ∧ types[n - 1]`, nested to the right.
  let conjunctions := ((List.range (n - 1)).foldr
    (fun i (tails : List Expr) => mkAnd types[i]! tails.head! :: tails) [types[n - 1]!]).toArray
  let proof := (List.range (n - 1)).foldr (fun i rest =>
    mkApp4 (mkConst ``And.intro) types[i]! conjunctions[i + 1]! checks[i]!.2 rest) checks[n - 1]!.2
  let levels := (collectLevelParams (collectLevelParams {} conjunctions[0]!) proof).params.toList
  let name ← mkAuxLemmaSync levels conjunctions[0]! proof
  let mut rest := mkConst name (levels.map Level.param)
  let mut proofs := #[]
  for i in [0:n - 1] do
    proofs := proofs.push (mkApp3 (mkConst ``And.left) types[i]! conjunctions[i + 1]! rest)
    rest := mkApp3 (mkConst ``And.right) types[i]! conjunctions[i + 1]! rest
  return proofs.push rest

/-- The proof of `memberType`, `identifier ∈ toExpr functions`, by `List.Mem.head` when `identifier`
is the first of `functions` (the root of `reachedFunctions` and of `ClosureRoute.closureFunctions`),
which the kernel checks without comparing two identifiers, or `none`. -/
def headMember? (functions : List Clight.Ident) (identifier : Clight.Ident) (memberType : Expr) :
    MetaM (Option Expr) := do
  match functions with
  | first :: rest =>
    if first == identifier then
      return some (← mkExpectedTypeHint (mkApp3 (mkConst ``List.Mem.head [0])
        (mkConst ``Clight.Positive) (toExpr identifier) (toExpr rest)) memberType)
    else
      return none
  | [] => return none

/-- Index a whole graph once. For an entry with few reachable functions
the direct scan costs less than constructing an index of the header. -/
def indexCalls (functions : Nat) : Bool := functions ≥ 8

/-- Build the same closure proof for a call graph and for a direct wrapper.
The equation is checked once, as part of the enclosing declaration. -/
def closedProof (program functions : Expr) (indexed : Bool) : MetaM Expr := do
  let h ← mkEqRefl (mkConst ``Bool.true)
  if indexed then return mkApp3 (mkConst ``Source.Claim.CallIndex.closed) program functions h
  return h

/-- The closed checks that `layeredTotal` and `ClosureRoute.closureTotal` give to the total correctness
theorems, in the program `program` at the functions `functions` (`functionsE`), the externals
`allowed`, the root `identifier` and its Clight function `functionE`: `callsClosedCheck`,
`calledExternalsCheck`, the `extra` checks (each a type with its proof by evaluation), the root's
membership and its lookup in the definitions of `program`. The kernel evaluates the forms with the
identifiers compared as numbers (`Source.Claim.callsClosedCheckKey`,
`Source.Claim.calledExternalsCheckKey`, `Source.Claim.lookupKey`; `callsClosedCheck_of_key`,
`calledExternalsCheck_of_key` and `lookup_of_lookupKey` give the original statements), as the
components of one auxiliary lemma (`sharedChecks`) with the `extra` checks; the membership is
`List.Mem.head` when the root is the first function (`headMember?`), else one more component. The
proofs are returned in the order closed, externals, `extra`, membership, lookup. -/
def closedChecks (program functionsE allowed : Expr) (functions : List Clight.Ident)
    (identifier : Clight.Ident) (functionE : Expr) (extra : Array (Expr × Expr)) :
    MetaM (Array Expr) := do
  let tt := mkConst ``Bool.true
  let closedType ← mkEq (mkApp2 (mkConst ``Source.Claim.callsClosedCheckKey) program functionsE) tt
  let externalsType ← mkEq
    (mkApp3 (mkConst ``Source.Claim.calledExternalsCheckKey) program functionsE allowed) tt
  let identifierE := toExpr identifier
  let memberType ← mkAppM ``Membership.mem #[functionsE, identifierE]
  let definitions ← mkAppM ``Clight.ProgramInput.definitions
    #[← mkAppM ``Concrete.CheckedProgram.input #[program]]
  let definitionE ← mkAppM ``Clight.GlobDef.function #[← mkAppM ``Clight.Fundef.internal #[functionE]]
  let lookupLeft := mkApp2 (mkConst ``Source.Claim.lookupKey)
    (mkApp (mkConst ``Clight.Positive.toNat) identifierE) definitions
  let lookupType ← mkEq lookupLeft (← mkAppM ``Option.some #[definitionE])
  let head ← headMember? functions identifier memberType
  let members ← match head with
    | some _ => pure #[]
    | none => pure #[(memberType, ← mkDecideProof memberType)]
  let indexed := indexCalls functions.length
  let closed ← closedProof program functionsE indexed
  let allowedProof ← if indexed then
      pure (mkApp4 (mkConst ``Source.Claim.CallIndex.allowed) program functionsE allowed
        (← mkEqRefl tt))
    else mkDecideProof externalsType
  let proofs ← sharedChecks (#[(closedType, ← mkExpectedTypeHint closed closedType),
      (externalsType, allowedProof)] ++ extra ++ members ++
    #[(lookupType, ← mkExpectedTypeHint (← mkEqRefl lookupLeft) lookupType)])
  unless proofs.size == extra.size + members.size + 3 do
    throwError "closedChecks: unexpected number of checks"
  let closedCheck := mkApp3 (mkConst ``Source.Claim.callsClosedCheck_of_key) program functionsE
    proofs[0]!
  let externalsCheck := mkApp4 (mkConst ``Source.Claim.calledExternalsCheck_of_key) program
    functionsE allowed proofs[1]!
  let member := head.getD proofs[2 + extra.size]!
  let lookup := mkApp4 (mkConst ``Source.Claim.lookup_of_lookupKey) identifierE definitions
    definitionE proofs[proofs.size - 1]!
  return #[closedCheck, externalsCheck] ++ proofs.extract 2 (2 + extra.size) ++ #[member, lookup]

/-- For the root `target` of a call graph in the program `program` with the distinct definition
names `namesNodup`, the proof of `Source.Claim.TotalCorrect` at the dispatcher of `program`
(`EndToEnd.dispatcher`) over the Clight system of `program` on the Clight function `functionE` of
the root for the function `fn` of the root's signature, from `computes`, the proof that the root's
function `Computes` the Clight value of the scalar of `fn` on every argument at the dispatcher:
`Header.totalCorrect_of_computes_calledExternalsCheck` at the functions `functions` (the root
first, `reachedFunctions`) and the externals `EndToEnd.dispatcherExternals ++ bignums`, whose
checks `callsClosedCheck` and `calledExternalsCheck`, the check that every function of `bignums`
is a big-number function of `lean.h` (`EndToEnd.functional_of_mem_dispatcherAllowed`) and the
root's membership and lookup the kernel decides (`closedChecks`: with the identifiers compared as
numbers), as the components of one auxiliary lemma that `root.observed` of `certified_decide`
shares (`sharedChecks`). The encodings are those of
`silentTotal` (`rootEncodings`). -/
def layeredTotal (program namesNodup : Expr) (functions : List Clight.Ident)
    (bignums : List Clight.ExternalFunction) (target : Node) (functionE fn computes : Expr) :
    MetaM Expr := do
  let signature := target.signature
  let (argsE, outE, injE) ← rootEncodings target
  let functionsE := toExpr functions
  let externalType := mkConst ``Clight.ExternalFunction
  let bignumsE := quote bignums
  let allowed ← mkAppM ``HAppend.hAppend #[mkConst ``EndToEnd.dispatcherExternals, bignumsE]
  let tt := mkConst ``Bool.true
  let bignumsType ← mkEq
    (mkApp3 (mkConst ``List.all [0]) externalType bignumsE (mkConst ``EndToEnd.bignumExternal)) tt
  let identifier := toExpr target.identifier
  let #[closedCheck, externalsCheck, bignumsCheck, member, lookup] ←
      closedChecks program functionsE allowed functions target.identifier functionE
        #[(bignumsType, ← mkDecideProof bignumsType)]
    | throwError "layeredTotal: unexpected number of checks"
  let allowedFunctional := mkApp2 (mkConst ``EndToEnd.functional_of_mem_dispatcherAllowed)
    bignumsE bignumsCheck
  return mkAppN (mkConst ``Header.totalCorrect_of_computes_calledExternalsCheck)
    #[signature.inputType, signature.resultType, program, functionsE, allowed, namesNodup,
      closedCheck, externalsCheck, allowedFunctional, identifier, member, functionE, lookup, argsE,
      outE, injE, fn, computes]

end CertiLean.Tactic.Certify.Calls
