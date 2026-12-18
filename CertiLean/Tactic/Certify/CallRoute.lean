/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Decision
import CertiLean.Tactic.Certify.Returns
import CertiLean.Tactic.Certify.DispatcherNodes
import CertiLean.Tactic.Certify.Recursion
import CertiLean.Tactic.Certify.IntArithCalls
import CertiLean.Tactic.Certify.NatArithCalls
import CertiLean.Tactic.Certify.NatAbsCalls
import CertiLean.Runtime.Contract.Counted

/-!
# The call route of the certification decision

C (calls): `callsCandidate?` picks the bodies the call route may take, `callsTotal` and
`certifyCalls` state and prove `f.certified.computes` and `f.certified.total` for them, `certifyCalls`
also `f.certified.returns` (`EndToEnd.Returns` of the Lean definition applied to the arguments,
`Calls.returnsTheorem`), and
`uncheckedHoleRejection?` gives the reason in G of a callee-route body that the witness search
leaves a hole in, before the kernel evaluation. The phases and the verdict types are in
`Tactic.Certify.Decision`; `Tactic.Certify.Verdict` runs the route and describes every phase.
-/

namespace CertiLean.Tactic.Certify

open Lean Meta Elab
open Lean.Elab.Term (TermElabM elabTermEnsuringType synthesizeSyntheticMVarsNoPostponing
  withDeclName)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.Tactic
/-! ## C: the call route -/

private def foldedWord? (name : Name) (evaluation : Evaluation) : MetaM (Option (ScalarSignature × Expr)) := do
  let [definition] := evaluation.definitions | return none
  unless definition.declaration.name == name && definition.lowered.function.body.callFree do return none
  let .code (.let binding (.return returned)) := definition.declaration.value | return none
  unless binding.fvarId == returned do return none
  let some literal ← literalScalar? binding.value | return none
  let .ok signature ← scalarSignature? name definition.declaration.params.toList | return none
  unless !signature.scalars.isEmpty && signature.scalars.all Calls.fixedWidthWord &&
      Calls.fixedWidthWord signature.result do return none
  let unchanged ← withLocalDeclD `argument signature.inputType fun argument =>
    withTransparency .default <| isDefEq (mkApp signature.res (mkApp signature.fn argument)) literal
  return if unchanged then none else some (signature, literal)

private partial def literalLeaves (encode literal term : Expr) : MetaM Bool := do
  if term.isAppOfArity ``ite 5 then
    return (← literalLeaves encode literal (term.getArg! 3)) &&
      (← literalLeaves encode literal (term.getArg! 4))
  withTransparency .default <| isDefEq (mkApp encode term) literal

/-- A call-free literal returned by a conditional whose branches all encode that literal.
Selection alone proves neither the impure refinement nor the framed Clight claim. -/
def foldedConditional (name : Name) (evaluation : Evaluation) : MetaM Bool := do
  let some (signature, literal) ← foldedWord? name evaluation | return false
  withLocalDeclD `argument signature.inputType fun argument => do
    let some body ← unfoldDefinition? (mkApp signature.fn argument).headBeta | return false
    return body.isAppOfArity ``ite 5 && (← literalLeaves signature.res literal body)

/-- C: the position of the C definition of `f` in `evaluation` when the call route may take
its body: the route is not the object-tag route (`object` false), the lowered body has a call or
a builtin (`Calls.statementCalls`), and `f` has a scalar signature (`scalarSignature?`) without
a small `Int` parameter (`LeanScalar.intParameter?`; the call route takes such a parameter at
the functions that its root calls, `Calls.argumentOf`). A single call-free definition returning a
fixed-width literal is also a candidate when its encoded source result is not definitionally
that literal. Candidate selection supplies no proof of the return equation. -/
def callsCandidate? (f : Name) (object : Bool) (evaluation : Evaluation) :
    MetaM (Option Nat) := do
  if object then return none
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f) | return none
  let some definition := evaluation.definitions[index]? | return none
  if let .ok [] := Calls.statementCalls definition.lowered.function.body then
    return (← foldedWord? f evaluation).map fun _ => index
  match ← scalarSignature? f definition.declaration.params.toList with
  | .ok signature =>
    return if (LeanScalar.intParameter? signature.scalars).isSome then none else some index
  | .error _ => return none

/-- C: the position of the C definition of `f` in `evaluation` when the call route may give its
total (`callsTotal`, after the route selection, which takes `callsCandidate?`): as
`callsCandidate?`, or `f` has erased parameters (`withErasedParameters`), at least one, whose
other parameters have a scalar signature without a small `Int` parameter, with or without calls
in its body. -/
def callsTotalCandidate? (f : Name) (object : Bool) (evaluation : Evaluation) :
    MetaM (Option Nat) := do
  if let some index ← callsCandidate? f object evaluation then return some index
  if object then return none
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f) | return none
  let some definition := evaluation.definitions[index]? | return none
  let signature ← withErasedParameters f definition.declaration.params.toList
    fun _ slots fn type kept => do
      unless slots.any id do return false
      match ← parameterSignatureOf? fn type kept with
      | .ok signature => return (LeanScalar.intParameter? signature.scalars).isNone &&
          (← signature.scalarSignature?).toBool
      | .error _ => return false
  if let .ok true := signature then return some index
  return none

/-- The table from which the lowering of the C file of `evaluation` (`ToClight.headerDefinitions`
over the items of `Evaluation.fileUnit` at `Config.lp64`, whose context `LP64ClightContext.context`
`Config.lp64InlineClosure` shares) takes the body of the internal function `identifier`, as the
text of `calledText`: `UIntHeaderClight.definitions` (`ToClight.headerBodies`), the comparisons
of `ToClight.natCompareBodies`, the conversions of `ToClight.ofNatDefinitions`, the once reads of
`ToClight.onceDefinitions` or the `ofBitVec` bodies and `lean_dec` of
`ToClight.ofBitVecUnitDefinitions`; `ToClight.headerDefinitions` when none of them defines it. -/
def loweredTable (evaluation : Evaluation) (identifier : CompCert.V318.Clight.Positive) : String :=
  let context := EmitC.LP64ClightContext.context
  let items := (evaluation.fileUnit Config.lp64).items
  let defines (table : EmitC.ToClight.Result (List (CompCert.V318.Clight.Ident ×
      CompCert.V318.Clight.GlobDef))) : Bool :=
    match table with
    | .ok definitions => (definitions.lookup identifier).isSome
    | .error _ => false
  if defines ((EmitC.ToClight.headerBodies items).mapM
      (EmitC.UIntHeaderClight.headerDefinition context)) then
    "`UIntHeaderClight.definitions`"
  else if defines
      (EmitC.NatCompareClight.definitionsIn context (EmitC.ToClight.natCompareBodies items)) then
    "`NatCompareClight.comparisons` (`ToClight.natCompareBodies`)"
  else if defines (EmitC.ToClight.ofNatDefinitions context items) then
    "the conversions of `ToClight.ofNatDefinitions`"
  else if defines (EmitC.ToClight.onceDefinitions context items) then
    "the once reads of `ToClight.onceDefinitions`"
  else if defines (EmitC.ToClight.ofBitVecUnitDefinitions context items) then
    "the bodies of `ToClight.ofBitVecUnitDefinitions`"
  else "`ToClight.headerDefinitions`"

/-- What the called identifier `identifier` of a generated body is when it is not a function of
the C file, in the rejections of the call route: a function the C file declares as external, whose
calls step through the external calls of the runtime interface, a function of `lean.h` whose body
the lowered C file takes from one of its tables (`loweredTable`: `UIntHeaderClight.definitions`,
`ToClight.headerBodies`, or another table of `ToClight.headerDefinitions`), or a function of the
header of `configName`, with the header row of its symbol in `rows` when there is one and, for a
body of `lean.h`, the Lean functions that the bodies call through it and that are not the function
of the row (`Calls.externCallers`). -/
def calledText (rows : Array Header.Row) (configName : Name) (evaluation : Evaluation)
    (identifier : CompCert.V318.Clight.Positive) : String :=
  let text := identifierText identifier
  let row := match rows.find? (·.symbol == text) with
    | some row => s!"; its header row {row.computes} (of {row.function}) is a theorem about the \
        Clight transcription of {text}, which the program does not define"
    | none => s!"; {text} has no header row"
  match evaluation.lowered.definitions.lookup identifier with
  | some (.function (.external ..)) => s!"a call of {text}, which the C file declares as an \
      external function: its calls in `clightModel program runtime` step through the external \
      calls of the runtime interface, so that its result is not determined for every runtime \
      interface{row}"
  | some (.function (.internal _)) =>
    let callers := Calls.externCallers evaluation (Calls.everyIndex evaluation) text
    let bodyRow := match rows.find? (·.symbol == text) with
      | some row =>
        match callers.filter (· != row.function) with
        | [] => s!"; its header row {row.computes} (of {row.function}) is a theorem about \
            this body"
        | others => s!"; its header row {row.computes} is about {row.function}, not about \
            {", ".intercalate (others.map toString)}, which the C file implements by {text}; an \
            alias needs a definition equal to {row.function} (`Calls.aliasOf`)"
      | none => s!"; {text} has no header row"
    s!"a call of {text}, a function of lean.h whose body the C file takes from \
      {loweredTable evaluation identifier}{bodyRow}"
  | _ => s!"a call of {text}, which is not a function of the C file (a function of the header \
      of {configName}): the call route takes the calls of the functions of the C file{row}"

/-- The input of the definition `j` of the evaluation `evaluationE` of the recording `recordE`
under `Config.lp64` (under `Config.lp64InlineClosure` when `inline`), with the facts `validE` and
the checks `checksE`: `Closing.Input.ofChecks` when `checksE` proves `Evaluation.Checks …`,
otherwise, for a filtered evaluation (a unit that defines the internal `lean_dec`, phase K of
`certifyRecordedCostingWith`), whose `checksE` proves `Evaluation.DefinedChecks … ∧
definable`, `Closing.Input.ofDefinedChecks` with its two parts, as phase K builds
`f.certified.input`. -/
def callsInputOf (recordE evaluationE validE checksE : Expr) (j : Nat) (inline : Bool := false) :
    MetaM Expr := do
  let definitions := mkApp (mkConst ``Evaluation.definitions) evaluationE
  let indexLt ← mkDecideProof (← mkLt (mkRawNatLit j) (← mkAppM ``List.length #[definitions]))
  let checksType ← instantiateMVars (← inferType checksE)
  if checksType.isAppOf ``Evaluation.Checks then
    return mkAppN (mkConst ``Closing.Input.ofChecks)
      #[recordE, evaluationE, mkConst (if inline then ``Bool.true else ``Bool.false), validE,
        checksE, mkRawNatLit j, indexLt]
  let checksType ← whnfR checksType
  unless checksType.isAppOfArity ``And 2 do
    throwError "callsInputOf: unexpected type of the checks{indentExpr checksType}"
  let (checksProp, definableProp) := (checksType.getArg! 0, checksType.getArg! 1)
  return mkAppN (mkConst ``Closing.Input.ofDefinedChecks)
    #[recordE, evaluationE, validE, mkApp3 (mkConst ``And.left) checksProp definableProp checksE,
      mkApp3 (mkConst ``And.right) checksProp definableProp checksE, mkRawNatLit j, indexLt]

/-- `addTheorem` for a theorem of the call route (`certifyCalls`: a `Computes` theorem, the total
theorem and the theorem at the calls; and `root.observed` of a root on the call route,
`addObservation`), under the recursion limit `recordingRecDepth`: under the default limit the
kernel stops with deep recursion on the `Computes` theorem, the total theorem and `root.observed`
of the root of `twice flip true = true` (tests/CertiLeanTest/Decide/KernelLinked.lean), which
calls the specialization `twice._at_.….flipFlip.spec_0` of another module. -/
def addCallsTheorem (name : Name) (type value : Expr) (doc : String) : CoreM KernelCost :=
  withOptions (maxRecDepth.set · recordingRecDepth) (addTheorem name type value doc)

/-- Add the independent framed theorem for a singleton literal on the straight-line route.
Only a symbolic-execution capability miss is optional; kernel and construction errors propagate. -/
def addFoldedComputes? (ns : Name) (evaluation : Evaluation) (index : Nat) (program input : Expr) :
    MetaM (Option (Name × KernelCost)) := do
  let node ← ofExcept (← Calls.nodeOf? ns evaluation index index)
  let namesNodup ← Calls.namesNodup input
  let some (type, value) ← Calls.optionalDerivation (Calls.computesTheorem program namesNodup node [] [])
    | trace[CertiLean.kernel] "no framed derivation for folded conditional {node.name}"
      return none
  let cost ← addCallsTheorem node.computes type value
    s!"For every runtime interface and argument of `{node.name}`, the call of its generated \
      function returns the source value from every memory, preserving existing blocks, to \
      every continuation (`Runtime.Header.Inline.Computes`)."
  return some (node.computes, cost)

/-- The theorem `name` with the statement and proof that `state` gives and the docstring `doc`,
and its kernel cost; `none` when `state` gives none; the error when the kernel rejects it (the
environment restored by `addTheorem`). -/
def theoremAttempt (name : Name) (state : MetaM (Option (Expr × Expr))) (doc : String) :
    TermElabM (Except String (Option (Name × KernelCost))) := do
  try
    let some (type, value) ← state | return .ok none
    return .ok (some (name, ← addTheorem name type value doc))
  catch error => return .error (← error.toMessageData.toString)

/-- R: the theorem `f.certified.returnsAtCalls` from `f.certified.total`, the theorem `totalName`,
when its statement has the scalar form of `returnsAtCallsTheorem?`: `EndToEnd.ReturnsAtCalls` of
the call on the scalars of the arguments, with the scalar of `f` applied to them as the result,
from every memory and call continuation of the runtime interfaces of the total
(`ReturnsAtCalls.of_totalCorrect` for a scalar result, `ReturnsAtCalls.of_totalValue` for a tagged
one), or, for a total in `GeneratedRuntime base` for every `base`,
of every runtime interface that meets the helper contracts (`ReturnsAtCalls.of_generatedRuntime`)
(`theoremAttempt`). Certify states it when it states no `f.certified.returns`. -/
def returnsAtCallsAttempt (f totalName : Name) :
    TermElabM (Except String (Option (Name × KernelCost))) := do
  let f := specName (← getEnv) f
  theoremAttempt (f ++ `certified ++ `returnsAtCalls) (returnsAtCallsTheorem? totalName)
    s!"For the Lean values `a` of the arguments of `{f}`, the call of the Clight \
      function of `{f}` on their scalars returns the scalar of `{f}` on `a`, the Lean definition \
      applied (`EndToEnd.ReturnsAtCalls`): from every memory and every call continuation \
      `continuation` (`stop` or a caller frame) of the runtime interfaces of `{totalName}` (for \
      a total in `GeneratedRuntime base` for every `base`, of every runtime interface that meets \
      the helper contracts, `GeneratedRuntime.IncludesOn (fun _ => True)`), Clight steps reach \
      the returning state \
      with its Clight value and the continuation `continuation.callContinuation`. \
      `EndToEnd.ReturnsAtCalls.of_totalCorrect` (a scalar result) or \
      `EndToEnd.ReturnsAtCalls.of_totalValue` (a tagged result) on `{totalName}`; no \
      `EndToEnd.Returns` of `{f}` is a premise."

/-- V: the theorem `f.certified.returnsValue` from `f.certified.total`, the theorem `totalName`, when
its statement has the scalar form at every runtime interface of `returnsValueTheorem?`: the call on
the scalars of the Lean arguments `a` returns the scalar of `f` applied to `a` at every runtime
interface (`EndToEnd.Returns`, by `Returns.of_forall_totalCorrect` for a scalar result or
`Returns.of_forall_totalValue` for a tagged one) (`theoremAttempt`). Certify
states it unless its `f.certified.returns` is already the Lean definition applied (the call
route). -/
def returnsValueAttempt (f totalName : Name) :
    TermElabM (Except String (Option (Name × KernelCost))) := do
  let f := specName (← getEnv) f
  theoremAttempt (f ++ `certified ++ `returnsValue) (returnsValueTheorem? totalName)
    s!"For the Lean values `a` of the arguments of `{f}`: the call of the Clight function of \
      `{f}` on their scalars returns the scalar of `{f}` on `a`, the Lean definition applied \
      (`EndToEnd.Returns`, every runtime interface, every memory and continuation); whatever \
      scalar it returns otherwise (for example by a conjunct of \
      `{f ++ `certified ++ `returns}`, whose result the LCNF interpreter computes) has the same \
      Clight value. `EndToEnd.Returns.of_forall_totalCorrect` (a scalar result) or \
      `EndToEnd.Returns.of_forall_totalValue` (a tagged result) on `{totalName}`."

/--
The theorems of the call route for the declaration `f`, whose C definition is the definition
`index` of `evaluation` (`callsCandidate?`), the evaluation `evaluationE` of the recording
`recordE` under `Config.lp64` with the facts `validE` and the checks `checksE`, over the input
`f.certified.input`, the program `f.certified.program` and the function `f.certified.function`, which
the environment holds; `fail` rejects with a reason of the route. The result is the names of the
theorems and the kernel's heartbeats per theorem.

For `f` and each function it reaches by calls, callees first (the nodes of `Calls.graphAt`), the
route adds the theorem that its Clight function `Computes` the Clight value of the scalar of its
Lean function on every argument (`Calls.computesTheoremAt`, from the derivation of `CallsReturn`
on its lowered body, or, for a body that jumps back to its start label (the self tail calls of a
well-founded recursion, `Node.loopLabel?`), `Calls.computesLoopTheoremAt`, by well-founded
induction on the relation of the recursion; with the `Computes` theorems of its callees at its
call nodes, and the
theorems of the header rows at the calls of the functions of `lean.h` whose bodies the lowered
file takes from `UIntHeaderClight.definitions`, `Calls.headerNodes`, and of the instruction rows
at the calls of `lean_unsigned_to_nat`, `Calls.instructionNodes`): `f.certified.computes` for `f`,
and `f.certified.callee.g.computes`, over the input `f.certified.callee.g.input`, for a callee `g`.
The runtime scope of these theorems is one of two:
* at every runtime interface, when the route takes no node at the dispatcher. When the
  derivation of a callee fails, the route adds the residual `f.certified.residual`, the statement
  of its `Computes` theorem, and proves the theorem by `closeResidual?`, or rejects in
  G (residual) with the residual open. `f.certified.total` is level (3) at Clight
  (`Calls.silentTotal`): `totalCorrect_of_computes_silent` from `f.certified.computes` at the
  runtime interface with no external call (`Concrete.Runtime.Interface.silent`), for every
  runtime interface;
* at the one runtime interface `EndToEnd.dispatcher f.certified.program`, when `configName` is
  `Config.lp64InlineClosure` and `Calls.dispatcherNodes` gives nodes (`lean_nat_to_int`, the
  `Int` comparisons, `lean_dec` on a tagged scalar), whose theorems hold at a runtime that
  includes the adapted `lean_is_scalar`. A callee whose derivation fails rejects (a residual is a
  theorem at every runtime interface, which the callers at the dispatcher do not take), and
  `f.certified.total` is level (3) at Clight at the dispatcher of the program
  (`Calls.dispatcherTotal`, over the functions that the Clight function of `f` reaches and the
  big-number externals they call);
* with `contracts`, when a lowered body calls `lean_nat_to_int` (`Calls.natToIntContractNode?`,
  in place of the nodes of `Calls.dispatcherNodes` under the inline-closure header): at every
  runtime interface `runtime` with a ghost `ghost`, the contracts of the registry at it and the
  adapted `lean_is_scalar` (`Calls.contractRuntimePremises`, hypotheses of every `Computes`
  theorem of the route, which the theorem of `lean_nat_to_int` on a small natural takes,
  `Tactic.Header.NatToInt.computes_natToInt_small_of` at the LP64 header's external `lean_unbox`,
  `computes_natToInt_small` at the internal `lean_unbox` of the inline-closure header). A callee whose derivation fails or that jumps back to its start rejects,
  and the route rejects after the `Computes` theorems, with no total theorem; a caller such as the
  initializer of a once cell takes `f.certified.computes`.
In all three, the arguments and the result are scalars (the scope of the total, the third component
of the result). A function of the order that has no node (no scalar signature) rejects when the
route reaches it. The root has the signature `root?` when it is given (`callsTotal`: a root with
erased parameters, which its theorems quantify). With `returnsName?`, the route also adds the
theorem of that name, `Returns` of the call on the scalars of the arguments with the scalar of
`f` applied to them as the result, from every memory and continuation of every runtime interface
(`Calls.returnsTheorem`, `EndToEnd.Returns.of_computes` on `f.certified.computes`), after
`f.certified.total`, when the kernel accepts it, and otherwise returns the kernel's error as the
last component, so that the report shows the failure (`Certified.returnsReason?`); at the
dispatcher it adds no `Returns` theorem and the last component says why.
-/
def callsTotalOf (spent : IO.Ref (Nat × Array StepCost)) (f : Name) (configName : Name)
    (evaluation : Evaluation) (index : Nat) (recordE evaluationE validE checksE : Expr)
    (fail : {α : Type} → String → DecisionM α)
    (closeResidual? : Option (MVarId → TermElabM Bool)) (root? : Option Calls.RootSignature)
    (returnsName? : Option Name := none) (contracts : Bool := false) :
    DecisionM (Array Name × Array (String × Nat) × TotalScope × Option String) := do
  let push (cost : StepCost) : DecisionM Unit :=
    spent.modify fun (nodes, costs) => (nodes, costs.push cost)
  let ns := certileanNamespace (← getEnv) f
  let mut kernelHeartbeats : Array (String × Nat) := #[]
  let mut mark ← Mark.now
  let rows ← Header.headerRows
  let inputE := mkConst (ns ++ `input)
  let inline := configName == ``Config.lp64InlineClosure
  let programName := ns ++ `program
  let programE := mkConst programName
  let functionE := mkConst (ns ++ `function)
  let namesNodupE ← inPhase "I (instantiation)" (Calls.namesNodup inputE)
  let headers := (← Calls.headerNodes rows evaluation (Calls.everyIndex evaluation) inputE) ++
    (← Calls.instructionNodes evaluation inputE)
  -- At the inline-closure header, the nodes of `lean_nat_to_int`, of the `Int` comparisons and of
  -- `lean_dec` (`Calls.dispatcherNodes`), whose theorems are at the dispatcher of the program.
  let (dispatcherHeaders, externals) ← if inline && !contracts then
      inPhase "S (selection)" (Calls.dispatcherNodes evaluation inputE programE namesNodupE headers)
    else pure ([], [])
  let dispatcher := !dispatcherHeaders.isEmpty
  -- With `contracts`, the node of `lean_nat_to_int` whose theorem holds at
  -- every runtime interface with the contracts of the registry and the adapted `lean_is_scalar`
  -- (`Calls.natToIntContractNode?`), which the theorems of the route then take as hypotheses.
  let contractHeaders ← if contracts then
      inPhase "S (selection)" do
        return (← Calls.natToIntContractNode? evaluation inputE namesNodupE inline).toList
    else pure []
  let contracted := !contractHeaders.isEmpty
  let runtimePremises := if contracted then Calls.contractRuntimePremises else []
  let headers := headers ++ dispatcherHeaders ++ contractHeaders
  let runtime? := if dispatcher then some (mkApp (mkConst ``EndToEnd.dispatcher) programE)
    else none
  let (graph, missing?) ← inPhase "S (selection)" do
    if externals.isEmpty then
      Calls.graph ns evaluation index (calledText rows configName evaluation) headers root?
    else
      Calls.graphAt ns evaluation index (calledText rows configName evaluation) headers root?
        (externals.map (·.identifier))
  let inputOf := fun j => callsInputOf recordE evaluationE validE checksE j inline
  let mut nodes : Array Calls.Node := #[]
  let mut computesNames : Array Name := #[]
  let mut kernel : KernelCost := {}
  for node in graph do
    let declName := node.name
    let isTarget := node.index == index
    -- The input of a callee that the module route declared already (a body of the line route
    -- whose total the call route gives) is that input.
    unless isTarget || (← getEnv).contains (Calls.nodeInputName ns declName false) do
      inPhase "I (instantiation)" do
        addDefinition (Calls.nodeInputName ns declName false) (mkConst ``Closing.Input)
          (← inputOf node.index)
          s!"The C definition of `{declName}`, a callee of `{f}`, in `{ns ++ `evaluation}`."
    let computesName := node.computes
    let callees := nodes.toList.map fun node => (node.identifier, node)
    -- The opening of the docstring says the runtime scope of the theorem: every runtime
    -- interface, or the one dispatcher of the program.
    let scope := if dispatcher then s!"At the dispatcher of `{programName}` \
        (`EndToEnd.dispatcher {programName}`, the one runtime interface of this theorem, which \
        includes the adapted `lean_is_scalar` of the theorems of `lean_nat_to_int` and of the \
        `Int` comparisons, `Calls.dispatcherNodes`), for every argument `a` of `{declName}`"
      else if contracted then s!"For every runtime interface `runtime` that includes the \
        contracts of the registry at a ghost `ghost` (`ContractLayer.Includes runtime ghost`) \
        and the adapted `lean_is_scalar` (`IsScalarRuntimeLayer.Includes runtime`), the \
        hypotheses of the theorem of `lean_nat_to_int` under the LP64 header \
        (`Calls.natToIntContractNode?`), and every argument `a` of `{declName}`"
      else s!"For every runtime interface `runtime` and every argument `a` of `{declName}`"
    -- The proof the docstring names: well-founded induction for a body that jumps back to its
    -- start (`Calls.computesLoopTheoremAt`), else the derivation of the whole body.
    let proofText := if node.loopLabel?.isSome then
        s!"`computes_of_callsReturn_loop`, by well-founded induction (`CallsReturn.loop`) on the \
        relation of the recursion of `{declName}` pulled back to its arguments: the step is the \
        derivation of `CallsReturn` built node by node on the statement after the start label of \
        its lowered body, with the `Computes` theorems of its callees at its call nodes, where \
        each self tail call (`goto` the start label) ends with the induction hypothesis at the \
        arguments of the call and the decreasing proof of that call \
        (`Calls.computesLoopTheoremAt`)"
      else "`computes_of_callsReturn` on the derivation of `CallsReturn` built node by node on \
        its lowered body, with the `Computes` theorems of its callees at its call nodes"
    let doc := s!"{scope}, the call of the Clight function of `{declName}` in `{programName}` \
      on the Clight values of the scalars of `a` returns the Clight value of the scalar of \
      `{declName}` on `a` from every memory, to every continuation \
      (`Runtime.Header.Inline.Computes`): {proofText}."
    let attempt : TermElabM (Except String KernelCost) := do
      try
        -- A body that jumps back to its start, the tail calls of a recursion
        -- (`Calls.computesLoopTheoremAt`).
        let (type, value) ← if node.loopLabel?.isSome then
            if contracted then
              throwError "a body that jumps back to its start, at a runtime interface with the \
                contracts"
            Calls.computesLoopTheoremAt programE namesNodupE node callees headers externals
              runtime?
          else if externals.isEmpty && runtime?.isNone && !contracted then
            Calls.computesTheorem programE namesNodupE node callees headers
          else
            Calls.computesTheoremAt programE namesNodupE node callees headers externals runtime?
              runtimePremises
        return .ok (← addCallsTheorem computesName type value doc)
      catch error => return .error (← error.toMessageData.toString)
    match ← attempt with
    | .ok cost =>
      kernelHeartbeats := kernelHeartbeats.push (s!"computes {declName}", cost.heartbeats)
      kernel := {
        heartbeats := kernel.heartbeats + cost.heartbeats
        milliseconds := kernel.milliseconds + cost.milliseconds }
    | .error reason =>
      if isTarget then fail s!"the body of {f}: {reason}"
      -- A residual is a theorem at every runtime interface, which the callers at the dispatcher
      -- do not take.
      if dispatcher || contracted then fail s!"the callee {declName} of {f}: {reason}"
      let residualName := ns ++ `residual
      if (← getEnv).contains residualName then
        fail s!"the callee {declName} is not certified either: {reason}"
      let type ← inPhase "G (residual)" (Calls.computesType programE node)
      inPhase "G (residual)" do
        addDefinition residualName (mkSort .zero) type
          s!"The residual obligation of the call route for `{f}`: the `Computes` theorem of \
            its callee `{declName}`, whose derivation the route does not build ({reason})."
      let some closeResidual := closeResidual?
        | let statement ← inPhase "G (residual)" do
              return (← ppExpr (mkConst residualName)).pretty 1000000
          let typeText ← inPhase "G (residual)" do return (← ppExpr type).pretty 1000000
          throwThe Rejection {
            phase := "G (residual)"
            reason := s!"calls: the callee {declName} of {f} is not certified: {reason}; the \
              residual {residualName} is open: {typeText}"
            residual? := some {
              name := residualName, statement := typeText, witness := s!"calls {statement}"
              holes := #[toString declName] } }
      let closing : TermElabM (Except String KernelCost) := do
        try
          let goal ← mkFreshExprSyntheticOpaqueMVar (mkConst residualName)
          unless ← closeResidual goal.mvarId! do
            throwError "the tactic leaves {residualName} open"
          let proof ← instantiateMVars goal
          if proof.hasMVar then throwError "the proof of {residualName} has metavariables"
          return .ok (← addCallsTheorem computesName type proof
            s!"{doc} From the proof of the residual `{residualName}`.")
        catch error => return .error (← error.toMessageData.toString)
      match ← closing with
      | .ok cost =>
        kernelHeartbeats := kernelHeartbeats.push (s!"computes {declName}", cost.heartbeats)
      | .error reason => reject "G (residual)" s!"calls: {reason}"
    nodes := nodes.push node
    computesNames := computesNames.push computesName
  if let some reason := missing? then fail reason
  push (← StepCost.since mark "computes" computesNames.toList kernel)
  -- The `Computes` theorems under the hypotheses of the contracts give no total theorem here (the
  -- runtime interface with no external call has no contract); a caller takes `computes`.
  if contracted then
    fail s!"the Computes theorems of {f} hold at the runtime interfaces with the contracts of the \
      registry and the adapted lean_is_scalar, and no total theorem is built from them"
  mark ← Mark.now
  let some target := nodes.back? | fail "the call graph is empty"
  let totalName := ns ++ `total
  -- The total theorem, built and checked under the recursion limit `recordingRecDepth`, as
  -- `addCallsTheorem` checks it: its builder adds the auxiliary lemma of its closed checks
  -- (`Calls.sharedChecks`), which the kernel checks when it is added.
  let totalAttempt : TermElabM (Except String KernelCost) := do
    try withOptions (maxRecDepth.set · recordingRecDepth) do
      let signature := target.signature
      let levels := (← getConstInfo target.computes).levelParams.map Level.param
      let value ← if dispatcher then
          Calls.dispatcherTotal evaluation programE namesNodupE target functionE signature.fn
            (mkAppN (mkConst target.computes levels) target.erased)
        else
          Calls.silentTotal programE target functionE signature.fn fun runtime =>
            mkAppN (mkConst target.computes levels) (target.erased.push runtime)
      let value ← mkLambdaFVars target.erased value
      let type ← inferType value
      let doc := if dispatcher then s!"**Level 3 at Clight** (`Source.Claim.TotalCorrect` over \
        `Source.Claim.clightSystem`) at the dispatcher of `{programName}` \
        (`EndToEnd.dispatcher`): every execution of `clightSystem {programName} (dispatcher \
        {programName})` on the Clight function of `{f}` from a call on the Clight values of the \
        scalars of the arguments `a` of `{f}` with a call continuation, from every memory, ends, \
        and every outcome at which it ends is the Clight value of the scalar of `{f}` on `a`. \
        From `{ns ++ `computes}` at the dispatcher, by \
        `Tactic.Header.totalCorrect_of_computes_calledExternalsCheck` over the functions that \
        the Clight function of `{f}` reaches and the externals they call \
        (`Calls.dispatcherTotal`)." else s!"**Level 3 at Clight** (`Source.Claim.TotalCorrect` over \
        `Source.Claim.clightSystem`): for every runtime interface `runtime`, every execution of \
        `clightSystem {programName} runtime` on the Clight function of `{f}` from a call on the \
        Clight values of the scalars of the arguments `a` of `{f}` with a call continuation, \
        from every memory, ends, and every outcome at which it ends is the Clight value of the \
        scalar of `{f}` on `a`. From `{ns ++ `computes}` at the runtime interface with no \
        external call (`Concrete.Runtime.Interface.silent`), by \
        `Tactic.Header.totalCorrect_of_computes_silent`."
      let doc := if target.erased.isEmpty then doc else s!"{doc} The erased parameters of \
        `{f}` (types, type formers and proofs) are quantified outside, and their Clight \
        arguments are `lean_box(0)` (`Calls.erasedArgument`)."
      return .ok (← addCallsTheorem totalName type value doc)
    catch error => return .error (← error.toMessageData.toString)
  let totalKernel ← match ← totalAttempt with
    | .ok cost => pure cost
    | .error reason => fail s!"the total theorem of {f}: {reason}"
  kernelHeartbeats := kernelHeartbeats.push ("total", totalKernel.heartbeats)
  push (← StepCost.since mark "total" [totalName] totalKernel)
  let mut names := computesNames.push totalName
  let mut returnsReason? : Option String := none
  if dispatcher then
    returnsReason? := some "the Computes theorems of the call route are at the dispatcher of the \
      program (`EndToEnd.dispatcher`), and `EndToEnd.Returns.of_computes` takes them at every \
      runtime interface"
  if let some returnsName := returnsName?.filter fun _ => !dispatcher then
    mark ← Mark.now
    let returnsAttempt : TermElabM (Except String KernelCost) := do
      try
        let (type, value) ← Calls.returnsTheorem programE functionE target
        let erased := if target.erased.isEmpty then "" else s!" The erased parameters of \
          `{f}` (types, type formers and proofs) are quantified outside, and their scalars are \
          `.uint64 (taggedWord 0)`, `lean_box(0)` (`Calls.erasedScalar`)."
        let doc := s!"For the Lean values `x₀ …` of the parameters of `{f}`, the call of the \
          Clight function of `{f}` in `{programName}` on their scalars returns the scalar of \
          `{f} x₀ …`, the Lean definition applied to them (`EndToEnd.Returns`): from every \
          memory and continuation `continuation` of every runtime interface, Clight steps reach \
          the returning state with its Clight value and the continuation \
          `continuation.callContinuation`. `EndToEnd.Returns.of_computes` on \
          `{ns ++ `computes}`.{erased}"
        return .ok (← addCallsTheorem returnsName type value doc)
      catch error => return .error (← error.toMessageData.toString)
    -- Without it (the kernel rejects it), the route keeps `f.certified.total`, and the names
    -- end with the total.
    match ← returnsAttempt with
    | .ok returnsKernel =>
      kernelHeartbeats := kernelHeartbeats.push ("returns", returnsKernel.heartbeats)
      push (← StepCost.since mark "returns" [returnsName] returnsKernel)
      names := names.push returnsName
    | .error reason =>
      returnsReason? := some reason
      push (← StepCost.since mark "returns" [])
  return (names, kernelHeartbeats,
    target.signature.scope (if dispatcher then .dispatcher else .every), returnsReason?)

/-- C: `callsTotalOf` for `f`, whose C definition is the definition `index` of `evaluation`: with
the scalar signature of `f` (`scalarSignature?`), or else with its erased parameters
(`withErasedParameters`) as local variables, which `f.certified.computes` and `f.certified.total`
(and the theorem `returnsName?`, when it is given) quantify, and the scalar signature of the
function of its other parameters (`parameterSignatureOf?`). -/
def callsTotal (spent : IO.Ref (Nat × Array StepCost)) (f : Name) (configName : Name)
    (evaluation : Evaluation) (index : Nat) (recordE evaluationE validE checksE : Expr)
    (fail : {α : Type} → String → DecisionM α)
    (closeResidual? : Option (MVarId → TermElabM Bool)) (returnsName? : Option Name := none) :
    DecisionM (Array Name × Array (String × Nat) × TotalScope × Option String) := do
  let some definition := evaluation.definitions[index]?
    | fail s!"{f} has no C definition in the evaluation"
  let parameters := definition.declaration.params.toList
  let total (root? : Option Calls.RootSignature) :=
    callsTotalOf spent f configName evaluation index recordE evaluationE validE checksE fail
      closeResidual? root? returnsName?
  if let .ok _ ← scalarSignature? f parameters then return ← total none
  let result ← withErasedParameters f parameters fun erased slots fn type kept => do
    let signature ← match ← parameterSignatureOf? fn type kept with
      | .ok signature => pure signature
      | .error reason => fail reason
    match ← signature.scalarSignature? with
    | .ok signature => total (some { signature, lean := fn, erased, slots })
    | .error reason => fail reason
  match result with
  | .ok result => return result
  | .error reason => fail reason

/--
C: the call route for the declaration `f`, whose C definition is the definition `index` of
`evaluation` (`callsCandidate?`), the evaluation `evaluationE` of the recording `recordE` under
`Config.lp64` with the facts `validE` and the checks `checksE`, when no other route selects its
body. `rejection` is the rejection of the selection phase, whose reason the reasons of the route
extend. The route adds the input `f.certified.input`, the program `f.certified.program` and the
function `f.certified.function`, the theorems of `callsTotal` with `f.certified.returns`, and audits
their axioms.
-/
def certifyCalls (spent : IO.Ref (Nat × Array StepCost)) (f : Name) (configName : Name)
    (evaluation : Evaluation) (index : Nat) (recordE evaluationE validE checksE : Expr)
    (kernelHeartbeats : Array (String × Nat)) (rejection : Rejection)
    (closeResidual? : Option (MVarId → TermElabM Bool)) : DecisionM Certified := do
  let push (cost : StepCost) : DecisionM Unit :=
    spent.modify fun (nodes, costs) => (nodes, costs.push cost)
  let fail {α : Type} (reason : String) : DecisionM α :=
    throwThe Rejection { rejection with reason := s!"{rejection.reason}\n  calls: {reason}" }
  let ns := certileanNamespace (← getEnv) f
  let mut mark ← Mark.now
  let some functionEvaluation := evaluation.definitions[index]?
    | fail s!"{f} has no C definition in the evaluation"
  let code ← match functionEvaluation.declaration.value with
    | .code code => pure code
    | .extern _ => fail "the declaration is extern"
  let inputName := ns ++ `input
  let inputE := mkConst inputName
  let programName := ns ++ `program
  let functionName := ns ++ `function
  inPhase "S (selection)" do
    addDefinition inputName (mkConst ``Closing.Input)
      (← callsInputOf recordE evaluationE validE checksE index
        (configName == ``Config.lp64InlineClosure))
      s!"The C definition of `{f}` in `{ns ++ `evaluation}`: the input of the call route."
  inPhase "I (instantiation)" do
    let program := mkApp (mkConst ``Closing.Input.program) inputE
    let function := mkApp (mkConst ``Closing.Input.function) inputE
    addDefinition programName (← inferType program) program
      s!"The CompCert program assembled from the C file of `{ns ++ `record}`, with the \
        checked composite environment of the header of `{configName}`."
    addDefinition functionName (← inferType function) function
      s!"The Clight function of the C definition of `{f}`."
  push (← StepCost.since mark "input" [inputName, programName, functionName])
  let returnsName := ns ++ `returns
  let (theorems, heartbeats, scope, returnsReason?) ← callsTotal spent f configName evaluation
    index recordE evaluationE validE checksE fail closeResidual? (some returnsName)
  let mut kernelHeartbeats := kernelHeartbeats ++ heartbeats
  let mut theorems := theorems
  let mut returnsReason? := returnsReason?
  -- R: without `f.certified.returns`, `f.certified.returnsAtCalls` from the total
  let mut returnsAtCalls? : Option Name := none
  unless theorems.contains returnsName do
    mark ← Mark.now
    match ← returnsAtCallsAttempt f (ns ++ `total) with
    | .ok (some (name, kernel)) =>
      kernelHeartbeats := kernelHeartbeats.push ("returnsAtCalls", kernel.heartbeats)
      theorems := theorems.push name
      returnsAtCalls? := some name
      push (← StepCost.since mark "returnsAtCalls" [name] kernel)
    | .ok none => pure ()
    | .error reason => returnsReason? := some (returnsReason?.getD s!"returnsAtCalls: {reason}")
  mark ← Mark.now
  -- A
  let axioms ← auditedAxioms theorems.toList
  push (← StepCost.since mark "audit" [])
  return {
    fragment := "calls"
    refines := ns ++ `computes, kind := .computes
    returns? := if theorems.contains returnsName then some returnsName else none,
    returnsAtCalls?, returnsReason?,
    total? := some (ns ++ `total), totalScope? := some scope,
    totalReason? := none, axioms,
    kernelHeartbeats, nodes := code.size, costs := (← spent.get).2 }

/-- The start of the reason for a `total` theorem the kernel rejects. -/
def kernelRejects : String := "the kernel rejects the statement: "

/-- `hole` is a `let` of an application of an operation of the table of the array route
(`Source.Model.ArrayOp.ofName?`), whose callees are externals (`Tactic.Certify.ArrayCall.callee`):
the holes that the array route takes. -/
def arrayRouteHole : Code .impure → Bool
  | .let declaration _ => match declaration.value with
    | .fap name _ => (Source.Model.ArrayOp.ofName? name).isSome
    | _ => false
  | _ => false

/-- `hole` is a `let` of an application of an operation of the table of the exported `Nat` runtime
functions (`Source.Model.NatCallOp.ofName?`), whose callees are externals (`NatExternal.callee`):
the holes that the array route takes with `nat` (`Verdict.arrayAttempt`). -/
def natRouteHole : Code .impure → Bool
  | .let declaration _ => match declaration.value with
    | .fap name _ => (Source.Model.NatCallOp.ofName? name).isSome
    | _ => false
  | _ => false

/-- `hole` is a `let` of an application of a read of a byte array (`Source.Model.ByteArrayOp`:
`ByteArray.size`, `ByteArray.get`, `ByteArray.validateUTF8`, `ByteArray.decEq` or
`ByteArray.decidableLT`), whose callees are runtime
functions (`Tactic.Certify.ByteArrayCall.callee`): the holes that the array route takes with `nat`
at the reads of a byte array (`Verdict.arrayAttempt`). -/
def byteArrayRouteHole : Code .impure → Bool
  | .let declaration _ => match declaration.value with
    | .fap name _ =>
        Source.Model.ByteArrayOp.all.any fun op => name == op.name
    | _ => false
  | _ => false

/--
The reason of the rejection in G of the callee route body `selection` of `f`, before K, when the
witness search of the validator without node checks (`Body.search` with the call targets
`headerNames`, the names of the `Calls.lineHeaders` on the line and callee routes,
`checkNodes := false`, `counted := true`) leaves a hole, unless `module` holds the call targets and
the other member bodies of the module route (`Module.memberBodies?`) and the same search with these
call targets and `headerNames` after them leaves no hole in the body or any member body, so that the
module route may take the body. G runs the same search with node checks on the same body and the
same call table, and that search leaves a hole at each of these holes or above it: both searches
take the same case at every node they reach, except that the checked search returns a hole where a
node check fails and, when `BodyProfile.checkSetters` fails on a constructor that the unchecked
search reads as `setters`, a hole at the constructor or the witness `value` with a hole at the
`sset` or `uset` after it; so every hole of the unchecked witness lies at or below a hole of the
checked witness. Without a tactic that closes the residual, a checked witness with a hole ends in G,
unless K or the readiness check of S rejects first, so the kernel evaluation of the program cannot
certify these bodies. When a hole reads a constant (a `let` whose value applies a declaration to no
arguments, such as a simple ground declaration, an extracted closed term or an `[init]` declaration,
whose global the C file reads), the reason says so, with the reason of `outside` when it has one
for the constant (`Statics.outsideReason?` at the function table: an ordinary constant at a
scalar IR type); `Contract.holeReason?` covers contract calls.
Holes that all call comparisons of the registry, `ofNat` or `ofInt` externs
(`Contract.contractCallee?`), `Int.ofNat` (`Calls.natToIntCallee?`), the Nat arithmetic
(`Calls.natArithCall?`) or the `Int` arithmetic, divisions included (`Calls.intArithCall?`),
in a body that passes `ContractLine.check []` or `ContractLine.checkCounted []`, are left to the
contract route; so are holes that call these or `Int.natAbs` (`Calls.natAbsCallee?`), without Nat
arithmetic, in a body that passes `ContractLine.checkCounted []`; at
`contract := false` they are reported too (the reason of a body whose once reads, read as statics,
leave these holes and which no route takes). Holes that all call `Array.mkEmpty`,
`Array.emptyWithCapacity`, `Array.push`, `Array.size`, `String.utf8ByteSize`, `String.decEq` or
`String.Pos.Raw.get`, the operations of
`Source.Model.ArrayOp` (`arrayRouteHole`), in a body that passes
`ContractLine.check []` or `ContractLine.checkCounted []`, are left to the array route; so are
the bodies of a module of several declarations (`module` with member bodies) that all pass
`ContractLine.checkCounted []` when the search with the call targets of `module` and `headerNames`,
without node checks, reading the ground statics of the body and those of the member bodies
(`moduleStaticNames`), leaves only such holes in them (`ArrayModule.certify`).
Holes that all call the exported `Nat` runtime functions (`natRouteHole`), in a body that passes
`ContractLine.check []`, are left to the array route with `nat` (`Verdict.arrayAttempt`); so are
holes that all read a byte array (`byteArrayRouteHole`) in such a body.
The search reads the `let`s of the ground statics `staticNames` of the body's unit as `read` nodes
(`Statics.staticReads`), which the ground route of the validator takes.
With `reasonOnly`, the result is only the reason why the holes are left (the part after the hole
texts), for the rejection of a body whose residual stays open after K.
-/
def uncheckedHoleRejection? (f : Name) (selection : BodySelection)
    (module : Option (Array (Option Name) × List (Code .impure)) := none)
    (headerNames : Array (Option Name) := #[]) (staticNames : Array Name := #[])
    (outside : Name → Option String := fun _ => none) (contract : Bool := true)
    (reasonOnly : Bool := false) (moduleStaticNames : Array Name := #[]) :
    MetaM (Option String) := do
  let .ok codeE := Quote.quoteCode selection.code | return none
  let unused := mkConst ``Unit.unit
  let context : Body.SearchContext :=
    { profile := unused, module := unused, P := unused, callee := unused,
      targetNames := headerNames, checkNodes := false, counted := true, staticNames }
  if let some (targetNames, bodies) := module then
    if ← Module.holeFreeAt true (targetNames ++ headerNames) (selection.code :: bodies) then
      return none
    -- The array module route: the same search with these call targets, reading the ground statics
    -- `staticNames` of the body and `moduleStaticNames` of the other members (which the route
    -- certifies the bodies at, `ArrayModule.moduleReads`), leaves only holes that call the
    -- operations of `Source.Model.ArrayOp` in the bodies of a module of several declarations,
    -- which all pass `ContractLine.checkCounted []`.
    if contract && !bodies.isEmpty && (selection.code :: bodies).all
        (CompCert.V318.Concrete.Runtime.ContractLine.checkCounted [] []) then
      let moduleContext := { context with targetNames := targetNames ++ headerNames,
                                          staticNames := staticNames ++ moduleStaticNames }
      if ← (selection.code :: bodies).allM fun code => do
          let .ok codeE := Quote.quoteCode code | return false
          let (witness, _) ← (Body.search moduleContext codeE).run #[]
          return (witness.holes code).all arrayRouteHole then
        return none
  let (witness, _) ← (Body.search context codeE).run #[]
  let holes := witness.holes selection.code
  if holes.isEmpty then return none
  -- The contract route: holes that all call comparisons of the registry, `Int.ofNat`, `Nat.add`,
  -- `Nat.sub`, `Nat.mod` or the `Int` arithmetic, in a body that passes
  -- `ContractLine.check []`, or with count steps `ContractLine.checkCounted []`, are left to the
  -- contract route.
  -- With count steps and without Nat arithmetic, the holes may call `Int.natAbs`
  -- (`Calls.natAbsCallee?`) as well.
  let natAbs := CompCert.V318.Concrete.Runtime.ContractLine.checkCounted [] [] selection.code &&
    holes.all (fun hole => (Calls.natArithCall? hole).isNone) && Calls.callsNatAbs holes
  if contract &&
      (holes.mapM fun hole => Contract.contractCallee? hole <|> Calls.natToIntCallee? hole <|>
        (Calls.natArithCall? hole).map (·.2) <|> (Calls.intArithCall? hole).map (·.2) <|>
        if natAbs then Calls.natAbsCallee? hole else none).isSome &&
      (CompCert.V318.Concrete.Runtime.ContractLine.check [] [] selection.code ||
        CompCert.V318.Concrete.Runtime.ContractLine.checkCounted [] [] selection.code) then
    return none
  -- The array route: holes that all call `Array.mkEmpty`, `Array.emptyWithCapacity`,
  -- `Array.push`, `Array.size`, `String.utf8ByteSize`, `String.decEq` or `String.Pos.Raw.get`,
  -- in a body that passes
  -- `ContractLine.check []`, or with count steps `ContractLine.checkCounted []`, are left to the
  -- array route.
  if contract && holes.all arrayRouteHole &&
      (CompCert.V318.Concrete.Runtime.ContractLine.check [] [] selection.code ||
        CompCert.V318.Concrete.Runtime.ContractLine.checkCounted [] [] selection.code) then
    return none
  -- The array route with `nat`: holes that all call the exported `Nat` runtime functions
  -- (`natRouteHole`), in a body that passes `ContractLine.check []`, are left to it.
  -- So are holes that all read a byte array (`byteArrayRouteHole`) in such a body.
  if contract && (holes.all natRouteHole || holes.all byteArrayRouteHole) &&
      CompCert.V318.Concrete.Runtime.ContractLine.check [] [] selection.code then
    return none
  let readsConstant (hole : Code .impure) : Bool := match hole with
    | .let declaration _ => match declaration.value with
      | .fap _ arguments => arguments.isEmpty
      | _ => false
    | _ => false
  let outsideRead? (hole : Code .impure) : Option String := match hole with
    | .let declaration _ => match declaration.value with
      | .fap name arguments => if arguments.isEmpty then outside name else none
      | _ => none
    | _ => none
  let holeTexts := holes.map (codeText selection.names)
  let count := if holes.length == 1 then "1 hole" else s!"{holes.length} holes"
  let why := (← Contract.holeReason? holes).getD <|
    if let some reason := holes.findSome? outsideRead? then reason
    else if holes.any readsConstant then
      "a hole reads a constant, which the validator has no case for"
    else if holes.length == 1 then
      "the search has no case for this node, and the search with node checks leaves a hole at \
        it or above it"
    else "the search has no case for these nodes, and the search with node checks leaves a \
      hole at each of them or above it"
  if reasonOnly then return some why
  return some s!"callee: the body validator leaves {count} in the body of {f} (witness \
    {Body.witnessFormat witness}, without node checks): {"; ".intercalate holeTexts}; {why}, so \
    certify stops before the kernel evaluation"

end CertiLean.Tactic.Certify
