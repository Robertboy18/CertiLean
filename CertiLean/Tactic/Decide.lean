/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Decide.Run
import CertiLean.Tactic.Decide.Fusion
import CertiLean.Tactic.Decide.Diagnostic
import CertiLean.EndToEnd.ReplayStack

/-!
# `certified_decide`

`certified_decide` closes a goal `p` that is a closed proposition with a `Decidable p` instance. It
tries Lean's own kernel decision, and then two routes from the C code that Lean's code generator
emits for a decision procedure.

**The kernel decision.** The kernel evaluates `decide p`, as in `decide +kernel`
(`kernelDecision`). That proof is checked by the kernel and uses only the standard axioms, so this
adds no trusted item. It says nothing about C code. It has `certified.kernelShare` percent of
`maxHeartbeats` (`firstLimit`), and the routes from C code keep the budgets that they have without
it. When it stops at its limit and those routes give no proof, it runs again with all of
`maxHeartbeats`. If reduction was stuck and the compiler routes gave no proof, the
symbolic decision (`symbolicDecision?`) uses the remaining share to prove the same goal by
call-by-value evaluation. If the evaluator reaches its recursion limit in an equality,
it can normalize an input and leave the outer application to kernel conversion.
A share of `0` skips both source decisions and requires certified C code.

**The run route.** The decision function `g` of `p` takes the fixed-width integer
literals of `p` as parameters (`Decide.runProof`): `g xs := decide (P xs)` with `P lits` equal to
`p` as terms. `certify` states total correctness for `g` over every input, and the kernel checks a run of
the C function of `g` on the literals of `p` (`Replay.checkRounds … = some (f, out true)`).
`EndToEnd.Replay.of_checkRounds` gives `p`. The kernel evaluates the Clight program and unfolds
`g` once; it does not evaluate `decide p`.

A run that returns `false` refutes `p`, and the tactic fails.

**The kernel route.** When `p` has no such literal, `g` has no total correctness claim, or the run fails
(stuck, out of rounds or heartbeats, no Boolean result, rejected by the kernel), the tactic says
why with `+verbose` and

1. chooses a root `decide q` with a checked equality to `decide p`. Usually `q` is `p`.
   For container observations, `fuseObservations?` can eliminate intermediate allocations.
   It compiles the root at once, with
   closed-term extraction off (`compiler.extract_closed false`), so that the recorded impure LCNF
   body, the C file and its Clight program compute `decide p` in the body of the root instead of
   reading a `_closed` constant that the module initializer computes;
2. requests a total correctness claim `root.certified.total` from `Tactic.Certify.certifyDeclaration`,
   the entry behind `certilean` and the executable `certify`, trying checked Clight replay
   (`replayRoot?`) first when the root and a separate callee both allocate closures, and
   otherwise when the ordinary routes give no total claim;
3. proves the observation: the same Clight system is totally correct for the constant function
   `true` (`root.observed`), and
4. closes the goal with `Source.Claim.TotalCorrect.of_totalCorrect_true`.

Here the kernel evaluates `decide p` (or `decide q`) inside `root.certified.total`, and the C
certificate is about the same root. When no route certifies the root, the error gives the reason
of each route. When conversion gets stuck, replay can use a checked source equality to relate the
result to the root. No route uses `native_decide`.

**Options.** `certified_decide +verbose (rounds := 8192)` sets the fields of `Decide.Config`; the
set options `certified.verbose`, `certified.kernelShare`, `certified.replayFuel`,
`certified.runtimeFuel` and `certified.linkLimit` give their defaults. `+verbose` changes only the
messages: the route of a proof (which `set_option trace.CertiLean.decide true` shows too), why the
routes before it gave none, and on failure the full reason of each route, including, for a
rejection in G (residual) without a residual statement, what `certify` decides for each function of
the C file that the lowered Clight body of the root calls (`calleeVerdicts`). `+fast` uses direct
and symbolic decision and source rewrites (`proveFast`), with no claim about C code. `+complete`
also requires an x86-64 certificate and needs `CertiLeanMeta.Decision`.

**The observation in the kernel.** `root.observed` is built by the builder of `root.certified.total`
itself, with the constant `Bool.true` in place of the root: on the scalar route
(`Tactic.Certify.totalTheorem?`, a call-free Clight body, for every runtime interface) and on the
module route (`Tactic.Certify.moduleTotalTheorem?`, in the runtime interface
`EndToEnd.dispatcher` of the program; certify's own `root.certified.total` on that route is the
statement in every generated runtime, whose instance at the empty interface is this one). Its
readback equation states that the denotation of the recorded impure LCNF body of the root
(`Readback.denote`, the code that EmitC prints) returns the scalar of `true`; the kernel checks it
by `Eq.refl`, evaluating that body, and the refinement `root.certified.refines` carries the evaluation
to every execution of the Clight call. The kernel does not evaluate `decide p` for this step; it
does so once inside `root.certified.total`, whose readback equation compares the same body with the
root.

On the call route of `certify` (`Tactic.Certify.callsTotal`), for a root whose Clight body calls
functions of its C file and functions of `lean.h` with a header row (a call graph without
recursion, with scalar signatures), `root.observed` is built by `callsConstantTotal?` as
`callsTotal` builds `root.certified.total`, with `Bool.true` in place of the root and the same
header functions (`Calls.headerNodes`: the integer and `Bool` functions of `lean.h` whose bodies
the lowered file takes from `UIntHeaderClight.definitions`, each with the header row of its symbol
when that row is about every Lean function that calls the symbol): the `Computes` theorem of the
Clight function of the root for the result `true`, whose derivation (`Calls.computesTheorem`)
follows the lowered Clight body node by node, with the `Computes` theorems
`root.certified.callee.g.computes` of the callees and the theorems of the header rows
(`lean_uint8_dec_eq`, `lean_uint32_mul`, ...) at the call nodes; the kernel checks its premises by
`Eq.refl`, evaluating the Lean functions of the callees and of the rows on the arguments the body
passes. The same builder serves a root whose total correctness claim is the call route's while its
refinement is of a route with no observation builder of its own, such as the contract module
route's for a root whose callees compare `Nat`s at the dispatcher (`callsObservation`).

**Closed calls.** The closure route can also derive a finite tree of recursive calls on
concrete arguments. When the usual routes give no total claim, `replayRoot?` records the root
with the same emitter and kernel checks and looks up its entry in the linked program. The
interpreter proposes a Boolean. The kernel checks `root.certified.execution` by reduction,
then checks `Replay.total` at both the root and the Boolean. These claims cover the initialized
memory and every call continuation under the dispatcher or the runtime with literal and
closure application contracts. A missing
transition, an unknown runtime call or exhausted fuel cannot establish either theorem.

**Functions of other modules.** The C file of a module declares the compiled functions of other
modules that its functions call as external functions, whose calls no route of `certify` certifies
without a header row. Before `certify` certifies the root, `linkCallees` links every compiled
function `g` of another module that the root calls, directly or through the functions linked before
it, other than an `@[extern]` function: a constant or an auxiliary declaration of the compiler (a
`_redArg`, a `_at_….spec_<n>` specialization), which is not a constant, or the IR wrapper `f._boxed`
of a function `f`, which the boxing pass of the impure phase adds to the compilation of `f`
(`Lean.Compiler.LCNF.addBoxedVersions`) and which is taken from that compilation. `linkCallee`
compiles `g` (for a wrapper `f._boxed`, `f`) from the mono-phase declaration that its module stores,
by the passes after `saveMono` of the pass manager of the current environment (closed-term
extraction off, as for the root, or, with `closedTerms`, reading the closed terms of its module) and
Lean's IR compilation, and keeps it when that stored
declaration supplies a body or the signature for a generated wrapper, the compilation adds
no mono-phase declaration other than the stored ones,
and the impure signature of `g` is the one that its module stores; otherwise the environment is
unchanged and the rejection of the root says why `g` is not linked. The recording of the root and
its C file then define `g`, and `certify` certifies `g` with the root as a function of the C file
(on the call route, by its `Computes` theorem `root.certified.callee.g.computes` at the call nodes).
So the total correctness claim is about the C file of the root with the bodies of the linked functions that
the passes after `saveMono` of the current environment compute from the mono-phase declarations that
their modules store. No check compares these bodies with the impure bodies or the C code that the
module of `g` compiled (an `.olean` stores no impure body, and a `@[cpass]` declaration can change
the impure passes), so the claim says nothing about the object code of the module of `g`. The proof
of the goal does not depend on this: the kernel checks it whatever the bodies are. After the proof,
and after a rejection, `unlinkCallees` removes the linked declarations, so that the C file and the
`.olean` of the module of the goal do not define the functions of other modules.

The proof of the kernel route uses `root.certified.total`, `root.observed` and `root = decide p` by
`rfl`; that of the run route uses `g.certified.total` and `g.certified.run`. So its axioms are those
of the two theorems (`propext`, `Classical.choice` and `Quot.sound`, which `certify` audits). A
kernel decision that uses another axiom is no proof (`auditedAxioms`). Nothing is trusted beyond the
kernel, and no axiom for an observed run (the premise `hrun` of
`Source.Claim.TotalCorrect.of_run_true`) is used. The opt-in `+native` of `CertiLeanAsm.Native` is
the one mode that uses such an axiom, one per run.
-/

namespace CertiLean.Tactic.Decide

open Lean Meta Elab Tactic
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.Tactic.Certify

/-- The Lean declarations of the functions of the C file that the lowered Clight body of the root
`root` calls (`Calls.statementCalls`), other than the root, in the order of their first call and
without repetition, from the evaluation of `root.certified.record` under `Config.lp64`; none when the
record is missing, its evaluation fails or the body has a call through another expression than a
global variable or a builtin. -/
def rootCallees (root : Name) : TermElabM (Array Name) := do
  let recordName := root ++ `certified ++ `record
  unless (← getEnv).contains recordName do return #[]
  let recording ← evalRecording recordName
  let .ok evaluation := evaluate Config.lp64 recording | return #[]
  let some definition := evaluation.definitions.find? (·.declaration.name == root) | return #[]
  let .ok calls := Calls.statementCalls definition.lowered.function.body | return #[]
  let mut callees : Array Name := #[]
  for identifier in calls do
    if let some callee := evaluation.definitions.find? fun definition =>
        EmitC.LP64ClightContext.sourceIdentifier definition.definition.name == identifier then
      let name := callee.declaration.name
      unless name == root || callees.contains name do callees := callees.push name
  return callees

/-- What `certifyDeclaration` decides for each function `callee` of `callees` on its own, one text
per function: the phase and reason of its rejection, or the route (`Certified.fragment`) that
certifies it and its total correctness claim or the reason it states none. The declarations that
`certifyDeclaration` adds for the functions are discarded. -/
def calleeVerdicts (callees : Array Name) : TermElabM (Array String) :=
  callees.mapM fun callee => withoutModifyingEnv do
    tryCatchRuntimeEx
      (do
        match ← (certifyDeclaration callee).run with
        | .error rejection =>
          return s!"certify rejects {callee}: {rejection.phase}: {rejection.reason}"
        | .ok certified => match certified.total? with
          | some total =>
            return s!"certify certifies {callee} on the {certified.fragment} route at level (3) \
              ({total})"
          | none =>
            return s!"certify certifies {callee} on the {certified.fragment} route without a \
              level-(3) claim: {certified.totalReason?.getD "no reason given"}")
      fun error => return s!"certify fails on {callee}: {← error.toMessageData.toString}"

register_option certified.verbose : Bool := {
  defValue := false
  descr := "default of `certified_decide +verbose`: report the route of a proof and the full \
    reason of each route on failure"
}

register_option certified.kernelShare : Nat := {
  defValue := 10
  descr := "default of `certified_decide (share := n)`: the percentage of `maxHeartbeats` that \
    direct and symbolic decision share; 0 skips both. A share \
    above 100 counts as 100. With `maxHeartbeats 0` the first kernel decision still has a finite \
    limit, the default of `maxHeartbeats`. These limits count steps and allocations; they do not \
    limit wall time or memory."
}

register_option certified.replayFuel : Nat := {
  defValue := 4096
  descr := "default of `certified_decide (rounds := n)`: outer replay rounds of a checked run, \
    up to four Clight steps each"
}

register_option certified.runtimeFuel : Nat := {
  defValue := 4096
  descr := "default of `certified_decide (runtime := n)`: the budget of the runtime handlers of \
    replay"
}

/-- The options of `certified_decide`, as in `certified_decide +verbose (rounds := 8192)`. The set
options `certified.verbose`, `certified.kernelShare`, `certified.replayFuel`,
`certified.runtimeFuel` and `certified.linkLimit` give the defaults (`Config.ofOptions`). -/
structure Config where
  /-- Use source decision and rewriting only (`proveFast`). No C code is compiled. -/
  fast : Bool := false
  /-- Report the route of a proof, and on failure the full reason of each route. Only the
  messages change. -/
  verbose : Bool := false
  /-- The percentage of `maxHeartbeats` for direct and symbolic decision (`firstLimit`).
  Without `+fast`, `0` requires a proof from certified C code. -/
  share : Nat := 10
  /-- Outer replay rounds of a checked run, up to four Clight transitions each
  (`Replay.stepBound`). -/
  rounds : Nat := 4096
  /-- The budget of the runtime handlers of replay: the worklist of reference-count deletion,
  nested closure applications and object initializers. -/
  runtime : Nat := 4096
  /-- The most compiled functions of other modules linked into the C file (`linkCallees`). -/
  links : Nat := 64
  /-- Also require an x86-64 certificate of the C entry, from `CertiLeanMeta.Decision`. -/
  complete : Bool := false
  /-- Prove the proposition from one run of an x86-64 executable of the C function of its
  decision function, compiled by CompCert4Lean's verified compiler (`CertiLeanAsm.Native`). The
  proof uses one axiom, the observed exit status of that run. -/
  native : Bool := false

/-- The defaults of `Config` from the set options. -/
def Config.ofOptions (o : Options) : Config where
  verbose := certified.verbose.get o
  share := certified.kernelShare.get o
  rounds := certified.replayFuel.get o
  runtime := certified.runtimeFuel.get o
  links := certified.linkLimit.get o

/-- Elaborate the configuration of `certified_decide` over `Config.ofOptions`. -/
declare_config_elab elabConfigOver Config

/-- `text` itself with `verbose`, otherwise its first line, cut to 300 characters. -/
def brief (verbose : Bool) (text : String) : String :=
  if verbose then text else
  let line := (text.splitOn "\n").headD text
  if line.length ≤ 300 && line.length == text.length then text
  else (line.take 299).toString ++ "…"

/-- `x` under a heartbeat limit that does not count the heartbeats spent since `start`. -/
private def withoutHeartbeatsSince (start : Nat) (x : TermElabM α) : TermElabM α := do
  let skipped := (← IO.getNumHeartbeats) - start
  withTheReader Core.Context (fun c => { c with initHeartbeats := c.initHeartbeats + skipped }) x

/-- Why `certify` gives the root `root` no total correctness claim: the phase and reason of its rejection
(cut by `brief`) and, with `verbose`, when the rejection is in G (residual) without a residual
statement, `calleeVerdicts` of `rootCallees root`, and why each function of `unlinked` (the
compiled functions of other modules that the root calls and that `linkCallees` did not link) is
not linked. Computing the verdicts certifies every callee, so it runs only when the message is
printed after every route failed. -/
private def explainRejection (root : Name) (unlinked : Array (Name × String))
    (verbose : Bool) (rejection : Rejection) : TermElabM MessageData := do
  let head := m!"certify rejects the root {root}: {rejection.phase}: \
    {brief verbose rejection.reason}"
  unless verbose do return head
  let verdicts ← if rejection.phase == "G (residual)" && rejection.residual?.isNone then
      calleeVerdicts (← rootCallees root)
    else pure #[]
  let callees := if verdicts.isEmpty then "" else
    s!"; on its own, each function of the C file that the root calls: \
      {"; ".intercalate verdicts.toList}"
  let others := if unlinked.isEmpty then "" else
    s!"; not linked into the C file, each function of another module that the root calls: \
      {"; ".intercalate (unlinked.toList.map fun (g, reason) => s!"{g} ({reason})")}"
  return m!"{head}{callees}{others}"

/-- The refinement, the total correctness theorem and the kernel cost of `certify` for the root, or why
there is none (`explainRejection`, or the reason `certify` states no total correctness claim). -/
private def tryRoot (root : Name) (unlinked : Array (Name × String))
    (certify : DecisionM Certified) (verbose : Bool) :
    TermElabM (Except (TermElabM MessageData) (Name × Name × KernelCost)) := do
  match ← certify.run with
  | .error rejection => return .error (explainRejection root unlinked verbose rejection)
  | .ok certified =>
    let some total := certified.total?
      | return .error do
          let reason := certified.totalReason?.getD "no reason given"
          return m!"certify states no level-3 claim for the root {root}: {brief verbose reason}"
    return .ok (certified.refines, total, (StepCost.total certified.costs).kernel)

/--
The statement and proof that the Clight system of the total correctness claim of the call route for the
root `root` (`Tactic.Certify.callsTotal`) is totally correct for the constant `value`, or why
there is none. They are built over the same program and the same call graph as
`root.certified.total` (`Calls.graphAt`, from the recording `root.certified.record` under
`Config.lp64`, as `certify` computes it), with the callee theorems `root.certified.callee.g.computes`,
and `value` in place of the root: the `Computes` theorem of the Clight function of the root for
the result `value` (`Calls.computesTheoremAt`, the derivation of `CallsReturn` on its lowered
body, whose premises the kernel checks by `Eq.refl`, with the Lean values of the callees at the call
nodes), and `Calls.silentTotal`, the proof by `Header.totalCorrect_of_computes_silent` that
`callsTotal` builds too. The three builders take the header functions that `callsTotal` gives
them, `Calls.headerNodes` of the header rows over the input `root.certified.input` (the functions of
`lean.h` whose bodies the lowered file takes from `UIntHeaderClight.definitions`, with the
membership proofs `Closing.Input.lowered_function_mem`), and the instruction nodes
(`Calls.instructionNodes`, the `lean_unsigned_to_nat` of the header of the program, with
`Closing.Input.unsignedToNat_mem`): a call of one is a leaf of the call graph, its `Computes`
theorem at the call node is the theorem of its row (`Calls.headerComputes`), and it is closed under
calls with the functions of the graph. A called identifier that is neither
a definition of the C file nor one of these header functions is described as `callsTotal`
describes it (`calledText`). When `root.certified.input` is at the inline-closure header
(`Calls.inlineInput`), the recording is evaluated under `Config.lp64InlineClosure` and the builders
take the nodes at the dispatcher too (`Calls.dispatcherNodes`), as `callsTotal` does: the
`Computes` theorem is at `EndToEnd.dispatcher` of the program and the claim is
`Calls.dispatcherTotal`.
-/
def callsConstantTotal? (root value : Name) : TermElabM (Except String (Expr × Expr)) := do
  let ns := root ++ `certified
  let recording ← evalRecording (ns ++ `record)
  let inputE := mkConst (ns ++ `input)
  let inline ← Calls.inlineInput (ns ++ `input)
  let (cfg, configName) := if inline then (Config.lp64InlineClosure, ``Config.lp64InlineClosure)
    else (Config.lp64, ``Config.lp64)
  let evaluation ← match evaluate cfg recording with
    | .ok evaluation => pure evaluation
    | .error error => return .error s!"the evaluation of {ns ++ `record} fails: {repr error}"
  let some index := evaluation.definitions.findIdx? (·.declaration.name == root)
    | return .error s!"{root} has no C definition in the evaluation"
  let rows ← CertiLean.Tactic.Header.headerRows
  let programE := mkConst (ns ++ `program)
  let namesNodupE ← Calls.namesNodup inputE
  let headers := (← Calls.headerNodes rows evaluation (Calls.everyIndex evaluation) inputE) ++
    (← Calls.instructionNodes evaluation inputE)
  let (dispatcherHeaders, externals) ← if inline then
      Calls.dispatcherNodes evaluation inputE programE namesNodupE headers
    else pure ([], [])
  let dispatcher := !dispatcherHeaders.isEmpty
  let headers := headers ++ dispatcherHeaders
  let runtime? := if dispatcher then some (mkApp (mkConst ``EndToEnd.dispatcher) programE)
    else none
  let nodes ← match ← Calls.graphAt ns evaluation index
      (calledText rows configName evaluation) headers (leaves := externals.map (·.identifier)) with
    | (nodes, none) => pure nodes
    | (_, some reason) => return .error reason
  let some target := nodes.back? | return .error "the call graph is empty"
  unless target.signature.scalars.isEmpty do return .error s!"the root {root} has parameters"
  let callees := nodes.pop.toList.map fun node => (node.identifier, node)
  let (_, computesValue) ← Calls.computesTheoremAt programE namesNodupE
    { target with name := value } callees headers externals runtime?
  let constant := mkLambda `a .default target.signature.inputType (mkConst value)
  let proof ← if dispatcher then
      Calls.dispatcherTotal evaluation programE namesNodupE target target.functionE constant
        computesValue
    else
      Calls.silentTotal programE target target.functionE constant fun runtime =>
        (mkApp computesValue runtime).headBeta
  return .ok (← inferType proof, proof)

/-- Whether the observation of the root `root`, whose refinement is `refines`, is built by the
call route's builder (`callsConstantTotal?`): `refines` is the call route's `Computes` theorem
`root.certified.computes`, or the environment has that theorem (the call route stated the total correctness
claim, `Tactic.Certify.callsTotal`) and `refines` is neither `EndToEnd.Refines` nor
`EndToEnd.ModuleCallRefines` nor the closure route's `Computes` theorem, refinements whose routes
have builders of their own (such as `ContractCallRefines` of the contract module route). -/
def callsObservation (root refines : Name) : MetaM Bool := do
  let computes := root ++ `certified ++ `computes
  if refines == computes then return true
  if refines == ClosureRoute.computesName root || !(← getEnv).contains computes then
    return false
  let type ← inferType (mkConst refines)
  return !(type.isAppOfArity ``EndToEnd.Refines 5 ||
    type.isAppOfArity ``EndToEnd.ModuleCallRefines 5)

/-- The statement and proof that the Clight system of the total correctness claim of the root `root` is
totally correct for the constant `value` (`Bool.true` or `Bool.false`), built by the builder of
the route whose refinement `refines` is (`callsObservation` for the call route's), or why there is
none. -/
def constantTotal? (root refines : Name) (value : Name) :
    TermElabM (Except String (Expr × Expr)) := do
  if ← callsObservation root refines then
    -- Under the recursion limit of the call route (`addCallsTheorem`): when the environment has
    -- no auxiliary lemma of the closed checks of the claim (`Calls.sharedChecks`), the builder
    -- adds one, which the kernel checks when it is added.
    return ← tryCatchRuntimeEx
        (withOptions (maxRecDepth.set · recordingRecDepth) (callsConstantTotal? root value))
        fun error => return .error (← error.toMessageData.toString)
  if refines == ClosureRoute.computesName root then
    return ← tryCatchRuntimeEx (ClosureRoute.closureConstantTotal? root value) fun error =>
      return .error (← error.toMessageData.toString)
  let refinesE := mkConst refines
  let refinesType ← inferType refinesE
  if refinesType.isAppOfArity ``EndToEnd.Refines 5 then
    let #[programE, functionE, paramsE, codeE, contractE] := refinesType.getAppArgs
      | return .error "unexpected refinement"
    unless contractE.isAppOfArity ``EndToEnd.Fragment.Contract 1 do
      return .error "the refinement's contract is not the contract of a fragment"
    return (← totalTheorem? value [] true programE functionE paramsE codeE contractE.appArg!
      refinesE).map fun s => (s.type, s.value)
  else if refinesType.isAppOfArity ``EndToEnd.ModuleCallRefines 5 then
    return (← moduleTotalTheorem? value [] refinesE).map fun s => (s.type, s.value)
  else
    return .error s!"the refinement {refines} is neither `EndToEnd.Refines` (the scalar route), \
      `EndToEnd.ModuleCallRefines` (the module route) nor the `Computes` theorem of the call \
      route; the observation has no builder for its route"

/-- The theorem `root.observed`: the Clight system of `root.certified.total` is totally correct for
the constant `true`, checked by the kernel; or an error that says whether the certified program
returns `false` instead. The kernel cost of `root.observed` comes with its name. -/
def addObservation (root refines : Name) : TermElabM (Name × KernelCost) := do
  let name := root ++ `observed
  let attempt (value : Name) : TermElabM (Except String (Expr × Expr × KernelCost)) := do
    match ← constantTotal? root refines value with
    | .error reason => return .error reason
    | .ok (type, proof) =>
      -- The kernel checks the observation of a root on the call route under the limit of the
      -- theorems of that route (`addCallsTheorem`).
      let add := if (← callsObservation root refines) ||
          refines == ClosureRoute.computesName root then addCallsTheorem else addTheorem
      tryCatchRuntimeEx
        (do
          let cost ← add name type proof s!"The Clight system of \
            `{root ++ `certified ++ `total}` is totally correct for the constant `{value}` \
            (`certified_decide`, kernel mode)."
          return .ok (type, proof, cost))
        fun error => return .error (← error.toMessageData.toString)
  match ← attempt ``Bool.true with
  | .ok (_, _, cost) => return (name, cost)
  | .error reason =>
    let refuted ← withoutModifyingEnv do
      return (← attempt ``Bool.false) matches .ok _
    if refuted then
      throwError (MessageData.tagged `CertiLean.refuted m!"certified_decide: the proposition is false: \
        the certified program of the root \
        {root} returns false (the kernel checks its level-3 claim for the constant false)")
    throwError "certified_decide: the kernel does not check that the certified program of the root \
      {root} returns true: {reason}"

/-- The cost of the kernel's checks of the theorems of one use of `certified_decide` before its
proof term: those that `certify` adds for the root (`tryRoot`) and `root.observed`
(`addObservation`). The kernel checks of definitions, of the auxiliary lemma of the closed checks
that `root.certified.total` and `root.observed` share on the call and closure routes
(`Calls.sharedChecks`, counted toward the heartbeats of the goal), and the check of the theorem
that the proof term proves, are not counted. -/
structure KernelTime where
  certify : KernelCost
  observation : KernelCost

/-- Link the existing word-conversion supplement only when the file needs it.
The linker's `WordLinked.certificate` covers the same checked recording and lowered unit. -/
private def wordProgram (e : Evaluation) (ok : (Config.lp64InlineClosure.linkWord e).isOk = true) :=
  (okValue (Config.lp64InlineClosure.linkWord e) ok).program

/-- Check linking and replay in a single kernel reduction. Checking the link
separately would assemble and validate the same Clight program twice. -/
private def wordRun (e : Evaluation) (run : Concrete.CheckedProgram →
    Option (Clight.Function × Concrete.Value)) :=
  if ok : (Config.lp64InlineClosure.linkWord e).isOk = true then
    run (wordProgram e ok)
  else none

/-- A successful replay rules out every linker failure. -/
private theorem wordRun_linked (e : Evaluation) (run : Concrete.CheckedProgram →
    Option (Clight.Function × Concrete.Value)) (v : Clight.Function × Concrete.Value)
    (h : wordRun e run = some v) : (Config.lp64InlineClosure.linkWord e).isOk = true := by
  unfold wordRun at h
  split at h
  · assumption
  · contradiction

/-- Recover the execution equation for the very program selected by the linker. -/
private theorem wordRun_execution (e : Evaluation) (run : Concrete.CheckedProgram →
    Option (Clight.Function × Concrete.Value)) (v : Clight.Function × Concrete.Value)
    (h : wordRun e run = some v) : run (wordProgram e (wordRun_linked e run v h)) = some v := by
  simpa only [wordRun, dite_eq_left (wordRun_linked e run v h)] using h

/-- Compare a list with a finite specification by inspecting the expected positions
and the first position past the end. No bound on the list being checked is assumed. -/
theorem eqOfPrefix {α : Type u} {xs ys : List α}
    (h : ∀ i : Fin (ys.length + 1), xs[i.val]? = ys[i.val]?) : xs = ys := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i ≤ ys.length
  · exact h ⟨i, by omega⟩
  have e : xs[ys.length]? = none := (h ⟨ys.length, by omega⟩).trans (by simp)
  have := List.getElem?_eq_none_iff.mp e
  rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-! Project machine-word range elements to their natural or signed values so
the same prefix check can be proved for both possible platform widths. -/
section
open Std.PRange

/-- Unsigned successors exist exactly while the sum fits the platform word. -/
private theorem usizeSuccMany (x : USize) (n : Nat) :
    (UpwardEnumerable.succMany? n x).map USize.toNat =
    if x.toNat + n < 2 ^ System.Platform.numBits then some (x.toNat + n) else none := by
  simp only [UpwardEnumerable.succMany?, ← USize.size_eq_two_pow]
  split <;> rfl

/-- A nonnegative step from a signed word can overflow only at the upper bound. -/
private theorem isizeSuccMany (x : ISize) (n : Nat) :
    (UpwardEnumerable.succMany? n x).map ISize.toInt =
    if x.toInt + n ≤ (2 : Int) ^ (System.Platform.numBits - 1) - 1 then some (x.toInt + n) else none := by
  simp only [UpwardEnumerable.succMany?, ← ISize.toInt_maxValue]
  split
  · rename_i h
    have h1 : x.toInt + n ≤ ISize.maxValue.toInt := h
    rw [ite_eq_left h1, Option.map_some, ISize.toInt_ofIntLE]
  · rename_i h
    have h1 : ¬ x.toInt + n ≤ ISize.maxValue.toInt := h
    rw [ite_eq_right h1]
    rfl

/-- Check an exclusive unsigned endpoint after projection to naturals. -/
private theorem usizeFilterLT (x : Option USize) (y : USize) :
    (x.filter (· < y)).map USize.toNat = (x.map USize.toNat).filter (· < y.toNat) := by
  exact (Option.filter_map (f := USize.toNat) (p := (· < y.toNat))).symm

/-- Check an inclusive unsigned endpoint after projection to naturals. -/
private theorem usizeFilterLE (x : Option USize) (y : USize) :
    (x.filter (· ≤ y)).map USize.toNat = (x.map USize.toNat).filter (· ≤ y.toNat) := by
  exact (Option.filter_map (f := USize.toNat) (p := (· ≤ y.toNat))).symm

/-- An unsigned range with no lower bound starts at zero. -/
private theorem usizeLeast : (UpwardEnumerable.least : USize) = 0 := rfl

/-- Check an exclusive signed endpoint after projection to integers. -/
private theorem isizeFilterLT (x : Option ISize) (y : ISize) :
    (x.filter (· < y)).map ISize.toInt = (x.map ISize.toInt).filter (· < y.toInt) := by
  exact (Option.filter_map (f := ISize.toInt) (p := (· < y.toInt))).symm

/-- Check an inclusive signed endpoint after projection to integers. -/
private theorem isizeFilterLE (x : Option ISize) (y : ISize) :
    (x.filter (· ≤ y)).map ISize.toInt = (x.map ISize.toInt).filter (· ≤ y.toInt) := by
  exact (Option.filter_map (f := ISize.toInt) (p := (· ≤ y.toInt))).symm

/-- A signed range with no lower bound starts at the minimum representable word. -/
private theorem isizeLeast : (UpwardEnumerable.least : ISize) = ISize.minValue := rfl

end

/-- The negative and nonnegative halves together exhaust all bit patterns at either width. -/
private theorem isizeFull (r : Std.Rii ISize) : r.size = 2 ^ System.Platform.numBits := by
  change ((2 : Int) ^ (System.Platform.numBits - 1) - ISize.minValue.toInt).toNat = _
  rw [ISize.toInt_minValue]
  cases System.Platform.numBits_eq with
  | inl h => rw [h]; decide +kernel
  | inr h => rw [h]; decide +kernel

/-- Expose the width in the cardinality of the full unsigned range. -/
private theorem usizeFull (r : Std.Rii USize) : r.size = 2 ^ System.Platform.numBits := by rfl

/-- Build a source proof without materializing long ranges. For platform-dependent
casts, prove the result at both supported word sizes. -/
private def sourceProof (p : Expr) (afterReplay := false) : TermElabM Expr := do
  let goal ← mkFreshExprSyntheticOpaqueMVar p
  let rules ← (observationRules p).mapM fun n => `(Lean.Parser.Tactic.simpLemma| ↓ $(mkIdent n):ident)
  let tac ← `(tactic| (
    first
    | apply eqOfPrefix
      simp only [Std.Rcc.getElem?_toList_eq, Std.Rco.getElem?_toList_eq, Std.Rci.getElem?_toList_eq,
        Std.Roc.getElem?_toList_eq, Std.Roo.getElem?_toList_eq, Std.Roi.getElem?_toList_eq,
        Std.Ric.getElem?_toList_eq, Std.Rio.getElem?_toList_eq, Std.Rii.getElem?_toList_eq]
      decide +kernel
    | rw [String.hash_eq, String.Slice.hash_eq]
      apply congrArg String.hash
      rfl
    | simp only [← USize.toBitVec_inj, USize.toBitVec_neg, USize.toBitVec_ofNat,
        ← ISize.toBitVec_inj, ← Int8.toBitVec_inj, ← Int16.toBitVec_inj,
        ← Int32.toBitVec_inj, ← Int64.toBitVec_inj, ISize.toBitVec_neg, ISize.toBitVec_ofNat,
        Int8.toBitVec_toISize, Int16.toBitVec_toISize, Int32.toBitVec_toISize, Int64.toBitVec_toISize,
        ISize.toBitVec_toInt8, ISize.toBitVec_toInt16, ISize.toBitVec_toInt32, ISize.toBitVec_toInt64]
      cases System.Platform.numBits_eq with
      | inl h => rw [h]; decide +kernel
      | inr h => rw [h]; decide +kernel
    | first
      | apply (List.map_inj_right (f := USize.toNat) (fun _ _ => USize.toNat_inj.mp)).mp
      | apply (List.map_inj_right (f := ISize.toInt) (fun _ _ => ISize.toInt_inj.mp)).mp
      simp only [List.map_cons, List.map_nil]
      apply eqOfPrefix
      simp only [List.getElem?_map,
        Std.Rco.getElem?_toList_eq, Std.Rcc.getElem?_toList_eq, Std.Rci.getElem?_toList_eq,
        Std.Roc.getElem?_toList_eq, Std.Roo.getElem?_toList_eq, Std.Roi.getElem?_toList_eq,
        Std.Rio.getElem?_toList_eq, Std.Ric.getElem?_toList_eq,
        usizeLeast, usizeFilterLT, usizeFilterLE, usizeSuccMany,
        isizeLeast, isizeFilterLT, isizeFilterLE, isizeSuccMany,
        ← USize.toNat_toBitVec, USize.toBitVec_neg, USize.toBitVec_add, USize.toBitVec_ofNat,
        ← ISize.toInt_toBitVec, ISize.toBitVec_neg, ISize.toBitVec_add,
        ISize.toBitVec_minValue, ISize.toBitVec_maxValue, ISize.toBitVec_ofNat]
      cases System.Platform.numBits_eq with
      | inl h => rw [h]; decide +kernel
      | inr h => rw [h]; decide +kernel
    | rfl
    | decide +kernel))
  -- Keep the reduced goal across all alternatives. Backtracking to the original
  -- can force a large allocation even when the reduced decision is false.
  let tac ← `(tactic| (try simp only [usizeFull, isizeFull, $rules,*]) <;> ($tac:tactic))
  -- A closed string calculation can be cheap for the kernel while elaborating
  -- unrelated word rewrites repeatedly unfolds its parser. Preserve fusion and
  -- replay order, and keep every fallback if direct reduction gets stuck.
  let tac ← if !afterReplay && rules.isEmpty &&
      (p.find? fun e => e matches .lit (.strVal _)).isSome then
      `(tactic| first | decide +kernel | ($tac:tactic))
    else pure tac
  -- Replay has already checked the concrete result. For the source equality,
  -- registered cbv lemmas can evaluate abstract operations whose implementation
  -- gets stuck at a platform-dependent word size. Audit the proof as usual.
  let tac ← if afterReplay then `(tactic| first | ($tac:tactic) | cbv) else pure tac
  -- Propagate the reduction failure before error recovery can insert a placeholder.
  let remaining ← Tactic.run goal.mvarId! (Tactic.withoutRecover (Tactic.evalTactic tac))
  unless remaining.isEmpty do throwError "certified_decide: incomplete source proof"
  let proof ← instantiateMVars goal
  let name ← mkAuxLemmaSync [] p proof
  if let .error err ← (auditedAxioms [name]).run then
    throwError "certified_decide: {err.phase}: {err.reason}"
  return mkConst name

/-- The kernel cannot unfold the platform width. Within the portable range a comparison
of two words has the same decision as the comparison of their natural representatives. -/
private theorem portableEq (x y : Nat) (inst : Decidable (USize.ofNat x = USize.ofNat y))
    (hx : x < 2^32) (hy : y < 2^32) :
    decide (x = y) = @decide (USize.ofNat x = USize.ofNat y) inst := by
  rw [decide_eq_decide, ← USize.toNat_inj, USize.toNat_ofNat_of_lt_32 hx,
    USize.toNat_ofNat_of_lt_32 hy]

/-- Change only the Boolean on the right of a checked execution equation. -/
private def transportRun (fn out run eq : Expr) : MetaM Expr := do
  let encode ← withLocalDeclD `b (mkConst ``Bool) fun b => do
    mkLambdaFVars #[b] (← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[fn, mkApp out b]])
  mkEqTrans run (← mkCongrArg encode eq)

/-- Transport the literal execution equation to a portable word comparison. Both the
operands and the observed result must still agree by kernel conversion. -/
private def portableRun (root : Name) (fn out run : Expr) : MetaM Expr := do
  let some body := (← getConstInfo root).value? | return run
  unless body.isAppOfArity ``Decidable.decide 2 do return run
  let some (ty, a, b) := body.appFn!.appArg!.eq? | return run
  unless ty.isConstOf ``USize do return run
  let operand (e : Expr) : MetaM (Option Expr) := withTransparency .all do
    let word ← whnf e
    unless word.isAppOfArity ``USize.ofBitVec 1 do return none
    let bits := word.appArg!
    unless bits.isAppOfArity ``BitVec.ofNat 2 do return none
    return some bits.appArg!
  let some x ← operand a | return run
  let some y ← operand b | return run
  let bound (n : Expr) := do mkDecideProof (← mkLt n (mkNatLit (2^32)))
  let eq := mkApp5 (mkConst ``portableEq) x y body.appArg! (← bound x) (← bound y)
  transportRun fn out run eq

/-- Check one execution equation in the kernel and reuse it for both specifications. The
interpreter only proposes a witness. The right side of the equation is a literal result, not
the Lean decision. The kernel also checks its encoding against the root in the total theorem. -/
private def replayProof (root : Name) (word literals locals : Bool) (rounds runtime : Nat)
    (result : Bool) (spent : IO.Ref (Nat × Array StepCost)) :
    DecisionM (Name × Name × KernelTime) := do
  let ns := root ++ `certified
  let input := mkConst (ns ++ `input)
  let program := if word then mkConst (ns ++ `program)
    else mkApp (mkConst ``Closing.Input.program) input
  let fn := mkApp (mkConst ``Closing.Input.function) input
  let id := mkApp (mkConst ``Closing.Input.identifier) input
  let runtimeE := mkApp (mkConst (if literals then ``Replay.applicationRuntime else ``EndToEnd.dispatcher))
    program
  -- The stack checker bounds its application runtime by its rounds (`Replay.Stack.checked`).
  let stack := literals && !locals
  let handler := mkApp2 (mkConst (if literals then ``Replay.applications else ``Replay.heap)) program
    (mkNatLit (if stack then rounds else runtime))
  let out ← withLocalDeclD `b (mkConst ``Bool) fun b =>
    mkLambdaFVars #[b] (mkApp (mkConst ``Concrete.Value.int)
      (mkApp (mkConst ``UInt8.toUInt32) (mkApp (mkConst ``Bool.toUInt8) b)))
  let args := mkApp (mkConst ``List.nil [0]) (mkConst ``Concrete.Value)
  let observation := toExpr result
  let rhs ← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[fn, mkApp out observation]]
  let start := if locals then
      mkApp4 (mkConst ``Replay.localStart) program (mkConst (ns ++ `evaluation)) id (mkNatLit runtime)
    else mkApp (mkConst ``Concrete.Global.initialMemory)
      (mkApp (mkConst ``Concrete.CheckedProgram.input) program)
  let check := mkApp2 (mkConst ``Replay.checkRounds) runtimeE start
  let totalProof := if locals then mkApp3 (mkConst ``Replay.totalFrom) runtimeE (mkConst ``Bool) start
    else mkApp2 (mkConst ``Replay.total) runtimeE (mkConst ``Bool)
  let lhs := if stack then
      mkAppN (mkConst ``Replay.Stack.check) #[start, program, id, args, mkNatLit rounds]
    else mkAppN check #[program, handler, id, args, mkNatLit rounds]
  let runName := ns ++ `execution
  let mark ← Mark.now
  let proof ← if word then do
      let e := mkConst (ns ++ `evaluation)
      let run ← withLocalDeclD `p (mkConst ``Concrete.CheckedProgram) fun p =>
        mkLambdaFVars #[p] (lhs.replace fun t => if t == program then some p else none)
      let linked := ns ++ `linkedExecution
      let cost ← addCallsTheorem linked (← mkEq (mkApp2 (mkConst ``wordRun) e run) rhs)
        (← mkEqRefl rhs) "Checked assembly of the word header and replay of the linked call."
      let step ← StepCost.since mark "link and replay" [linked] cost
      spent.modify fun (n, costs) => (n, costs.push step)
      let args := #[e, run, rhs.appArg!, mkConst linked]
      let value := mkApp2 (mkConst ``wordProgram) e (mkAppN (mkConst ``wordRun_linked) args)
      addDefinition (ns ++ `program) (mkConst ``Concrete.CheckedProgram) value
        "The checked Clight program with the file's word-conversion header."
      pure (mkAppN (mkConst ``wordRun_execution) args)
    else mkEqRefl rhs
  -- Expose the original checker equation to both consumers. Only the reduction
  -- inside this proof batches steps. The runtime handler keeps its own bound.
  let proof := if stack then
      mkAppN (mkConst ``Replay.Stack.checked)
        #[start, program, id, args, mkNatLit rounds, rhs.appArg!, proof]
    else mkAppN (mkConst ``Replay.checkFrom_of_rounds)
      #[runtimeE, start, program, handler, id, args, mkNatLit rounds, rhs.appArg!, proof]
  let replayCost ← addCallsTheorem runName (← inferType proof) proof
    "Kernel replay of the initialized Clight call, including its runtime operations."
  let add (name : Name) (value run : Expr) := do
    let proof := mkAppN totalProof #[program, handler,
      id, fn, args, mkNatLit (Replay.stepBound rounds), out,
      mkConst ``Source.Claim.boolValue_injective, value, run]
    addCallsTheorem name (← inferType proof) proof
      s!"Every execution of the closed call of `{root}` from the specified entry memory \
        at any call continuation terminates and returns the specified Boolean."
  let total := ns ++ `total
  let observed := root ++ `observed
  let totalCost ← try
      add total (mkConst root) (← portableRun root fn out (mkConst runName))
    catch err =>
      -- Conversion can get stuck on opaque word widths. Keep the checked execution
      -- and transport its result along a separately checked source equality.
      if err.isInterrupt || !result then throw err
      let some body := (← getConstInfo root).value? | throw err
      unless body.isAppOfArity ``Decidable.decide 2 do throw err
      let p := body.appFn!.appArg!
      let proof ← liftM (sourceProof p (afterReplay := true))
      let eq ← mkEqSymm (mkApp3 (mkConst ``decide_eq_true) p body.appArg! proof)
      add total (mkConst root) (← transportRun fn out (mkConst runName) eq)
  let costs := (← spent.get).2
  let certify := (StepCost.total ((costs.push (← StepCost.since mark "replay" [runName] replayCost))
    |>.push (← StepCost.since mark "total" [total] totalCost))).kernel
  let observation ← add observed observation (mkConst runName)
  let _ ← auditedAxioms [total, observed]
  return (total, observed, { certify, observation })

/-- Checked Clight replay of a closed root whose usual routes gave no total claim, or why there is
none: the reason of the first replay (`replayValue`, at `EndToEnd.dispatcher` with the heap
handler) when the stack checker and the replay of the object initializers fail too, a result that
encodes no Boolean, a failed link, or a root with parameters. -/
private def replayRoot? (root recordName : Name) (recording : Recording) (rounds runtime : Nat) :
    DecisionM (Except Failure (Name × Name × KernelTime × Bool)) := do
  if let some reason ← noTotalReason? root then return .error (.noTotal reason)
  let evaluation := evaluate Config.lp64InlineClosure recording
  let .ok e := evaluation | return .error (.link "the pipeline evaluation fails")
  let some index := e.definitions.findIdx? (·.declaration.name == root)
    | return .error (.link s!"{root} has no C definition")
  let some d := e.definitions[index]? | return .error (.link s!"{root} has no C definition")
  unless d.declaration.params.isEmpty do return .error (.parameters root)
  let .ok linked := Config.lp64InlineClosure.linkWord e
    | return .error (.link "the linker rejects the file")
  let p := linked.program
  let id := EmitC.LP64ClightContext.sourceIdentifier d.definition.name
  let initial := Concrete.Global.initialMemory p.input
  -- Nested calls can spend many steps before reaching an application-only
  -- external. Reuse caller rows and charge each step to the single-step bound.
  let (v, literals, locals) ← match replayValue p (Replay.heap p runtime) id [] rounds with
    | .ok v => pure (v, false, false)
    | .error why => match Replay.Stack.check initial p id [] rounds with
      | some (_, v) => pure (v, true, false)
      | none =>
        match Replay.checkRounds (Replay.localStart p e id runtime) p
            (Replay.applications p runtime) id [] rounds with
        | some (_, v) => pure (v, true, true)
        | none => return .error why
  let .int bit := v | return .error .nonBoolean
  unless bit == 0 || bit == 1 do return .error .nonBoolean
  let ns := root ++ `certified
  let spent ← IO.mkRef (0, #[])
  let _ ← checkEvaluation spent root ns true evaluation
  let input ← callsInputOf (mkConst recordName) (mkConst (ns ++ `evaluation))
    (mkConst (ns ++ `valid)) (mkConst (ns ++ `checks)) index true
  addDefinition (ns ++ `input) (mkConst ``Closing.Input) input
    "The root selected from the checked recording for closed Clight execution."
  let word := EmitC.WordBoundary.demanded (e.fileUnit Config.lp64InlineClosure)
  let (total, observed, cost) ←
    replayProof root word literals locals rounds runtime (bit == 1) spent
  return .ok (total, observed, cost, bit == 1)

/-- The array constructors of the replay runtime. At a direct constructor call
on a closed path the arguments are concrete, even if a subsequent read carries
a fallback branch. Only inspect the straight-line prefix of the root. -/
private def buildsArray : Compiler.LCNF.Code .impure → Bool
  | .let d next =>
    match d.value with
    | .fap name _ =>
      [``Array.mkEmpty, ``Array.emptyWithCapacity, ``Array.replicate,
        ``ByteArray.mk, ``ByteArray.emptyWithCapacity].contains name || buildsArray next
    | _ => buildsArray next
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ => buildsArray next
  | _ => false

/-- Symbolic search can expand nested applications or the error branch of
a checked array access. Prefer replay for closed array construction and for
roots allocating closures together with a separate callee. This heuristic
only orders search. Both routes use the same recording. -/
private def preferReplay (root : Name) (recording : Recording) : Bool :=
  let array := recording.localDeclarations.any fun d =>
      d.name == root && match d.value with
        | .code code => buildsArray code
        | .extern _ => false
  let allocates := fun (decl : Compiler.LCNF.Decl .impure) =>
    match decl.value with
    | .code code => Closing.ProjectedLineReady.hasPartialApplication code
    | .extern _ => false
  array || recording.localDeclarations.any (fun d => d.name == root && allocates d) &&
    recording.localDeclarations.any (fun d => !root.isPrefixOf d.name && allocates d)

/-- The total correctness claim, the observation and their kernel costs for the root, from `certify` or
from checked replay (`replayRoot?`, tried first when `preferReplay`), or an error with the reason
of each. -/
private def checkedTotals (cfg : Config) (root : Name) (unlinked : Array (Name × String)) :
    TermElabM (Name × Name × KernelTime) := do
  let before ← saveState
  let start ← IO.getNumHeartbeats
  let (name, recording, general) ← match ← (prepareDeclaration root).run with
    | .ok prepared => pure prepared
    | .error why =>
      before.restore
      throwError m!"certified_decide: {← explainRejection root unlinked cfg.verbose why}"
  let ready ← saveState
  let seen : Verdict.Last.Seen ← IO.mkRef []
  let replay : TermElabM (Except MessageData (Name × Name × KernelTime)) := do
    let attempt ← tryCatchRuntimeEx
      (replayRoot? root name recording cfg.rounds cfg.runtime).run fun err => do
        if err.isInterrupt then throw err
        if err.isMaxHeartbeat then
          throwError "certified_decide: Lean reached the proof checking limit."
        return .ok (.error (.error err.toMessageData))
    match attempt with
    | .ok (.ok (total, observed, cost, result)) =>
      unless result do
        throwError (MessageData.tagged `CertiLean.refuted m!"certified_decide: the proposition is \
          false: the certified program of the root {root} returns false")
      return .ok (total, observed, cost)
    | .ok (.error why) => return .error m!"closed replay of the root: {why}"
    | .error why =>
      return .error m!"closed replay of the root: {why.phase}: {brief cfg.verbose why.reason}"
  let first := preferReplay root recording
  let mut replayed := MessageData.nil
  if first then
    match ← replay with
    | .ok proof => return proof
    | .error why => replayed := m!"\n{why}"
    restoreReusingChecks ready
  let standard (stage : Verdict.Last.Stage) := do
    try tryRoot root unlinked (general stage) cfg.verbose catch e =>
      if e.isInterrupt then throw e
      pure (.error (throw e))
  let observe : Name × Name × KernelCost → TermElabM (Name × Name × KernelTime)
    | (refines, total, certify) => do
      let (observed, observation) ← addObservation root refines
      return (total, observed, { certify, observation })
  match ← standard (.old seen (cells := false)) with
  | .ok result => observe result
  | .error original =>
    unless first do
      restoreReusingChecks ready
      match ← replay with
      | .ok proof => return proof
      | .error why => replayed := m!"\n{why}"
    -- The last passes of the decision, only after the decision and the replay rejected the root,
    -- without the heartbeats since the start.
    if (← seen.get).any (·.holds) then
      restoreReusingChecks ready
      if let .ok result ← withoutHeartbeatsSince start (standard (.passes seen)) then
        return ← observe result
    before.restore
    throwError m!"certified_decide: {← original}{replayed}"

/-- Certify the compiled decision for `q` and use `hr : decide q = decide p`
to conclude the original goal. Both Clight certificates concern the same root. -/
private def proveEquivalent (cfg : Config) (p inst q j hr : Expr) :
    TermElabM (Name × Expr × KernelTime) := do
  let root ← addRoot (mkApp2 (mkConst ``Decidable.decide) q j)
  let (linked, unlinked) ← linkCallees root cfg.links
  try
    let (total, observed, cost) ← checkedTotals cfg root unlinked
    let totalE ← atRuntime (mkConst total)
    let observedE ← atRuntime (mkConst observed)
    let proof ← mkAppOptM ``Source.Claim.TotalCorrect.of_totalCorrect_true
      #[none, none, none, none, none, none, none, none, some p, some inst, some totalE,
        some (mkConst ``Unit.unit), some hr, some observedE]
    return (root, proof, cost)
  finally
    unlinkCallees linked

/-- Keep the exact decision root for clients such as the assembly bridge
whose return-value certificate must mention the original decision by reduction. -/
def proveWithRoot (cfg : Config) (p inst : Expr) : TermElabM (Name × Expr × KernelTime) := do
  let hr ← mkEqRefl (mkApp2 (mkConst ``Decidable.decide) p inst)
  proveEquivalent cfg p inst p inst hr

/-- A partial definition has compiled code but no unfolding equation. Probe only
the value demanded after fusion. Even when reduction is stuck, the source
fallback used by replay can close goals by reflexivity or checked rewrites.
An inconclusive probe leaves the normal certification path available. -/
private def checkPartialSource (p inst : Expr) : TermElabM Unit := do
  -- Limit ordinary reduction to 50 thousand heartbeats, and the fallback to 5000 thousand only
  -- when a partial declaration blocks reduction, within the outer limit. The limit covers the
  -- elaboration and the checks of Lean's `decide +kernel`, which count as the elaboration's, not
  -- the final check of the source proof (`mkAuxLemmaSync`), which has a count of its own and the
  -- kernel's limit of each check, as outside the probe.
  let start ← IO.getNumHeartbeats
  let bound (budget : Nat) (c : Core.Context) :=
    let cap := start - c.initHeartbeats + budget
    { c with maxHeartbeats := if c.maxHeartbeats == 0 then cap else min cap c.maxHeartbeats }
  let some n ← tryCatchRuntimeEx
      (withTheReader Core.Context (bound 50000) do
        blockedOn? (mkApp2 (mkConst ``Decidable.decide) p inst))
      (fun err => if err.isInterrupt then throw err else pure none) | return
  unless ((← getEnv).find? (Compiler.mkUnsafeRecName n)).any (·.isPartial) do return
  let saved ← saveState
  let failed ← tryCatchRuntimeEx (withTheReader Core.Context (bound 5000000) do
    discard <| sourceProof p (afterReplay := true)
    pure false) (fun e => if e.isInterrupt then throw e else pure (!e.isRuntime))
  saved.restore
  if failed then
    throwError (MessageData.tagged `CertiLean.partialSource
      m!"certified_decide: Lean cannot unfold the partial definition `{privateToUserName n}`.\n\
        Use a total definition or rewrite the goal with a proved equation.")

/-- The kernel route. Try a checked simplification first. Keep the original route available
when the simpler source expression compiles to unsupported code. -/
def proveByCertifiedCodeTimed (cfg : Config) (p inst : Expr) : TermElabM (Expr × KernelTime) := do
  let saved ← saveState
  try
    if let some (q, j, hr) ← fuseObservations? p inst then
      return (← proveEquivalent cfg p inst q j hr).2
  catch err =>
    -- An observed false result already refutes the equivalent decision.
    -- Retrying the original would construct the container just to reject it.
    if err.isInterrupt || err.isMaxHeartbeat || err.toMessageData.hasTag (· == `CertiLean.refuted) then
      throw err
    trace[CertiLean.kernel] "container simplification failed: {err.toMessageData}"
  saved.restore
  checkPartialSource p inst
  return (← proveWithRoot cfg p inst).2

/-- The action that restores the current state for the next route. `saved.restore` keeps the name
generator, the `Meta` caches and Core's name-keyed `cache`. The next route reuses the names of the
one before, so the first two are reset; Core's `cache` is not. -/
private def restartPoint : TermElabM (TermElabM Unit) := do
  let saved ← saveState
  let names ← getDeclNGen
  return do
    saved.restore
    setDeclNGen names
    Meta.resetCache

initialize registerTraceClass `CertiLean.decide

/-- Say which route proved the goal, or why one did not: in the trace `CertiLean.decide`, and in a
message with `cfg.verbose`. -/
private def report (cfg : Config) (message : MessageData) : TermElabM Unit := do
  trace[CertiLean.decide] message
  if cfg.verbose then logInfo m!"certified_decide: {message}"

/-- `decide` and `symbolic` record source proofs by direct and symbolic evaluation.
The run and kernel routes use certified C code. -/
inductive Route where
  | decide | run | kernel | symbolic
  deriving BEq, Repr

instance : ToString Route where
  toString
    | .decide => "decide"
    | .symbolic => "symbolic"
    | .run => "run"
    | .kernel => "kernel"

/-- The route of the last proof by `certified_decide` on this branch of the environment. The proof
term does not determine it: Lean gives the kernel decision of a proposition an auxiliary lemma that
the file already has for it, whatever its proof is. -/
initialize lastRoute : EnvExtension (Option Route) ←
  registerEnvExtension (pure none) (asyncMode := .local)

/-- Record `route` as the one that proved the goal, and report it. -/
private def proved (cfg : Config) (route : Route) (message : MessageData) : TermElabM Unit := do
  modifyEnv (lastRoute.setState · (some route))
  report cfg message

/-- Run `tac` and give the route of the last proof that `certified_decide` found in it, or `none`
when it found none there. Proofs before `tac`, and those that the goal mentions, do not count. -/
def routeOf (tac : TacticM Unit) : TacticM (Option Route) := do
  modifyEnv (lastRoute.setState · none)
  tac
  return lastRoute.getState (← getEnv)

/-- A proof of `p` from certified C code: the run route (`runProof`) and, when it gives no proof
(at the heartbeat limit too), the kernel route (`proveByCertifiedCodeTimed`), whose heartbeat
budget does not count the run route's. An error gives the reason of both routes. With
`cfg.verbose`, a proof by the kernel route says why the run route gave none. -/
def proveByCertifiedCode (cfg : Config) (p inst : Expr) : TermElabM Expr := do
  let restart ← restartPoint
  let start ← IO.getNumHeartbeats
  let run ← tryCatchRuntimeEx (runProof p inst cfg.links cfg.rounds cfg.runtime) fun err => do
    if err.isInterrupt || err.toMessageData.hasTag (· == `CertiLean.refuted) then throw err
    if err.isMaxHeartbeat then return .error .heartbeats
    return .error (.error err.toMessageData)
  match run with
  | .ok proof =>
    proved cfg .run "proved from the level-3 claim of the decision function and a checked run of its \
      C code"
    return proof
  | .error why =>
    restart
    let kernel := tryCatchRuntimeEx (return (← proveByCertifiedCodeTimed cfg p inst).1) fun err => do
      let .error ref msg := err | throw err
      if msg.hasTag (fun t => t == `CertiLean.refuted || t == `CertiLean.partialSource) then
        throw err
      let hint := if cfg.verbose then MessageData.nil
        else m!"\nFor details, use `certified_decide +verbose`."
      throw (.error ref m!"{msg}\nthe run route: {why}{hint}")
    let proof ← withoutHeartbeatsSince start kernel
    proved cfg .kernel m!"proved by the kernel route, where the kernel evaluates the decision; the run \
      route: {why}"
    return proof

/-- Check the proof against the original proposition and audit all its dependencies. -/
private def checkDecision (p proof : Expr) (limit : Nat) : TermElabM (Except Failure Expr) := do
  let name ← withOptions (maxHeartbeats.set · limit) (mkAuxLemmaSync [] p proof)
  if let .error why ← (auditedAxioms [name]).run then
    return .error (.error m!"{why.phase}: {why.reason}")
  return .ok (mkConst name)

/-- For `f x = y`, normalize just the input when symbolic evaluation of the full
decision reaches the recursion limit. Congruence gives `f x = f x′`, so the kernel
still has to verify `f x′ = y` by conversion when it checks the proof. -/
private def reduceInput? (p : Expr) : MetaM (Option Expr) := do
  let some (_, lhs, rhs) := p.eq? | return none
  let reduce (e : Expr) : MetaM (Option Expr) := do
    let .app f x := e.consumeMData | return none
    let .step _ h .. ← Lean.Meta.Tactic.Cbv.cbvEntry x | return none
    return some (← mkCongrArg f h)
  if let some h ← reduce lhs then return some h
  let some h ← reduce rhs | return none
  return some (← mkEqSymm h)

/-- A stuck kernel reduction can leave a decision that computes by proved equations.
Use Lean's symbolic call-by-value evaluator on exactly the same decision, charging its
proof and final audit to the unused portion of the first decision's share. -/
private def symbolicDecision? (p inst : Expr) (remaining : Nat) : TermElabM (Option Expr) := do
  if remaining < 1000 then return none
  let start ← allHeartbeats
  let now ← IO.getNumHeartbeats
  let bound (c : Core.Context) :=
    let cap := now - c.initHeartbeats + remaining
    { c with maxHeartbeats := if c.maxHeartbeats == 0 then cap else min cap c.maxHeartbeats }
  tryCatchRuntimeEx (withTheReader Core.Context bound do
    let some proof ← tryCatchRuntimeEx (do
      let decided ← mkEq (mkApp2 (mkConst ``Decidable.decide) p inst) (mkConst ``Bool.true)
      let eq ← mkFreshExprSyntheticOpaqueMVar decided
      Lean.Meta.Tactic.Cbv.cbvDecideGoal eq.mvarId!
      return some (mkApp3 (mkConst ``of_decide_eq_true) p inst (← instantiateMVars eq)))
      (fun err => if err.isMaxRecDepth then reduceInput? p else throw err) | return none
    let context ← readThe Core.Context
    let now ← IO.getNumHeartbeats
    if limitSpent now context then return none
    let .ok proof ← checkDecision p proof (kernelStepLimit now context) | return none
    if (← allHeartbeats) - start > remaining then return none
    return some proof)
    fun err => if err.isInterrupt then throw err else pure none

/-- A direct decision checks the proposition without a compiler certificate. -/
private def directMessage : MessageData :=
  "proved by Lean's kernel decision (`decide +kernel`), with no \
    claim about C code"

/-- Distinguish symbolic proofs from both direct reduction and compiler certificates. -/
private def symbolicMessage : MessageData :=
  "proved by checked symbolic evaluation, with no claim about C code"

/-- Lean's own kernel decision of `p`, the proof of `decide +kernel`: the kernel evaluates
`decide p` while it checks `of_decide_eq_true (Eq.refl true) : p`, in at most `limit` thousand
steps (`0` is no limit). The proof may use no axiom but the standard three. No code is compiled, so
the proof says nothing about C code. -/
private def kernelDecision (p inst : Expr) (limit : Nat) : TermElabM (Except Failure Expr) := do
  let yes := mkConst ``Bool.true
  let decided ← mkEq (mkApp2 (mkConst ``Decidable.decide) p inst) yes
  let eq := mkExpectedPropHint (← mkEqRefl yes) decided
  let proof := mkApp3 (mkConst ``of_decide_eq_true) p inst eq
  tryCatchRuntimeEx (checkDecision p proof limit)
    fun err => do
      if err.isInterrupt then throw err
      if err.isRuntime then return .error (.error err.toMessageData)
      unless ← isKernelLimit err do return .error .notTrue
      -- The kernel's other limit, its recursion depth, does not depend on `limit`.
      let timeout ← (Kernel.Exception.deterministicTimeout.toMessageData {}).toString
      if (← err.toMessageData.toString) == timeout then return .error (.steps limit)
      return .error (.error err.toMessageData)

/-- The limit of the first kernel decision, in the thousands of steps that `maxHeartbeats` counts:
`share` percent of `maxHeartbeats`, and at least one. Where `maxHeartbeats 0` sets no limit, the
routes from C code have none either and may not return, so the first kernel decision has the default
of `maxHeartbeats`. -/
private def firstLimit (share : Nat) (options : Options) : Nat :=
  match maxHeartbeats.get options with
  | 0 => maxHeartbeats.defValue
  | limit => max 1 (limit * min share 100 / 100)

/-- A proof of `p` by the first of these that gives one:
1. Lean's kernel decision within `cfg.share` percent of `maxHeartbeats` (`firstLimit`);
2. the routes from certified C code (`proveByCertifiedCode`), whose heartbeat budget does not count
   the kernel decision's, so that it proves what it proves without the kernel decision;
3. if the compiler routes neither refute `p` nor find a blocking partial definition,
   symbolic decision with the unused share when reduction was stuck, or the kernel
   decision with all of `maxHeartbeats` when the first stopped at its limit.

At `cfg.share = 0` only the routes from certified C code run. An error is that of those routes, with
the limit at which the kernel decision stopped. Each step that gives no proof is reported, also when
a later one gives a proof: `restart` drops the messages logged since the start, so `failed` logs the
earlier failures again. -/
private def prove (cfg : Config) (p inst : Expr) : TermElabM Expr := do
  if cfg.share == 0 then return ← proveByCertifiedCode cfg p inst
  let restart ← restartPoint
  let start ← IO.getNumHeartbeats
  let failures ← IO.mkRef (#[] : Array MessageData)
  let reportFailure (why : MessageData) : TermElabM Unit := do
    -- The trace survives `restart`; the messages do not.
    let earlier ← failures.modifyGet fun all => (all, all.push why)
    if cfg.verbose then
      for failure in earlier do logInfo m!"certified_decide: {failure}"
    report cfg why
  let failed (why : MessageData) : TermElabM Unit := do
    restart
    reportFailure why
  let decision (limit : Nat) : TermElabM (Except Failure Expr) := do
    let result ← kernelDecision p inst limit
    match result with
    | .ok _ => proved cfg .decide directMessage
    | .error why => failed m!"no proof by Lean's kernel decision (`decide +kernel`): {why}"
    return result
  let share := firstLimit cfg.share (← getOptions)
  let initial ← allHeartbeats
  match ← decision share with
  | .ok proof => return proof
  | .error why =>
    let remaining := share * 1000 - ((← allHeartbeats) - initial)
    let codeStart ← IO.getNumHeartbeats
    tryCatchRuntimeEx (withoutHeartbeatsSince start (proveByCertifiedCode cfg p inst)) fun err => do
      let .error ref msg := err | throw err
      if err.isInterrupt ||
          msg.hasTag (fun t => t == `CertiLean.refuted || t == `CertiLean.partialSource) then
        throw err
      if let .notTrue := why then
        -- Defer symbolic evaluation so existing compiler certificates take precedence.
        -- As for the direct decision, compiler work is outside the decision's budget.
        let restore ← restartPoint
        restart
        if let some proof ← withoutHeartbeatsSince codeStart (symbolicDecision? p inst remaining) then
          reportFailure m!"no proof from certified C code:\n{msg}"
          proved cfg .symbolic symbolicMessage
          return proof
        restore
      let .steps first := why | throw err
      let mut why := why
      let all := maxHeartbeats.get (← getOptions)
      if all == 0 || first < all then
        failed m!"no proof from certified C code:\n{msg}"
        match ← decision all with
        | .ok proof => return proof
        | .error last => why := last
      throw (.error ref m!"{msg}\nLean's kernel decision: {why}")

/-- The closed proposition `p` of a goal and its `Decidable` instance, or an error. -/
def goalProposition (expectedType : Expr) : MetaM (Expr × Expr) := do
  let p ← instantiateMVars expectedType
  if p.hasFVar then
    throwError "certified_decide: the proposition has free variables:{indentExpr p}"
  if p.hasMVar then
    throwError "certified_decide: the proposition has metavariables:{indentExpr p}"
  unless (collectLevelParams {} p).params.isEmpty do
    throwError "certified_decide: the proposition is universe polymorphic:{indentExpr p}"
  let inst ← try synthInstance (mkApp (mkConst ``Decidable) p) catch _ =>
    throwError "certified_decide: no Decidable instance for{indentExpr p}"
  return (p, inst)

/-- The configuration of `certified_decide` from its syntax, over the defaults of the set options. -/
def elabConfig (stx : Syntax) : TacticM Config := do
  elabConfigOver stx (Config.ofOptions (← getOptions))

/-- In `+fast` mode, try source rewrites before direct decision for container
observations. This avoids materializing the container when fusion applies. Otherwise
start with direct decision, and reserve the unused share for symbolic evaluation. -/
private def proveFast (cfg : Config) (p inst : Expr) : TermElabM Expr := do
  let rewrite := tryCatchRuntimeEx (sourceProof p) fun err => do
    let .error ref msg := err | throw err
    if cfg.verbose then
      throw (withSourceHint p inst (.error ref m!"certified_decide +fast: {msg}"))
    throw (withSourceHint p inst (.error ref m!"certified_decide +fast: rewriting and kernel \
      reduction do not prove the proposition.\nFor details, use `certified_decide +fast +verbose`."))
  if cfg.share == 0 then return ← rewrite
  let restore ← restartPoint
  let budget := firstLimit cfg.share (← getOptions) * 1000
  let initial ← allHeartbeats
  let remaining : TermElabM Nat := do return budget - ((← allHeartbeats) - initial)
  let direct? : TermElabM (Option Expr) := do
    let steps := (← remaining) / 1000
    if steps == 0 then return none
    let .ok proof ← kernelDecision p inst steps | return none
    proved cfg .decide directMessage
    return some proof
  -- The presence of an observation does not imply its argument matches a rewrite.
  if !(observationRules p).isEmpty then
    return ← tryCatchRuntimeEx rewrite fun err => do
      let .error .. := err | throw err
      if err.isInterrupt || err.isMaxHeartbeat then throw err
      let failed ← restartPoint
      restore
      if let some proof ← direct? then return proof
      failed
      throw err
  if let some proof ← direct? then return proof
  restore
  if let some proof ← symbolicDecision? p inst (← remaining) then
    proved cfg .symbolic symbolicMessage
    return proof
  restore
  rewrite

/--
`certified_decide` proves a closed decidable goal `p`. It takes the first proof that it finds:

1. Lean's kernel decision (`decide +kernel`), within a share of `maxHeartbeats`. This
   is a kernel-checked source proof with no claim about C code.
2. The C code that Lean's compiler emits for the decision of `p`. The C function of the decision
   function of `p` (its fixed-width integer literals as parameters) is certified with total correctness for
   every input, and the kernel checks one run of it on the literals of `p`
   (`EndToEnd.Replay.of_checkRounds`); where that function has no total correctness certificate, the kernel
   evaluates `decide p` in the certificate of the root `decide p`
   (`Source.Claim.TotalCorrect.of_totalCorrect_true`).
3. If direct reduction was stuck, symbolic evaluation with the unused decision share.
   If the first kernel decision hit its limit, direct reduction with all of `maxHeartbeats`.

The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`, except with `+native`.
Options (`Decide.Config`):

* `(share := n)`: the percentage of `maxHeartbeats` for direct and symbolic decision
  (`certified.kernelShare`, 10 by default). Outside `+fast`, zero requires certified C code;
* `+fast`: try direct then symbolic decision before source rewriting. Container observations
  try rewriting first. A zero share uses only rewriting. This mode makes no claim about C code;
* `+verbose`: report the route of the proof and why the routes before it gave none, and the full
  reason of each route on failure. `set_option trace.CertiLean.decide true` reports the routes too;
* `(rounds := n)`, `(runtime := n)`: the replay budgets (`certified.replayFuel`,
  `certified.runtimeFuel`);
* `(links := n)`: the most functions of other modules linked into the C file
  (`certified.linkLimit`);
* `+complete`: also require an x86-64 certificate (`CertiLeanMeta.Decision`);
* `+native`: prove `p` from one run of the executable of CompCert4Lean's x86-64 assembly of that
  C function (`CertiLeanAsm.Native`). A `+native` proof depends on one trusted statement per run,
  the axiom `<root>.native.observed`, beyond `propext`, `Classical.choice` and `Quot.sound`; the
  plain mode and the library keep exactly those three (`audit/Axioms.lean` shows it).
-/
syntax (name := certifiedDecide) "certified_decide" optConfig : tactic

/-- Runs `certified_decide` with the options of `elabConfig`: closes the main goal with the proof
of `p` from `proveFast` under `+fast` and from `prove` otherwise, where `p` and its `Decidable`
instance come from `goalProposition`. A failure of `prove` is rethrown through `withSourceHint`,
which can add the opaque function that blocks the reduction of `decide p`. `+complete` fails here:
it needs the x86-64 certificates of `CertiLeanMeta.Decision`. -/
@[tactic certifiedDecide] def evalCertifiedDecide : Tactic := fun stx => do
  let cfg ← elabConfig stx[1]
  if cfg.complete then
    throwError "certified_decide +complete needs the x86-64 certificates of \
      `CertiLeanMeta.Decision`; import it"
  if cfg.native then
    throwError "certified_decide +native needs the verified compiler and the run of \
      `CertiLeanAsm.Native`; import it"
  closeMainGoalUsing `certified_decide fun expectedType _ => do
    let (p, inst) ← goalProposition expectedType
    if cfg.fast then return ← proveFast cfg p inst
    tryCatchRuntimeEx (prove cfg p inst) fun err => throw (withSourceHint p inst err)

end CertiLean.Tactic.Decide
