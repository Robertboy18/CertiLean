/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.EndToEnd.ReplayApply
public meta import CertiLean.EndToEnd.ReplayStack

public import CertiLean.EndToEnd.ReplayStack
public import CertiLean.Tactic.Decide.Proof
public import CertiLean.Tactic.Decide.Run
public import CertiLean.Tactic.Decide.Source

/-!
# `certified_decide`

`certified_decide` closes a goal `p` that is a closed proposition with a `Decidable p` instance. It
first tries to prove `p` in Lean, and then from the C code that Lean's code generator emits for a
decision procedure. `prove` has the order. If `p` has universe parameters, there is no C code for it
(`requireMonomorphic`), and only the attempts in Lean can prove it.

**The attempts in Lean.** The kernel checks each of these proofs, and they use only the standard
axioms, so they add no trusted item. They say nothing about C code.
* The direct check (`kernelDecision`): the kernel evaluates `decide p`, as in `decide +kernel`.
* Symbolic evaluation (`symbolicDecision`): Lean's evaluator `cbv` computes `decide p` by proved
  equations. So it also evaluates what stops the kernel: definitions by well-founded recursion,
  `while` loops, and the word size of the platform, by cases.
* Rewriting: induction (`invariantDecision`) replaces structural iterations whose initial
  value is a fixed point by that value. Other rules (`rewriting`) avoid building a container
  or prove results about machine words at both word sizes of the platform.

Each has `certified.kernelShare` percent of `maxHeartbeats` for itself (`attemptLimit`), and
symbolic evaluation has all of it where a constant blocks the kernel. If none gives a proof, those
that stopped at their limit run once more with all of `maxHeartbeats`. C code comes after them: the
root route, and then the run route for a goal with a fixed-width integer literal, each with a budget
of its own. A false proposition is refuted in Lean where an attempt can do that. A share of `0`
skips the attempts in Lean and requires certified C code; the run route then comes first.

**The run route.** The decision function `g` of `p` takes the fixed-width integer literals of `p` as
parameters (`Decide.runProof`): `g xs := decide (P xs)` with `P lits` equal to `p` as terms.
`certify` states total correctness for `g` over every input, and the kernel checks a run of the C
function of `g` on the literals of `p` (`Replay.checkRounds … = some (f, out true)`).
`EndToEnd.Replay.of_checkRounds` gives `p`. The kernel evaluates the Clight program and unfolds `g`
once; it does not evaluate `decide p`. The route gives no proof when `p` has no such literal, `g`
has no total correctness claim, or the run fails (stuck, out of rounds or heartbeats, no Boolean
result, rejected by the kernel). A run that returns `false` refutes `p`, and the tactic fails.
`+native` starts in the same way.

**The root route.** The tactic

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
4. closes the goal with `Source.Claim.TotalCorrect.of_totalCorrect_true`. If the observation holds
   for `false` instead, `Source.Claim.TotalCorrect.decide_eq` gives `decide p = false`, which
   refutes `p`.

Here the kernel evaluates `decide p` (or `decide q`) inside `root.certified.total`, and the C
certificate is about the same root. When no route certifies the root, the error gives the reason
of each route. When conversion gets stuck, replay can use a checked source equality to relate the
result to the root. No route uses `native_decide`.

**Options.** `certified_decide +verbose (rounds := 8192)` sets the fields of `Decide.Config`; the
set options `certified.verbose`, `certified.kernelShare`, `certified.replayFuel`,
`certified.runtimeFuel`, `certified.linkLimit` and `certified.timeout` give their defaults.
`+verbose` changes only the messages: the route of a proof (which `set_option
trace.CertiLean.decide true` shows too), why the attempts before it gave none, and on failure the
full reason of each attempt, including, for a rejection in G (residual) without a residual
statement, what `certify` decides for each function of the C file that the lowered Clight body of
the root calls (`calleeVerdicts`). `+fast` uses the
attempts in Lean only, with no claim about C code. `+complete` also requires an x86-64 certificate
and needs `CertiLeanMeta.Decision`.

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

The proof of the root route uses `root.certified.total`, `root.observed` and `root = decide p` by
`rfl`; that of the run route uses `g.certified.total` and `g.certified.run`. A source proof that
uses another axiom than `propext`, `Classical.choice` and `Quot.sound` is no proof
(`auditedAxioms`), and every mode returns its proof through one check of the axioms of the
finished term (`closeGoal`), so the goal depends on at most these three. Nothing is trusted beyond
the kernel, and no axiom for an observed run (the premise `hrun` of
`Source.Claim.TotalCorrect.of_run_true`) is used. The opt-in `+native` of `CertiLeanAsm.Native` is
the one mode that uses such an axiom, one per run, and the check admits no other one there.
-/

public meta section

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
            return s!"certify certifies {callee} on the {certified.fragment} route with total \
              correctness ({total})"
          | none =>
            return s!"certify certifies {callee} on the {certified.fragment} route without a \
              total correctness claim: {certified.totalReason?.getD "no reason given"}")
      fun error => return s!"certify fails on {callee}: {← error.toMessageData.toString}"

register_option certified.verbose : Bool := {
  defValue := false
  descr := "default of `certified_decide +verbose`: report the route of a proof and the full \
    reason of each route on failure"
}

register_option certified.kernelShare : Nat := {
  defValue := 10
  descr := "default of `certified_decide (share := n)`: the percentage of `maxHeartbeats` that \
    each attempt in Lean has for its first try (direct check, symbolic evaluation, rewriting); 0 \
    skips them and leaves only certified C code. Symbolic evaluation has all of `maxHeartbeats` at \
    once where a constant blocks the kernel. An attempt that stops at its limit gets a second try \
    with all of `maxHeartbeats`. A share above 100 counts as 100. With `maxHeartbeats 0` the first \
    try has the default of `maxHeartbeats`, and the second one ten times as much. These limits \
    count steps and allocations; they do not limit wall time or memory."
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

register_option certified.timeout : Nat := {
  defValue := 600
  descr := "default of `certified_decide +native (timeout := n)`: the seconds that each program \
    may run, the assembler, the linker and the executable of the goal"
}

/-- The options of `certified_decide`, as in `certified_decide +verbose (rounds := 8192)`. The set
options `certified.verbose`, `certified.kernelShare`, `certified.replayFuel`,
`certified.runtimeFuel`, `certified.linkLimit` and `certified.timeout` give the defaults
(`Config.ofOptions`). -/
structure Config where
  /-- Try only the attempts in Lean. No C code is compiled. -/
  fast : Bool := false
  /-- Report the route of a proof and why the attempts before it gave none, and on failure the full
  reason of each attempt. Only the messages change. -/
  verbose : Bool := false
  /-- The percentage of `maxHeartbeats` that each attempt in Lean has for its first try
  (`attemptLimit`); `prove` says which ones may have more. `0` requires a proof from certified C
  code. -/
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
  /-- The seconds that each program that `+native` starts may run. The executable of a goal ends by
  itself, as is proved, so only a broken setup reaches the limit. -/
  timeout : Nat := 600

/-- The defaults of `Config` from the set options. -/
def Config.ofOptions (o : Options) : Config where
  verbose := certified.verbose.get o
  share := certified.kernelShare.get o
  rounds := certified.replayFuel.get o
  runtime := certified.runtimeFuel.get o
  links := certified.linkLimit.get o
  timeout := certified.timeout.get o

/-- Elaborate the configuration of `certified_decide` over `Config.ofOptions`. -/
declare_config_elab elabConfigOver Config

/-- `text` itself with `verbose`, otherwise its first line, cut to 300 characters. -/
def brief (verbose : Bool) (text : String) : String :=
  if verbose then text else
  let line := (text.splitOn "\n").headD text
  if line.length ≤ 300 && line.length == text.length then text
  else (line.take 299).toString ++ "…"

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

/-- The refinement and the total correctness theorem of `certify` for the root, or why there is none
(`explainRejection`, or the reason `certify` states no total correctness claim). -/
private def tryRoot (root : Name) (unlinked : Array (Name × String))
    (certify : DecisionM Certified) (verbose : Bool) :
    TermElabM (Except (TermElabM MessageData) (Name × Name)) := do
  match ← certify.run with
  | .error rejection => return .error (explainRejection root unlinked verbose rejection)
  | .ok certified =>
    let some total := certified.total?
      | return .error do
          let reason := certified.totalReason?.getD "no reason given"
          return m!"certify states no total correctness claim for the root {root}: \
            {brief verbose reason}"
    return .ok (certified.refines, total)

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

/-- The theorem `root.observed`, checked by the kernel: the Clight system of `root.certified.total`
is totally correct for the constant `true`, or else for the constant `false`. The Boolean says for
which. When the kernel checks neither, the error has the reason for `true`. -/
def addObservation (root refines : Name) : TermElabM (Name × Bool) := do
  let name := root ++ `observed
  let attempt (value : Name) : TermElabM (Except String Unit) := do
    match ← constantTotal? root refines value with
    | .error reason => return .error reason
    | .ok (type, proof) =>
      -- The kernel checks the observation of a root on the call route under the limit of the
      -- theorems of that route (`addCallsTheorem`).
      let add := if (← callsObservation root refines) ||
          refines == ClosureRoute.computesName root then addCallsTheorem else addTheorem
      tryCatchRuntimeEx
        (do
          let _ ← add name type proof s!"The Clight system of \
            `{root ++ `certified ++ `total}` is totally correct for the constant `{value}` \
            (`certified_decide`, root route)."
          return .ok ())
        fun error => return .error (← error.toMessageData.toString)
  match ← attempt ``Bool.true with
  | .ok _ => return (name, true)
  | .error reason =>
    if (← attempt ``Bool.false) matches .ok _ then return (name, false)
    throwError "certified_decide: the kernel does not check that the certified program of the root \
      {root} returns true: {reason}"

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
    (result : Bool) : DecisionM (Name × Name) := do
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
  let proof ← if word then do
      let e := mkConst (ns ++ `evaluation)
      let run ← withLocalDeclD `p (mkConst ``Concrete.CheckedProgram) fun p =>
        mkLambdaFVars #[p] (lhs.replace fun t => if t == program then some p else none)
      let linked := ns ++ `linkedExecution
      let _ ← addCallsTheorem linked (← mkEq (mkApp2 (mkConst ``wordRun) e run) rhs)
        (← mkEqRefl rhs) "Checked assembly of the word header and replay of the linked call."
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
  let _ ← addCallsTheorem runName (← inferType proof) proof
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
  let _ ← try
      add total (mkConst root) (← portableRun root fn out (mkConst runName))
    catch err =>
      -- No record: conversion can get stuck on opaque word widths. Keep the checked execution
      -- and transport its result along a separately checked source equality.
      if err.isInterrupt || !result then throw err
      let some body := (← getConstInfo root).value? | throw err
      unless body.isAppOfArity ``Decidable.decide 2 do throw err
      let p := body.appFn!.appArg!
      let proof ← match ← liftM (rewriting p (afterReplay := true)) with
        | .ok proof => pure proof
        | .error why => throwError "certified_decide: {why}"
      let eq ← mkEqSymm (mkApp3 (mkConst ``decide_eq_true) p body.appArg! proof)
      add total (mkConst root) (← transportRun fn out (mkConst runName) eq)
  let _ ← add observed observation (mkConst runName)
  -- Replay needs the standard bound for both claims. Only a rejection needs
  -- the individual dependency sets to report the offending claims and axioms.
  unless ← inPhase "A (audit)" (Axioms.standardOnly #[total, observed]) do
    discard <| auditedAxioms [total, observed]
  return (total, observed)

/-- Checked Clight replay of a closed root whose usual routes gave no total claim, or why there is
none: the reason of the first replay (`replayValue`, at `EndToEnd.dispatcher` with the heap
handler) when the stack checker and the replay of the object initializers fail too, a result that
encodes no Boolean, a failed link, or a root with parameters. -/
private def replayRoot? (root recordName : Name) (recording : Recording) (rounds runtime : Nat) :
    DecisionM (Except Failure (Name × Name × Bool)) := do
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
  let (total, observed) ← replayProof root word literals locals rounds runtime (bit == 1)
  return .ok (total, observed, bit == 1)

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

/-- The total correctness claim and the observation for the root, with the Boolean that the root
returns, from `certify` or from checked replay (`replayRoot?`, tried first when `preferReplay`), or
an error with the reason of each. All of them use the check of the evaluation that the first one made
(`reusingChecks`). -/
private def checkedTotals (cfg : Config) (root : Name) (unlinked : Array (Name × String)) :
    TermElabM (Name × Name × Bool) := reusingChecks do
  let before ← saveState
  let start ← IO.getNumHeartbeats
  let (name, recording, general) ← match ← (prepareDeclaration root).run with
    | .ok prepared => pure prepared
    | .error why =>
      before.restore
      throwError m!"certified_decide: {← explainRejection root unlinked cfg.verbose why}"
  let ready ← saveState
  let seen : Verdict.Last.Seen ← IO.mkRef []
  let replay : TermElabM (Except MessageData (Name × Name × Bool)) := do
    let attempt ← tryCatchRuntimeEx
      (replayRoot? root name recording cfg.rounds cfg.runtime).run fun err => do
        if err.isInterrupt then throw err
        if err.isMaxHeartbeat then
          throwError "certified_decide: Lean reached the proof checking limit."
        return .ok (.error (.error err.toMessageData))
    match attempt with
    | .ok (.ok claims) => return .ok claims
    | .ok (.error why) => return .error m!"closed replay of the root: {why}"
    | .error why =>
      return .error m!"closed replay of the root: {why.phase}: {brief cfg.verbose why.reason}"
  let first := preferReplay root recording
  let mut replayed := MessageData.nil
  if first then
    match ← replay with
    | .ok proof => return proof
    | .error why => replayed := m!"\n{why}"
    ready.restore
  let standard (stage : Verdict.Last.Stage) := do
    try tryRoot root unlinked (general stage) cfg.verbose catch e =>
      if e.isInterrupt then throw e
      pure (.error (throw e))
  let observe : Name × Name → TermElabM (Name × Name × Bool)
    | (refines, total) => return (total, ← addObservation root refines)
  match ← standard (.old seen (cells := false)) with
  | .ok result => observe result
  | .error original =>
    unless first do
      ready.restore
      match ← replay with
      | .ok proof => return proof
      | .error why => replayed := m!"\n{why}"
    -- The last passes of the decision, only after the decision and the replay rejected the root,
    -- without the heartbeats since the start.
    if (← seen.get).any (·.holds) then
      ready.restore
      if let .ok result ← withoutHeartbeatsSince start (standard (.passes seen)) then
        return ← observe result
    before.restore
    throwError m!"certified_decide: {← original}{replayed}"

/-- Certify the compiled decision for `q` and use `hr : decide q = decide p` to conclude the
original goal. Both Clight certificates concern the same root. When the root returns `false`, they
prove `decide p = false`, which refutes `p` (`refutation`). -/
private def proveEquivalent (cfg : Config) (p inst q j hr : Expr) :
    TermElabM (Name × Expr) := do
  let root ← addRoot (mkApp2 (mkConst ``Decidable.decide) q j)
  let (linked, unlinked) ← linkCallees root cfg.links
  try
    let (total, observed, result) ← checkedTotals cfg root unlinked
    let totalE ← atRuntime (mkConst total)
    let observedE ← atRuntime (mkConst observed)
    let args := .replicate 8 none ++
      #[some p, some inst, some totalE, some (mkConst ``Unit.unit), some hr]
    if result then
      return (root, ← mkAppOptM ``Source.Claim.TotalCorrect.of_totalCorrect_true
        (args.push observedE))
    let eq ← mkAppOptM ``Source.Claim.TotalCorrect.decide_eq
      (args ++ #[some (mkConst ``Bool.false), some observedE])
    (← refutation (mkApp2 (mkConst ``Decidable.decide) p inst) eq m!"the certified program of the \
      root {root} returns false (the kernel checks the total correctness claim for the constant \
      false)").throw
  finally
    unlinkCallees linked

/-- Keep the exact decision root for clients such as the assembly bridge
whose return-value certificate must mention the original decision by reduction. -/
def proveWithRoot (cfg : Config) (p inst : Expr) : TermElabM (Name × Expr) := do
  requireMonomorphic p
  let hr ← mkEqRefl (mkApp2 (mkConst ``Decidable.decide) p inst)
  proveEquivalent cfg p inst p inst hr

/-- The error for a decision that waits for the partial definition `n`: its C code runs, but no
proof relates the result to a value that Lean cannot unfold. -/
private def partialSource (n : Name) : MessageData :=
  .tagged `CertiLean.partialSource
    m!"certified_decide: Lean cannot unfold the partial definition `{.ofConstName n}`; use a \
      total definition or rewrite the goal with a proved equation"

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
  -- No record: a probe that ends without an answer leaves the normal path.
  let .blocked n .partialDefinition ← tryCatchRuntimeEx
      (withTheReader Core.Context (bound 50000) do
        stopOf whnf 50 (mkApp2 (mkConst ``Decidable.decide) p inst))
      (fun err => if err.isInterrupt then throw err else pure .unknown) | return
  let saved ← saveState
  -- No record: an error is a failed proof here, and after a limit the normal path goes on.
  let failed ← tryCatchRuntimeEx (withTheReader Core.Context (bound 5000000) do
    return (← rewriting p (afterReplay := true)) matches .error _)
    fun e => if e.isInterrupt then throw e else pure (!e.isRuntime)
  saved.restore
  if failed then throwError partialSource n

/-- The root route. Try a checked simplification first. Keep the original route available
when the simpler source expression compiles to unsupported code. `guard` runs before the root of `p`
itself is compiled: by default, it stops at a partial definition that blocks the decision. -/
private def proveByRoot (cfg : Config) (p inst : Expr)
    (guard : TermElabM Unit := checkPartialSource p inst) : TermElabM Expr := do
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
  guard
  return (← proveWithRoot cfg p inst).2

/-- The action that restores the current state for the next attempt, which reuses the names of the
one before. `saved.restore` keeps the name generator, the caches of `Meta`, and Core's cache of the
types and values of constants. All of these can hold such names, so they are reset too. -/
def restartPoint : TermElabM (TermElabM Unit) := do
  let saved ← saveState
  let names ← getDeclNGen
  return do
    saved.restore
    modifyEnv id -- A change of the environment empties Core's cache.
    setDeclNGen names
    Meta.resetCache

initialize registerTraceClass `CertiLean.decide

/-- Say which route proved the goal, or why one did not: in the trace `CertiLean.decide`, and in a
message with `cfg.verbose`. -/
private def report (cfg : Config) (message : MessageData) : TermElabM Unit := do
  trace[CertiLean.decide] message
  if cfg.verbose then logInfo m!"certified_decide: {message}"

/-- How `certified_decide` proved a goal. `decide`, `symbolic` and `rewriting` are proofs in Lean,
by the kernel's evaluation, by symbolic evaluation and by rewriting; `run` and `root` use
certified C code. -/
inductive Route where
  | decide | symbolic | rewriting | run | root
  deriving BEq, Repr

instance : ToString Route where
  toString
    | .decide => "decide"
    | .symbolic => "symbolic"
    | .rewriting => "rewriting"
    | .run => "run"
    | .root => "root"

/-- The route of the last proof by `certified_decide` on this branch of the environment. The proof
term does not name it: a direct and a symbolic proof are both one auxiliary lemma. -/
initialize lastRoute : EnvExtension (Option Route) ←
  registerEnvExtension (pure none) (asyncMode := .local)

/-- A proof of the goal, with its route and the message that reports it. -/
structure Found where
  proof : Expr
  route : Route
  message : MessageData

/-- The proof `found`, after recording its route and reporting it. -/
private def Found.accept (found : Found) (cfg : Config) : TermElabM Expr := do
  modifyEnv (lastRoute.setState · (some found.route))
  report cfg found.message
  return found.proof

/-- Run `tac` and give the route of the last proof that `certified_decide` found in it, or `none`
when it found none there. Proofs before `tac`, and those that the goal mentions, do not count. -/
def routeOf (tac : TacticM Unit) : TacticM (Option Route) := do
  modifyEnv (lastRoute.setState · none)
  tac
  return lastRoute.getState (← getEnv)

/-- The result of the run route with this proof. -/
private def byRun (proof : Expr) : Found where
  proof
  route := .run
  message := "proved from the total correctness claim of the decision function and a checked run \
    of its C code"

/-- The message of a proof by the root route. -/
private def byRoot : String :=
  "proved by the root route: the certified C code of the whole decision returns `true`, which the \
    kernel checks by evaluating the decision"

/-- A proof of `p` from certified C code, for `(share := 0)`: the run route (`runProof`) and, when
it gives no proof (at the heartbeat limit too), the root route (`proveByRoot`), whose heartbeat
budget does not count the run route's. An error gives the reason of both routes, and so does the
message of a proof by the root route. -/
def proveByCertifiedCode (cfg : Config) (p inst : Expr) : TermElabM Found := do
  requireMonomorphic p
  let restart ← restartPoint
  let start ← IO.getNumHeartbeats
  let run ← tryCatchRuntimeEx (runProof p inst cfg.links cfg.rounds cfg.runtime) fun err => do
    if err.isInterrupt then throw err
    if err.isMaxHeartbeat then return .error .heartbeats
    return .error (.error err.toMessageData)
  match run with
  | .ok proof => return byRun proof
  | .error why =>
    if why matches .refuted _ then why.throw
    restart
    let viaRoot := tryCatchRuntimeEx (proveByRoot cfg p inst)
      fun err => do
        let .error ref msg := err | throw err
        if msg.hasTag (fun t => t == `CertiLean.refuted || t == `CertiLean.partialSource) then
          throw err
        let hint := if cfg.verbose then MessageData.nil
          else m!"\nFor details, use `certified_decide +verbose`."
        throw (.error ref m!"{msg}\nthe run route: {why}{hint}")
    return {
      proof := ← withoutHeartbeatsSince start viaRoot
      route := .root
      message := m!"{byRoot}; the run route: {why}" }

/-- The budget of an attempt in Lean, in the thousands that `maxHeartbeats` counts: `share` percent
of `maxHeartbeats`, and at least one. Where `maxHeartbeats 0` sets no limit, the routes from
C code have none either and may not return, so the attempts have the default of `maxHeartbeats`. -/
private def attemptLimit (share : Nat) (options : Options) : Nat :=
  match maxHeartbeats.get options with
  | 0 => maxHeartbeats.defValue
  | limit => max 1 (limit * min share 100 / 100)

/-- These equations have direct rewrite proofs before symbolic evaluation unfolds
the decision. Compare a range at the positions of the expected list, expose
the cardinality of a full word range, check signed word conversions at both
platform widths and compare string hashes by congruence. -/
private def rewriteEquationFirst (p : Expr) : Bool := Id.run do
  let word (e : Expr) :=
    if let some (a, _, _, _) := e.app4? ``Std.Rii.size then
      a.isConstOf ``ISize || a.isConstOf ``USize
    else e.getAppFn.constName?.any fun n =>
      #[``ISize.toInt8, ``ISize.toInt16, ``ISize.toInt32, ``ISize.toInt64,
        ``Int8.toISize, ``Int16.toISize, ``Int32.toISize, ``Int64.toISize].contains n
  let p := p.consumeMData
  -- A word can have distinct values on the two supported platforms.
  if let some (a, b) := p.app2? ``Or then
    let wordEq (e : Expr) := e.consumeMData.eq?.any fun (_, l, r) =>
      word l.consumeMData || word r.consumeMData
    return wordEq a && wordEq b
  let some (_, lhs, rhs) := p.eq? | return false
  let lhs := lhs.consumeMData
  let rhs := rhs.consumeMData
  if let some (a, _, _) := lhs.app3? ``Hashable.hash then
    let some (b, _, _) := rhs.app3? ``Hashable.hash | return false
    return (a.isConstOf ``String && b.isConstOf ``String.Slice) ||
           (b.isConstOf ``String && a.isConstOf ``String.Slice)
  if word lhs || word rhs then return true
  let range := lhs.getAppFn.constName?.any fun n =>
    #[``Std.Rcc.toList, ``Std.Rco.toList, ``Std.Rci.toList, ``Std.Roc.toList, ``Std.Roo.toList,
      ``Std.Roi.toList, ``Std.Ric.toList, ``Std.Rio.toList, ``Std.Rii.toList].contains n
  unless range do return false
  let some (a, xs) := rhs.listLit? | return false
  -- A fixed-width empty range already stops at its first comparison.
  return !xs.isEmpty || a.isConstOf ``ISize || a.isConstOf ``USize

/-- A proof of `p` by the first of these attempts that gives one:
1. induction on a literal iteration count when the step preserves the initial value, then
   rewriting (`rewriting`), first when an observation rule can avoid building a container
   (`observationRules`), a large array equation can be compared on lists
   (`preferArrayEquality`), or an equation has a specialized rewrite (`rewriteEquationFirst`);
2. the direct check (`kernelDecision`);
3. symbolic evaluation (`symbolicDecision`), with all of `maxHeartbeats` unless the direct check
   stopped at its limit: where a constant blocks the kernel, no limit lets the kernel prove `p`;
4. rewriting, if it has not run;
5. those of 1 to 4 that stopped at their limit (`Failure.limited`), the direct check first, with all
   of `maxHeartbeats`;
6. certified C code by the root route (`proveByRoot`), unless `cfg.fast`;
7. certified C code by the run route (`runProof`), unless `cfg.fast`, when `p` has a fixed-width
   integer literal. Here the kernel does not evaluate the decision, so nothing in it can stop it.

Every other attempt in 1 to 4 has the budget `attemptLimit cfg.share` for itself (`withBudget`), and
no attempt counts the heartbeats of those before it, so that none is skipped since another reached
its limit. An attempt that refutes `p` ends the search with an error. When the evaluation waits for
a partial definition and no attempt in Lean ends at its limit, the root route of C code stops there
(`partialSource`) and the run route does not start. With `maxHeartbeats 0`, the attempts in 5 have
ten times the default of `maxHeartbeats`. Only the direct check has no limit then; it may not
return, so it comes last. At `cfg.share = 0` only certified C code is tried
(`proveByCertifiedCode`).

When no attempt gives a proof, the error has a line for each, or its full reason with `cfg.verbose`.
The reasons of the attempts before a proof are in the trace `CertiLean.decide`, and in messages with
`cfg.verbose`. -/
private def prove (cfg : Config) (p inst : Expr) : TermElabM Expr := do
  if cfg.share == 0 then
    if cfg.fast then
      throwError "certified_decide: `+fast` tries no C code, and `(share := 0)` tries nothing else"
    return ← tryCatchRuntimeEx (do (← proveByCertifiedCode cfg p inst).accept cfg)
      fun err => throw (withSourceHint p inst err)
  let restart ← restartPoint
  let start ← IO.getNumHeartbeats
  let failures ← IO.mkRef (#[] : Array (String × Failure))
  let attempt (name : String) (x : TermElabM (Except Failure Found)) : TermElabM (Option Expr) := do
    let result ← tryCatchRuntimeEx (withoutHeartbeatsSince start x) fun err => do
      if err.isInterrupt || err.toMessageData.hasTag (· == `CertiLean.refuted) then throw err
      return .error (.error err.toMessageData)
    match result with
    | .ok found =>
      if cfg.verbose then
        for (name, why) in ← failures.get do logInfo m!"certified_decide: {name}: {why}"
      return some (← found.accept cfg)
    | .error why =>
      restart
      if why matches .refuted _ then why.throw
      trace[CertiLean.decide] "{name}: {why}"
      failures.modify (·.push (name, why))
      return none
  let direct (limit : Nat) := attempt "direct check" do
    return (← withBudget limit (kernelDecision p inst)).map ({
      proof := ·, route := .decide
      message :=
        "proved by Lean's kernel decision (`decide +kernel`), with no claim about C code" })
  let symbolic (limit : Nat) := attempt "symbolic evaluation" do
    let atWordSizes := (← failures.get).any (·.2 matches .blocked _ .wordSize)
    return (← withBudget limit (symbolicDecision p inst atWordSizes)).map ({
      proof := ·, route := .symbolic
      message := "proved by checked symbolic evaluation, with no claim about C code" })
  let rewriting (limit : Nat) := attempt "rewriting" do
    return (← withBudget limit (rewriting p)).map ({
      proof := ·, route := .rewriting
      message := "proved by rewriting, with no claim about C code" })
  let options ← getOptions
  let share := attemptLimit cfg.share options
  let all := maxHeartbeats.get options
  let most := if all == 0 then 10 * maxHeartbeats.defValue else all
  let limited : TermElabM Bool := return (← failures.get).back?.any (·.2.limited)
  let again ← IO.mkRef (#[] : Array (TermElabM (Option Expr)))
  -- Run `x` within `limit`. If it stops there, it runs again within `most`, after the others.
  let first (x : Nat → TermElabM (Option Expr)) (limit : Nat) : TermElabM (Option Expr) := do
    if let some proof ← x limit then return some proof
    if limit < most && (← limited) then again.modify (·.push (x most))
    return none
  -- A failed induction probe is silent. Restore its temporary equations
  -- before attempting the ordinary decision on the original goal.
  if let some e := iteration? (← getEnv) p then
    let result ← tryCatchRuntimeEx
      (withoutHeartbeatsSince start (withBudget share (invariantDecision p e))) fun err => do
        if err.isInterrupt then throw err
        return .error (.error err.toMessageData)
    match result with
    | .ok proof =>
      return ← Found.accept {
        proof, route := .rewriting
        message := "proved by induction on the iteration count, with no claim about C code" } cfg
    | .error why =>
      restart
      if why matches .refuted _ then why.throw
  let rewritingFirst := rewriteEquationFirst p || preferArrayEquality p || !(observationRules p).isEmpty
  if rewritingFirst then
    if let some proof ← first rewriting share then return proof
  if let some proof ← direct share then return proof
  let directLimited ← limited
  let budget := if directLimited then share else attemptLimit 100 options
  if let some proof ← first symbolic budget then return proof
  unless rewritingFirst do
    if let some proof ← first rewriting share then return proof
  if directLimited && share < all then
    if let some proof ← direct all then return proof
  for x in ← again.get do
    if let some proof ← x then return proof
  unless cfg.fast do
    -- The last try of each attempt in Lean answers the question of `checkPartialSource`.
    let last := (← failures.get).toList.reverse.eraseDupsBy (·.1 == ·.1)
    let blocking? := if last.any fun (_, why) => why.limited || why matches .depth _ then none
      else last.findSome? fun
        | (_, .blocked n .partialDefinition) => some n
        | _ => none
    let guard := if let some n := blocking? then throwError partialSource n else pure ()
    if let some proof ← attempt "C" do
        return .ok {
          proof := ← proveByRoot cfg p inst guard
          route := .root
          message := byRoot } then
      return proof
    unless blocking?.isSome || p.hasLevelParam || (literalsOf p).isEmpty do
      if let some proof ← attempt "C, with the literals as parameters" do
          return (← runProof p inst cfg.links cfg.rounds cfg.runtime).map byRun then
        return proof
  if all == 0 && directLimited then
    if let some proof ← direct 0 then return proof
  let mode := if cfg.fast then "certified_decide +fast" else "certified_decide"
  let reasons := (← failures.get).toList.map fun (name, why) =>
    m!"\n  {name}: {if cfg.verbose then why.toMessageData else why.brief}"
  let hint := if cfg.verbose then MessageData.nil
    else m!"\nFor the full reasons, use `{mode} +verbose`."
  throwError m!"{mode} could not prove `{p}`.{MessageData.joinSep reasons .nil}{hint}"

/-- The configuration of `certified_decide` from its syntax, over the defaults of the set options. -/
def elabConfig (stx : Syntax) : TacticM Config := do
  elabConfigOver stx (Config.ofOptions (← getOptions))

/--
`certified_decide` proves a closed decidable goal `p`. If `p` has universe parameters, only step 1
can prove it. The tactic takes the first proof that it finds:

1. In Lean, with no claim about C code. The kernel evaluates the decision of `p`, as
   `decide +kernel` does; symbolic evaluation (`cbv`) computes it by proved equations; or rewriting
   proves `p`. A goal about the size or the members of a list or an array, with `all` or `any`,
   or with a comparison `a == a` starts with rewriting. For large array literals and generated
   arrays the tactic first tries to compare their elements as lists. Other equations that
   start with rewriting include those comparing a range's
   `toList` with a nonempty list literal or a machine-word range's `toList` with `[]`, comparing
   the hashes of a string and a slice, or involving the size of a full machine-word range
   or a conversion between `ISize` and a fixed-width signed integer. A disjunction of
   two such word equations also starts with rewriting. Each attempt has a share of
   `maxHeartbeats` and a second try with all of it if it stopped at its limit.
2. From the C code that Lean's compiler emits for the decision of `p`: the C function has a total
   correctness certificate in which the kernel evaluates `decide p`
   (`Source.Claim.TotalCorrect.of_totalCorrect_true`). If that fails and `p` has a fixed-width
   integer literal, the C function of the decision function of `p`, with its literals as parameters,
   is certified with total correctness for every input, and the kernel checks one run of it on the
   literals (`EndToEnd.Replay.of_checkRounds`).

It fails as soon as one of these shows that `p` is false. When none gives a proof, the error says
for each where it stopped. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`,
except with `+native`. If everything stops at its limit, a call takes about 5.3 times
`maxHeartbeats`, 6.3 times with a fixed-width integer literal in `p`, 3.3 times with `+fast`, and 3
times with `(share := 0)`, besides the kernel checks of step 2. The rest of the proof keeps its own
heartbeats, and a call obeys a `set_option maxHeartbeats n in` before it. Options
(`Decide.Config`):

* `(share := n)`: the percentage of `maxHeartbeats` for the first try of each attempt of step 1
  (`certified.kernelShare`, 10 by default). Symbolic evaluation has all of it at once where a
  constant blocks the kernel, such as a function by well-founded recursion. `0` skips step 1 and
  requires certified C code, with the two parts of step 2 in the other order;
* `+fast`: skip step 2, so the proof makes no claim about C code;
* `+verbose`: report the route of the proof and why the attempts before it gave none, and the full
  reason of each attempt on failure. `set_option trace.CertiLean.decide true` reports the routes
  too;
* `(rounds := n)`, `(runtime := n)`: the replay budgets (`certified.replayFuel`,
  `certified.runtimeFuel`);
* `(links := n)`: the most functions of other modules linked into the C file
  (`certified.linkLimit`);
* `+complete`: also require an x86-64 certificate (`CertiLeanMeta.Decision`);
* `+native`: prove `p` from one run of the executable of CompCert4Lean's x86-64 assembly of that
  C function (`CertiLeanAsm.Native`). A `+native` proof depends on one trusted statement per run,
  the axiom `<root>.native.observed`, beyond `propext`, `Classical.choice` and `Quot.sound`. A proof
  in any other mode depends on at most those three. Each mode checks this on the finished proof
  (`closeGoal`);
* `(timeout := n)`: the seconds that each program of `+native` may run (`certified.timeout`, 600 by
  default).
-/
syntax (name := certifiedDecide) "certified_decide" optConfig : tactic

/-- Runs `certified_decide` with the options of `elabConfig`: closes the main goal (`closeGoal`)
with the proof from `prove`. `+complete` fails here: it needs the x86-64 certificates of
`CertiLeanMeta.Decision`. -/
@[tactic certifiedDecide] def evalCertifiedDecide : Tactic := fun stx => do
  let cfg ← elabConfig stx[1]
  if cfg.complete then
    throwError "certified_decide +complete needs the x86-64 certificates of \
      `CertiLeanMeta.Decision`; import it"
  if cfg.native then
    throwError "certified_decide +native needs the verified compiler and the run of \
      `CertiLeanAsm.Native`; import it"
  closeGoal fun p inst => return (← prove cfg p inst, [])

end CertiLean.Tactic.Decide
