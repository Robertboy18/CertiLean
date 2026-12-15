/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Decide
import CertiLean.Tactic.Certify.Declaration

/-!
# `certified_decide`

`certified_decide` closes a goal `p` that is a closed proposition with a `Decidable p` instance,
from the C code that Lean's code generator emits for the decision procedure. It

1. adds the root `<decl>.certified_decide_<n> : Bool := decide p` and compiles it at once, with
   closed-term extraction off (`compiler.extract_closed false`), so that the recorded impure LCNF
   body, the C file and its Clight program compute `decide p` in the body of the root instead of
   reading a `_closed` constant that the module initializer computes;
2. certifies the root with `certify`'s library entry point `Tactic.Certify.certifyDeclaration`,
   the function behind `certilean` and the executable `certify`, and requires its level-(3)
   claim `root.certified.total` (`Source.Claim.TotalCorrect` over `Source.Claim.clightSystem`);
3. proves the observation: the same Clight system is totally correct for the constant function
   `true` (`root.observed`), and
4. closes the goal with `Source.Claim.TotalCorrect.of_totalCorrect_true`.

When `certify` rejects the root, or states no level-(3) claim for it, the tactic fails with
`certify`'s phase and reason; it never falls back to `decide` or `native_decide`. When the
rejection is in G (residual) without a residual statement (a hole of the witness search of the body
validator, before the kernel evaluation), the message also says, for each function of the C file
that the lowered Clight body of the root calls, what `certify` decides for that function on its own
(`calleeVerdicts`): the phase and reason of its rejection, or its route and whether it states a
level-(3) claim.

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
passes. The same builder serves a root whose level-(3) claim is the call route's while its
refinement is of a route with no observation builder of its own, such as the contract module
route's for a root whose callees compare `Nat`s at the dispatcher (`callsObservation`). So the goals of the kernel mode are those whose root `certify` certifies at level (3) on
the scalar route (a call-free body, which includes a root the compiler folds to a constant), on
the module route, or on the call route (a body that calls functions of the C file, such as a
`@[noinline]` function on `Bool` or `UInt8` whose body is a straight-line Clight body, and
functions of `lean.h` with a header row, such as the equality and the arithmetic of `UInt8` and
`UInt32` on its result). A call of a function of `lean.h` without a header row
(`lean_uint64_mix_hash`, `lean_unsigned_to_nat`) or a callee whose body has a statement outside the
statements the call route certifies (as a self-recursive function: a self call, which the call route
does not take) is not certified by the call route, and `certified_decide` rejects its goal with
`certify`'s reason, which names the callee.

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
extraction off, as for the root) and Lean's IR compilation, and keeps it when that stored
declaration has its body, the compilation adds no mono-phase declaration other than the stored ones,
and the impure signature of `g` is the one that its module stores; otherwise the environment is
unchanged and the rejection of the root says why `g` is not linked. The recording of the root and
its C file then define `g`, and `certify` certifies `g` with the root as a function of the C file
(on the call route, by its `Computes` theorem `root.certified.callee.g.computes` at the call nodes).
So the level-(3) claim is about the C file of the root with the bodies of the linked functions that
the passes after `saveMono` of the current environment compute from the mono-phase declarations that
their modules store. No check compares these bodies with the impure bodies or the C code that the
module of `g` compiled (an `.olean` stores no impure body, and a `@[cpass]` declaration can change
the impure passes), so the claim says nothing about the object code of the module of `g`. The proof
of the goal does not depend on this: the kernel checks it whatever the bodies are. After the proof,
and after a rejection, `unlinkCallees` removes the linked declarations, so that the C file and the
`.olean` of the module of the goal do not define the functions of other modules.

The proof uses `root.certified.total`, `root.observed` and `root = decide p` by `rfl`, so its axioms
are those of the two theorems (`propext`, `Classical.choice` and `Quot.sound`, which `certify`
audits). Nothing is trusted beyond the kernel. There is no native mode, and no axiom for an
observed run (the premise `hrun` of `Source.Claim.TotalCorrect.of_run_true`) is used.
-/

namespace CertiLean.Tactic.Decide

open Lean Meta Elab Tactic
open CertiLean.EndToEnd
open CertiLean.Tactic.Certify

/-- The root `<decl>.certified_decide_<n> : Bool := @decide p inst`, compiled at once (not
postponed, so that `certify` finds its impure LCNF body) and without closed-term extraction. -/
def addRoot (p inst : Expr) : MetaM Name := do
  let name ← mkAuxDeclName `certified_decide
  let decl := Declaration.defnDecl {
    name, levelParams := [], type := mkConst ``Bool
    value := mkApp2 (mkConst ``Decidable.decide) p inst
    hints := .abbrev, safety := .safe }
  try
    withOptions (Elab.async.set · false) do
    withOptions (Compiler.compiler.postponeCompile.set · false) do
    withOptions (Compiler.LCNF.compiler.extract_closed.set · false) do
      addAndCompile decl
  catch error =>
    throwError "certified_decide: the root {name} does not compile: {error.toMessageData}"
  return name

/-! ### Functions of other modules

The C file of a module defines the functions that the module compiles and declares the compiled
functions of other modules that they call as external functions, whose calls the routes of
`certify` do not certify without a header row. `linkCallees` compiles each compiled
function of another module that the root calls from the mono-phase declaration that its module
stores (`linkCallee`), so that it is a local declaration: the recording of the root
(`root.certified.record`) and its C file define it, and `certify` certifies it with the root as a
function of the C file (on the call route, by its `Computes` theorem
`root.certified.callee.g.computes` at the call nodes of the root). After the proof,
`unlinkCallees` removes the linked declarations, so that the C file and the `.olean` of the module
do not define the functions of other modules. -/

/-- The compiled functions of other modules that the impure LCNF declarations of `names` call,
directly or through the local declarations that they call: the signatures that
`Lean.Compiler.LCNF.collectUsedDecls` finds for no local declaration, in the order in which it
finds them, without the `@[extern]` functions (whose C code is a function of `lean.h` or of the
runtime, which a header row describes). -/
def otherModuleCallees (names : Array Name) : CoreM (Array Name) := do
  let (_, signatures) ← Compiler.LCNF.collectUsedDecls names
  let env ← getEnv
  return signatures.filterMap fun signature =>
    if isExtern env signature.name then none else some signature.name

/-- The declarations that one compilation of `linkCallee` added to the environment. -/
structure Linked where
  /-- The compiled function of another module that was linked (for an IR wrapper `f._boxed`,
  the wrapper, linked with `f`). -/
  callee : Name
  /-- The names of the local LCNF declarations (of the base, mono and impure phases) that the
  compilation added. -/
  declarations : Array Name
  /-- The names of the local IR declarations that the compilation added. -/
  ir : Array Name

/-- The keys of `after` that are not keys of `before`. -/
def newKeys {α : Type} (before after : PersistentHashMap Name α) : Array Name :=
  after.foldl (init := #[]) fun keys key _ => if before.contains key then keys else keys.push key

/-- The passes of `manager` that follow `saveMono`, the end of the mono phase, in their order: the
rest of `monoPassesNoLambda` (closed-term extraction and `toImpure` among them) and
`impurePasses`; or why there are none (`monoPassesNoLambda` has no pass `saveMono`). -/
def passesAfterMono (manager : Compiler.LCNF.PassManager) :
    Except String (Array Compiler.LCNF.Pass) := do
  let some index := manager.monoPassesNoLambda.findIdx? (·.name == `saveMono)
    | throw "the pass manager of the environment has no pass `saveMono`"
  return manager.monoPassesNoLambda.extract (index + 1) ++ manager.impurePasses

/-- Runs `passes` in their order on the mono-phase declarations `decls`, each pass in its phase
and followed by the checks that it always runs (`Pass.shouldAlwaysRunCheck`), as
`Lean.Compiler.LCNF.main` runs the passes of its pass manager; the declarations at the end, which
must be impure. -/
def runPasses (passes : Array Compiler.LCNF.Pass) (decls : Array (Compiler.LCNF.Decl .pure)) :
    Compiler.LCNF.CompilerM (Array (Compiler.LCNF.Decl .impure)) := do
  let mut state : (pu : Compiler.LCNF.Purity) × Array (Compiler.LCNF.Decl pu) := ⟨.pure, decls⟩
  for pass in passes do
    let current := state
    let decls ← Compiler.LCNF.withPhase pass.phase do
      current.fst.withAssertPurity pass.phase.toPurity fun h => pass.run (h ▸ current.snd)
    state := ⟨_, decls⟩
    Compiler.LCNF.withPhase pass.phaseOut <|
      Compiler.LCNF.checkpoint pass.name decls pass.shouldAlwaysRunCheck
  match state with
  | ⟨.impure, decls⟩ => return decls
  | ⟨.pure, _⟩ => throwError "the passes after `saveMono` do not end in the impure phase"

/-- The function whose compilation `linkCallee` runs to link `g`: `f` when `g` is the IR wrapper
`f._boxed` (`Lean.Compiler.LCNF.mkBoxedName f`), of which no module stores a mono-phase
declaration (the boxing pass of the impure phase adds it to the compilation of `f`,
`Lean.Compiler.LCNF.addBoxedVersions`); `g` otherwise. -/
def compiledOf (env : Environment) (g : Name) : Name :=
  match g with
  | .str f "_boxed" =>
    if (Compiler.LCNF.getDeclCore? env Compiler.LCNF.monoExt g).isSome then g else f
  | _ => g

/-- Compiles the function `g` of another module, a constant or an auxiliary declaration of the
compiler (as a `_redArg` or a `_at_….spec_<n>` specialization, which is not a constant), from the
mono-phase declaration that its module stores, so that its impure LCNF declaration is a local
declaration, with the declarations that the compilation added; or, with the environment
unchanged, why `g` is not linked. The compilation runs the passes that follow `saveMono` in the
pass manager of the current environment (`passesAfterMono` of
`Lean.Compiler.LCNF.getPassManager`, whose impure passes the `@[cpass]` declarations of the
environment can change) on that declaration, with closed-term extraction off as for the root
(`addRoot`), and then Lean's IR compilation. An IR wrapper `g = f._boxed`, of which no module
stores a mono-phase declaration, is taken from the compilation of `f` (`compiledOf`): it is linked
with `f` when `f` is linked by the conditions below and the compilation adds the impure LCNF
declaration of `g`, whose signature is equal to the impure signature of `g` that the module of `f`
stores. `g` is linked only when

* the module of `g` stores the mono-phase declaration of `g` with its body,
* every mono-phase declaration that the compilation adds is equal to the one that its own module
  stores (so the compilation adds no declaration that the module of `g` does not have), and
* the compilation adds the impure LCNF declaration of `g`, whose signature is equal to the impure
  signature that the module of `g` stores (`Lean.Compiler.LCNF.impureSigExt`).

So the linked body of `g` is the one that the passes after `saveMono` in the current compiler
environment compute from the stored mono-phase declaration of `g`. No check compares it with the
impure body or the C code that the module of `g` compiled: an `.olean` stores no impure body
(`Lean.Compiler.LCNF.impureExt` is not persistent), and the passes after `saveMono` of the current
environment may differ from those of that module. -/
def linkCallee (g : Name) : CoreM (Except String Linked) := do
  let env0 ← getEnv
  let f := compiledOf env0 g
  -- The reason why `g` is not linked, from the reason why its compilation `f` is not.
  let why (reason : String) : String :=
    if f == g then reason else s!"the IR wrapper {g} of {f} is not linked: {reason}"
  let some stored := Compiler.LCNF.getDeclCore? env0 Compiler.LCNF.monoExt f
    | return .error (why s!"its module stores no mono-phase declaration of {f}")
  if stored.value matches .extern .. then
    return .error (why s!"its module stores the mono-phase declaration of {f} without its body")
  let passes ← match passesAfterMono (← Compiler.LCNF.getPassManager) with
    | .ok passes => pure passes
    | .error reason => return .error (why reason)
  let failure (reason : String) : CoreM (Except String Linked) := do
    setEnv env0
    return .error (why reason)
  try
    withOptions (Compiler.LCNF.compiler.extract_closed.set · false) do
    Compiler.LCNF.CompilerM.run (phase := .mono) do
      let decls ← runPasses passes #[← stored.internalize]
      discard <| IR.compile (← IR.toIR decls)
  catch error =>
    return ← failure s!"{f} does not compile from its stored mono-phase declaration: \
      {← error.toMessageData.toString}"
  let env ← getEnv
  let mono := newKeys (Compiler.LCNF.monoExt.getState env0) (Compiler.LCNF.monoExt.getState env)
  for name in mono do
    unless Compiler.LCNF.getDeclCore? env0 Compiler.LCNF.monoExt name ==
        (Compiler.LCNF.monoExt.getState env).find? name do
      return ← failure s!"compiled from the stored declaration of {f}, the mono-phase \
        declaration of {name} is not the one that its module stores"
  let impure := newKeys (Compiler.LCNF.impureExt.getState env0)
    (Compiler.LCNF.impureExt.getState env)
  for name in (if f == g then #[g] else #[f, g]) do
    unless impure.contains name do
      return ← failure s!"compiled from its stored declaration, {name} has no impure LCNF \
        declaration"
    unless Compiler.LCNF.getSigCore? env0 Compiler.LCNF.impureSigExt name ==
        (Compiler.LCNF.impureSigExt.getState env).find? name do
      return ← failure s!"compiled from its stored declaration, the impure signature of {name} \
        is not the one that its module stores"
  let base := newKeys (Compiler.LCNF.baseExt.getState env0) (Compiler.LCNF.baseExt.getState env)
  let declarations := (base ++ mono ++ impure).foldl (init := #[]) fun names name =>
    if names.contains name then names else names.push name
  return .ok { callee := g, declarations
               ir := newKeys (IR.declMapExt.getState env0) (IR.declMapExt.getState env) }

/-- Links (`linkCallee`) every compiled function of another module that the root `root` calls,
directly or through the functions linked before it (`otherModuleCallees`), trying at most `limit`
functions: the functions linked, in the order of linking, and the functions not linked, each with
the reason. -/
def linkCallees (root : Name) (limit : Nat := 64) :
    CoreM (Array Linked × Array (Name × String)) := do
  let mut linked : Array Linked := #[]
  let mut unlinked : Array (Name × String) := #[]
  for _ in [0:limit] do
    let some g := (← otherModuleCallees #[root]).find? fun g => !unlinked.any (·.1 == g)
      | break
    match ← linkCallee g with
    | .ok link => linked := linked.push link
    | .error reason => unlinked := unlinked.push (g, reason)
  for g in ← otherModuleCallees #[root] do
    unless unlinked.any (·.1 == g) do
      unlinked := unlinked.push (g, s!"the root calls more than {limit} functions of other modules")
  return (linked, unlinked)

/-- Removes the declarations of `linked` from the environment: the local LCNF declarations of the
base, mono and impure phases with their impure signatures and their places in the order of the
impure declarations (`Lean.Compiler.LCNF.declOrderExt`), and the local IR declarations; so the C
file of the module (`Lean.Compiler.LCNF.emitC`, which prints the local impure declarations) and its
`.olean` do not define the functions of other modules. The constants that `certify` and
`certified_decide` added for the root are kept. -/
def unlinkCallees (linked : Array Linked) : CoreM Unit := do
  let names := linked.foldl (init := #[]) (· ++ ·.declarations)
  let ir := linked.foldl (init := #[]) (· ++ ·.ir)
  if names.isEmpty && ir.isEmpty then return
  modifyEnv fun env => Id.run do
    let mut env := env
    for name in names do
      env := Compiler.LCNF.impureExt.modifyState env (·.erase name)
      env := Compiler.LCNF.monoExt.modifyState env (·.erase name)
      env := Compiler.LCNF.baseExt.modifyState env (·.erase name)
      env := Compiler.LCNF.impureSigExt.modifyState env (·.erase name)
    env := Compiler.LCNF.declOrderExt.modifyState env fun (order, set) =>
      (order.filter (!names.contains ·), names.foldl (·.erase ·) set)
    let irExt : PersistentEnvExtension IR.Decl IR.Decl (List IR.Decl × IR.DeclMap) :=
      IR.declMapExt
    env := irExt.modifyState env fun (entries, map) =>
      (entries.filter (!ir.contains ·.name), ir.foldl (·.erase ·) map)
    return env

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
certifies it and its level-(3) claim or the reason it states none. The declarations that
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

/-- The refinement `root.certified.refines` (or `root.certified.computes`) and the level-(3) theorem
`root.certified.total` of the root, from `certifyDeclaration`, with the cost of the kernel's checks
of the theorems that `certify` adds for the root (the kernel part of `StepCost.total` of
`Certified.costs`); or an error with `certify`'s phase and reason. When the rejection is in
G (residual) without a residual statement (a hole of the witness search of the body validator),
the error also gives `calleeVerdicts` of `rootCallees root`, the functions of the C file that the
root calls. The error of a rejection also says why each function of `unlinked` (the compiled
functions of other modules that the root calls and that `linkCallees` did not link) is not
linked. -/
def certifyRoot (root : Name) (unlinked : Array (Name × String) := #[]) :
    TermElabM (Name × Name × KernelCost) := do
  match ← (certifyDeclaration root).run with
  | .error rejection =>
    let verdicts ← if rejection.phase == "G (residual)" && rejection.residual?.isNone then
        calleeVerdicts (← rootCallees root)
      else pure #[]
    let callees := if verdicts.isEmpty then "" else
      s!"; on its own, each function of the C file that the root calls: \
        {"; ".intercalate verdicts.toList}"
    let others := if unlinked.isEmpty then "" else
      s!"; not linked into the C file, each function of another module that the root calls: \
        {"; ".intercalate (unlinked.toList.map fun (g, reason) => s!"{g} ({reason})")}"
    throwError "certified_decide: certify rejects the root {root}: {rejection.phase}: \
      {rejection.reason}{callees}{others}"
  | .ok certified =>
    let some total := certified.total?
      | throwError "certified_decide: certify states no level-3 claim for the root {root}: \
          {certified.totalReason?.getD "no reason given"}"
    return (certified.refines, total, (StepCost.total certified.costs).kernel)

/--
The statement and proof that the Clight system of the level-(3) claim of the call route for the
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
`root.certified.computes`, or the environment has that theorem (the call route stated the level-(3)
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

/-- The statement and proof that the Clight system of the level-(3) claim of the root `root` is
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
      throwError "certified_decide: the proposition is false: the certified program of the root \
        {root} returns false (the kernel checks its level-3 claim for the constant false)"
    throwError "certified_decide: the kernel does not check that the certified program of the root \
      {root} returns true: {reason}"

/-- The level-(3) claim `total` at the runtime interface `EndToEnd.dispatcher` of its program: a
claim stated for every runtime interface is applied to `EndToEnd.dispatcher` of the program; a
claim stated in `GeneratedRuntime base program EndToEnd.dispatcherIds` for every `base` (the
module route) is applied to `Runtime.Interface.empty`, at which that runtime is
`EndToEnd.dispatcher` of the program (`EndToEnd.dispatcher_eq_generatedRuntime`, by `rfl`), and
to `EndToEnd.excludesOn_empty` when it asks for `GeneratedRuntime.ExcludesOn` of the base. Any
other claim is returned unchanged. -/
def atRuntime (total : Expr) : MetaM Expr := do
  let type ← inferType total
  let .forallE _ runtimeType _ _ := type | return total
  unless runtimeType.isConstOf ``CompCert.V318.Concrete.Runtime.Interface do return total
  -- The program and the runtime interface are the first two arguments of `clightSystem` in the
  -- conclusion.
  let system? ← forallTelescope type fun xs body => do
    let some system := body.getAppArgs.find? (·.isAppOfArity ``Source.Claim.clightSystem 3)
      | return none
    let runtime := system.getAppArgs[1]!
    return some (system.getAppArgs[0]!,
      runtime.isAppOfArity ``CompCert.V318.Concrete.Runtime.GeneratedRuntime 3 &&
        runtime.getAppArgs[0]! == xs[0]!)
  let some (program, generated) := system?
    | throwError "certified_decide: unexpected level-3 claim {type}"
  unless generated do return mkApp total (mkApp (mkConst ``EndToEnd.dispatcher) program)
  let atEmpty := mkApp total (mkConst ``CompCert.V318.Concrete.Runtime.Interface.empty)
  if let .forallE _ premise _ _ := (← inferType atEmpty) then
    if premise.isAppOf ``CompCert.V318.Concrete.Runtime.GeneratedRuntime.ExcludesOn then
      return mkApp atEmpty (mkConst ``EndToEnd.excludesOn_empty)
  return atEmpty

/-- The cost of the kernel's checks of the theorems of one use of `certified_decide` before its
proof term: those that `certify` adds for the root (`certifyRoot`) and `root.observed`
(`addObservation`). The kernel checks of definitions, of the auxiliary lemma of the closed checks
that `root.certified.total` and `root.observed` share on the call and closure routes
(`Calls.sharedChecks`, counted toward the heartbeats of the goal), and the check of the theorem
that the proof term proves, are not counted. -/
structure KernelTime where
  certify : KernelCost
  observation : KernelCost

/-- The proof of `p` (with the instance `inst`), with its `KernelTime`: a new root `decide p`
(`addRoot`), with the compiled functions of other modules that it calls linked into its C file
(`linkCallees`), which `certify` certifies at level (3); the kernel checks `root.observed`, and
`Source.Claim.TotalCorrect.of_totalCorrect_true` concludes. The linked declarations are removed
afterwards (`unlinkCallees`), also when `certify` rejects the root. -/
def proveByCertifiedCodeTimed (p inst : Expr) : TermElabM (Expr × KernelTime) := do
  let root ← addRoot p inst
  let (linked, unlinked) ← linkCallees root
  try
    let (refines, total, certifyKernel) ← certifyRoot root unlinked
    let (observed, observation) ← addObservation root refines
    let totalE ← atRuntime (mkConst total)
    let observedE ← atRuntime (mkConst observed)
    let hr ← mkEqRefl (mkApp2 (mkConst ``Decidable.decide) p inst)
    let proof ← mkAppOptM ``Source.Claim.TotalCorrect.of_totalCorrect_true
      #[none, none, none, none, none, none, none, none, some p, some inst, some totalE,
        some (mkConst ``Unit.unit), some hr, some observedE]
    return (proof, { certify := certifyKernel, observation })
  finally
    unlinkCallees linked

/-- The proof of `p` (with the instance `inst`) of `proveByCertifiedCodeTimed`. -/
def proveByCertifiedCode (p inst : Expr) : TermElabM Expr :=
  return (← proveByCertifiedCodeTimed p inst).1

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

/--
`certified_decide` proves a closed decidable goal `p` from the certified C code of its decision
procedure: `certify` gives the level-(3) claim of the root `decide p` at Clight, the kernel checks
that the same Clight program returns `true` by evaluating its recorded impure LCNF body, and
`Source.Claim.TotalCorrect.of_totalCorrect_true` gives `p`. It fails, with `certify`'s reason, when
`certify` does not certify the root at level (3); it never falls back to `decide` or
`native_decide`. The proof depends on `propext`, `Classical.choice` and `Quot.sound` only.

It has no native mode.
-/
syntax (name := certifiedDecide) "certified_decide" : tactic

@[tactic certifiedDecide] def evalCertifiedDecide : Tactic := fun _ => do
  closeMainGoalUsing `certified_decide fun expectedType _ => do
    let (p, inst) ← goalProposition expectedType
    proveByCertifiedCode p inst

end CertiLean.Tactic.Decide
