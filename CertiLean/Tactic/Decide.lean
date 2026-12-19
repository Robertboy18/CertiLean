/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Decide
import CertiLean.EndToEnd.ReplayApply
import CertiLean.EndToEnd.Evaluation.Assembly
import CertiLean.Tactic.Certify.Declaration

/-!
# `certified_decide`

`certified_decide` closes a goal `p` that is a closed proposition with a `Decidable p` instance,
from the C code that Lean's code generator emits for the decision procedure. It

1. adds the root `<decl>.certified_decide_<n> : Bool := decide p` and compiles it at once, with
   closed-term extraction off (`compiler.extract_closed false`), so that the recorded impure LCNF
   body, the C file and its Clight program compute `decide p` in the body of the root instead of
   reading a `_closed` constant that the module initializer computes;
2. requests a level-(3) claim `root.certified.total` from `Tactic.Certify.certifyDeclaration`,
   the entry behind `certilean` and the executable `certify`, trying checked Clight replay
   (`replayRoot?`) first when the root and a separate callee both allocate closures, and
   otherwise when the ordinary routes give no total claim;
3. proves the observation: the same Clight system is totally correct for the constant function
   `true` (`root.observed`), and
4. closes the goal with `Source.Claim.TotalCorrect.of_totalCorrect_true`.

When neither path certifies the root, the tactic reports the reason. The default mode always
requires both Clight certificates. When conversion gets stuck, replay can use a checked source
equality to relate the result to the root. The explicit `+fast` mode proves only the source
proposition by rewriting and kernel reduction. Neither mode uses `native_decide`. With
`set_option certified.verbose true`, when the original rejection is in G (residual) without a residual statement (a hole of the witness search of the body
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
open CertiLean.CompCert.V318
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

/-- New declarations in fold order. Lean skips unchanged subtrees shared by the
two environments, so linking a callee need not scan four whole compiler tables. -/
def newKeys {α : Type} (before after : PersistentHashMap Name α) : Array Name :=
  PersistentHashMap.foldlNewEntries (fun keys key _ => keys.push key) after before #[]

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

/-- The constants that the pure LCNF code `code` applies (`LetValue.const`) and the types whose
fields it projects (`LetValue.proj`) or whose values it takes apart (`Cases`), in order, with
repetitions: the names that `Lean.Compiler.LCNF.toImpure` looks up when it lowers `code`. -/
partial def codeReferences : Compiler.LCNF.Code .pure → Array Name
  | .let declaration next =>
      (match declaration.value with
        | .const name .. => #[name]
        | .proj typeName .. => #[typeName]
        | _ => #[]) ++ codeReferences next
  | .fun declaration next _ | .jp declaration next =>
      codeReferences declaration.value ++ codeReferences next
  | .cases cases =>
      cases.alts.foldl (init := #[cases.typeName]) fun names alternative =>
        names ++ codeReferences alternative.getCode
  | _ => #[]

/-- The names that the mono-phase declaration `decl` refers to (`codeReferences`) which the
environment `env` has neither as a constant, nor as a mono-phase declaration, nor with an impure
signature, other than `decl` itself (which `linkCallee` saves before it compiles it), without
repetition: `Lean.Compiler.LCNF.toImpure` panics on
such a reference ("reference to unbound name") and lowers it to no code. A function of another
module that calls a private or auxiliary declaration of its module has such references in an
environment that imports that module at the exported level. -/
def unresolvedReferences (env : Environment) (decl : Compiler.LCNF.Decl .pure) : Array Name :=
  match decl.value with
  | .code code =>
      (codeReferences code).foldl (init := #[]) fun names name =>
        if name == decl.name || names.contains name || (env.find? name).isSome ||
            (Compiler.LCNF.getDeclCore? env Compiler.LCNF.monoExt name).isSome ||
            (Compiler.LCNF.getSigCore? env Compiler.LCNF.impureSigExt name).isSome then names
        else names.push name
  | .extern _ => #[]

/-- The constants that the IR body `body` applies (`Lean.IR.Expr.fap`) or partially applies
(`Lean.IR.Expr.pap`), in order, with repetitions. -/
partial def irConstants : IR.FnBody → Array Name
  | .vdecl _ _ e b =>
      (match e with
        | .fap c _ | .pap c _ => #[c]
        | _ => #[]) ++ irConstants b
  | .jdecl _ _ v b => irConstants v ++ irConstants b
  | .case _ _ _ alternatives =>
      alternatives.foldl (init := #[]) fun names alternative =>
        names ++ irConstants alternative.body
  | b => if b.isTerminal then #[] else irConstants b.body

/-- Whether `name` has the form of the closed terms that Lean's closed-term extraction adds
(`Lean.Compiler.LCNF.extractClosed`): its last component is `_closed_<n>`. -/
def closedTermForm : Name → Bool
  | .str _ last => last.startsWith "_closed_"
  | _ => false

/-- Adds to the closed-term cache of the environment (`Lean.cacheClosedTermName`) the closed terms
that the compiled function `g` reads in the IR that `source` stores (`Lean.IR.findEnvDecl`),
directly or through the closed terms they read, under the expressions of their stored mono-phase
declarations, at most `limit` of them. Closed-term extraction keys its cache by these
expressions (`Lean.Compiler.LCNF.Code.toExpr`) and the cache is not stored with a module, so
after this the extraction from the stored mono-phase declaration of `g` reads the same closed
terms as the compilation of its module, and Lean's C emitter takes them for closed terms
(`Lean.isClosedTermName`). -/
def cacheClosedTerms (source : Environment) (g : Name) (limit : Nat := 256) : CoreM Unit := do
  let mut pending := ((IR.findEnvDecl source g).map fun
      | .fdecl (body := body) .. => irConstants body
      | .extern .. => #[]).getD #[]
  let mut seen : Array Name := #[]
  for _ in [0:limit] do
    let some c := pending.back? | break
    pending := pending.pop
    if seen.contains c || !closedTermForm c then continue
    seen := seen.push c
    let some stored := Compiler.LCNF.getDeclCore? source Compiler.LCNF.monoExt c | continue
    let .code code := stored.value | continue
    unless stored.params.isEmpty do continue
    modifyEnv fun env => cacheClosedTermName env code.toExpr c
    if let some (.fdecl (body := body) ..) := IR.findEnvDecl source c then
      pending := pending ++ irConstants body

/-- Compiles the function `g` of another module, a constant or an auxiliary declaration of the
compiler (as a `_redArg` or a `_at_….spec_<n>` specialization, which is not a constant), from the
mono-phase declaration that its module stores, so that its impure LCNF declaration is a local
declaration, with the declarations that the compilation added; or, with the environment
unchanged, why `g` is not linked. The compilation runs the passes that follow `saveMono` in the
pass manager of the current environment (`passesAfterMono` of
`Lean.Compiler.LCNF.getPassManager`, whose impure passes the `@[cpass]` declarations of the
environment can change) on that declaration, with closed-term extraction off as for the root
(`addRoot`), and then Lean's IR compilation. With `closedTerms`, the closed terms that the stored IR
of `g` reads are first added to the closed-term cache (`cacheClosedTerms`) and the compilation
extracts closed terms, except for a closed term `g` itself, so that `g` reads the closed terms of
its module, as in its module's IR, instead of computing them in its body. An IR wrapper
`g = f._boxed`, of which no module stores a mono-phase declaration, is taken from the compilation
of `f` (`compiledOf`): it is linked with `f` when `f` is linked by the conditions below and the
compilation adds the impure LCNF declaration of `g`, whose signature is equal to the impure
signature of `g` that the module of `f` stores. `g` is linked only when

* the module stores the mono-phase declaration with its body, or an external signature
  when only its generated boxing wrapper is requested and the function has a header row,
* the current environment resolves every reference of that body (`unresolvedReferences` is
  empty), so that Lean's lowering to the impure phase does not panic on one,
* every mono-phase declaration that the compilation adds is equal to the one that its own module
  stores (so the compilation adds no declaration that the module of `g` does not have), and
* the compilation adds the impure LCNF declaration of `g`, whose signature is equal to the impure
  signature that the module of `g` stores (`Lean.Compiler.LCNF.impureSigExt`).

With `source?`, the stored declarations and signatures are read in that environment instead of
the current one: a module of the module system exports the mono-phase declaration of a function
without its body unless the function is transparent (`Lean.Compiler.LCNF.isDeclTransparent`), and
an environment that imports the modules at the private level (with their `.ir` data) has the
bodies. So the linked body of `g` is the one that the passes after `saveMono` in the current
compiler environment compute from the stored mono-phase declaration of `g`. No check compares it with the
impure body or the C code that the module of `g` compiled: an `.olean` stores no impure body
(`Lean.Compiler.LCNF.impureExt` is not persistent), and the passes after `saveMono` of the current
environment may differ from those of that module. -/
def linkCallee (g : Name) (source? : Option Environment := none) (closedTerms : Bool := false) :
    CoreM (Except String Linked) := do
  let env0 ← getEnv
  let source := source?.getD env0
  let f := compiledOf source g
  -- The reason why `g` is not linked, from the reason why its compilation `f` is not.
  let why (reason : String) : String :=
    if f == g then reason else s!"the IR wrapper {g} of {f} is not linked: {reason}"
  let some stored := Compiler.LCNF.getDeclCore? source Compiler.LCNF.monoExt f
    | return .error (why s!"its module stores no mono-phase declaration of {f}")
  -- The boxing pass can generate a wrapper from a signature. Require a registered
  -- header proof for the wrapped external. Its actual call is still checked below.
  if (stored.value matches .extern ..) &&
      (f == g || !(← Header.headerRows).any (·.function == f)) then
    return .error (why s!"its module stores the mono-phase declaration of {f} without its body")
  if let some name := (unresolvedReferences env0 stored)[0]? then
    return .error (why s!"its stored mono-phase declaration of {f} refers to {name}, which the \
      environment of the compilation has neither as a constant nor as a compiled function")
  let passes ← match passesAfterMono (← Compiler.LCNF.getPassManager) with
    | .ok passes => pure passes
    | .error reason => return .error (why reason)
  let failure (reason : String) : CoreM (Except String Linked) := do
    setEnv env0
    return .error (why reason)
  -- The compilation of a recursive `f` refers to `f`: like `saveMono`, the stored declaration
  -- is saved first when the environment has no mono-phase declaration of `f`.
  if (Compiler.LCNF.getDeclCore? env0 Compiler.LCNF.monoExt f).isNone then
    modifyEnv (Compiler.LCNF.saveMonoDeclCore · stored)
  -- With `closedTerms`, the closed terms of `g` are extracted as its module extracted them
  -- (`cacheClosedTerms`); a closed term itself is compiled without extraction, as there.
  if closedTerms then cacheClosedTerms source f
  let extract := closedTerms && !isClosedTermName (← getEnv) f
  try
    withOptions (Compiler.LCNF.compiler.extract_closed.set · extract) do
    Compiler.LCNF.CompilerM.run (phase := .mono) do
      let decls ← runPasses passes #[← stored.internalize]
      discard <| IR.compile (← IR.toIR decls)
  catch error =>
    return ← failure s!"{f} does not compile from its stored mono-phase declaration: \
      {← error.toMessageData.toString}"
  let env ← getEnv
  let mono := newKeys (Compiler.LCNF.monoExt.getState env0) (Compiler.LCNF.monoExt.getState env)
  for name in mono do
    unless Compiler.LCNF.getDeclCore? source Compiler.LCNF.monoExt name ==
        (Compiler.LCNF.monoExt.getState env).find? name do
      return ← failure s!"compiled from the stored declaration of {f}, the mono-phase \
        declaration of {name} is not the one that its module stores"
  let impure := newKeys (Compiler.LCNF.impureExt.getState env0)
    (Compiler.LCNF.impureExt.getState env)
  for name in (if f == g then #[g] else #[f, g]) do
    unless impure.contains name do
      return ← failure s!"compiled from its stored declaration, {name} has no impure LCNF \
        declaration"
    unless Compiler.LCNF.getSigCore? source Compiler.LCNF.impureSigExt name ==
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
functions, with the stored declarations of `source?` (`linkCallee`): the functions linked, in the
order of linking, and the functions not linked, each with the reason. Before a function, the
functions that its stored declaration refers to and that the environment does not resolve
(`unresolvedReferences`) are linked, when `source?` stores them. -/
def linkCallees (root : Name) (limit : Nat := 64) (source? : Option Environment := none)
    (closedTerms : Bool := false) :
    CoreM (Array Linked × Array (Name × String)) := do
  let mut linked : Array Linked := #[]
  let mut unlinked : Array (Name × String) := #[]
  -- A failed link restores the environment. Only a successful compilation can
  -- change the reachable signatures or their order.
  let mut callees ← otherModuleCallees #[root]
  for _ in [0:limit] do
    let some callee := callees.find? fun g => !unlinked.any (·.1 == g)
      | break
    -- A function of another module that the stored declaration of `callee` refers to and that the
    -- environment does not resolve is linked first, following such references (at most `limit`).
    let mut g := callee
    for _ in [0:limit] do
      let env ← getEnv
      let source := source?.getD env
      let some stored := Compiler.LCNF.getDeclCore? source Compiler.LCNF.monoExt
          (compiledOf source g) | break
      let some next := (unresolvedReferences env stored).find? fun name =>
          !unlinked.any (·.1 == name) &&
            (Compiler.LCNF.getDeclCore? source Compiler.LCNF.monoExt name).isSome
        | break
      g := next
    match ← linkCallee g source? closedTerms with
    | .ok link =>
      linked := linked.push link
      callees ← otherModuleCallees #[root]
    | .error reason => unlinked := unlinked.push (g, reason)
  for g in callees do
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

register_option certified.verbose : Bool := {
  defValue := false
  descr := "show full certified_decide rejection details, including route and callee diagnostics"
}

/-- Keep the first outstanding obligation visible without printing the whole witness. -/
private def briefFailure (root : Name) (phase reason : String) : MessageData :=
  let summary := match phase with
    | "S (selection)" => "No proof rule covered the compiled decision."
    | "G (residual)" => "A step in the compiled decision remains unproved."
    | "R (record)" =>
      let text := reason.replace "too large: the impure LCNF body of " ""
      (text.splitOn " (`Tactic.Certify.").headD text
    | _ => s!"{phase}: {reason}"
  let detail := match reason.splitOn " has a call of " with
    | context :: call :: _ =>
      let callee := (call.takeWhile fun c => c != ',' && !c.isWhitespace).toString
      let caller := (context.splitOn "the body of ").getLast?.getD ""
      if caller == toString root || caller.contains ' ' then s!" The compiled code calls {callee}."
      else s!" In particular, the body of {caller} has a call of {callee}."
    | _ => ""
  let line := ((summary ++ detail).splitOn "\n").headD summary
  let clean := line.replace (toString root) "the decision"
  let brief := if clean.length > 150 then (clean.take 147).toString ++ "…" else clean
  m!"certified_decide: {brief}\nFor details, use `set_option certified.verbose true`."

/-- Delay diagnostics until replay has also failed. Computing a rejection message
can itself certify every callee, work a successful replay never uses. -/
private def explainRejection (root : Name) (unlinked : Array (Name × String))
    (verbose : Bool) (rejection : Rejection) : TermElabM MessageData := do
  unless verbose do return briefFailure root rejection.phase rejection.reason
  let verdicts ← if rejection.phase == "G (residual)" && rejection.residual?.isNone then
      calleeVerdicts (← rootCallees root)
    else pure #[]
  let callees := if verdicts.isEmpty then "" else
    s!"; on its own, each function of the C file that the root calls: \
      {"; ".intercalate verdicts.toList}"
  let others := if unlinked.isEmpty then "" else
    s!"; not linked into the C file, each function of another module that the root calls: \
      {"; ".intercalate (unlinked.toList.map fun (g, reason) => s!"{g} ({reason})")}"
  return m!"certified_decide: certify rejects the root {root}: {rejection.phase}: \
    {rejection.reason}{callees}{others}"

private def tryRoot (root : Name) (unlinked : Array (Name × String))
    (certify : DecisionM Certified) (verbose := true) :
    TermElabM (Except (TermElabM MessageData) (Name × Name × KernelCost)) := do
  match ← certify.run with
  | .error rejection => return .error (explainRejection root unlinked verbose rejection)
  | .ok certified =>
    let some total := certified.total?
      | return .error do
          let reason := certified.totalReason?.getD "no reason given"
          unless verbose do return briefFailure root "Missing level-3 proof" reason
          return m!"certified_decide: certify states no level-3 claim for the root {root}: {reason}"
    return .ok (certified.refines, total, (StepCost.total certified.costs).kernel)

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
  match ← tryRoot root unlinked (certifyDeclaration root) with
  | .ok result => return result
  | .error explain => throwError (← explain)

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

/-- Move a bound check past projection while preserving a missing successor. -/
private theorem mapFiltered {α β : Type} (f : α → β) (y : Option α) (p : β → Bool) :
    (y.filter (fun x => p (f x))).map f = (y.map f).filter p := by
  cases y <;> simp [Option.filter] <;> split <;> simp

/-- Check an exclusive unsigned endpoint after projection to naturals. -/
private theorem usizeFilterLT (x : Option USize) (y : USize) :
    (x.filter (· < y)).map USize.toNat = (x.map USize.toNat).filter (· < y.toNat) := by
  exact mapFiltered USize.toNat x (· < y.toNat)

/-- Check an inclusive unsigned endpoint after projection to naturals. -/
private theorem usizeFilterLE (x : Option USize) (y : USize) :
    (x.filter (· ≤ y)).map USize.toNat = (x.map USize.toNat).filter (· ≤ y.toNat) := by
  exact mapFiltered USize.toNat x (· ≤ y.toNat)

/-- An unsigned range with no lower bound starts at zero. -/
private theorem usizeLeast : (UpwardEnumerable.least : USize) = 0 := rfl

/-- Check an exclusive signed endpoint after projection to integers. -/
private theorem isizeFilterLT (x : Option ISize) (y : ISize) :
    (x.filter (· < y)).map ISize.toInt = (x.map ISize.toInt).filter (· < y.toInt) := by
  exact mapFiltered ISize.toInt x (· < y.toInt)

/-- Check an inclusive signed endpoint after projection to integers. -/
private theorem isizeFilterLE (x : Option ISize) (y : ISize) :
    (x.filter (· ≤ y)).map ISize.toInt = (x.map ISize.toInt).filter (· ≤ y.toInt) := by
  exact mapFiltered ISize.toInt x (· ≤ y.toInt)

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
private def sourceProof (p : Expr) : TermElabM Expr := do
  let goal ← mkFreshExprSyntheticOpaqueMVar p
  let tac ← `(tactic| (
    first
    | simp only [beq_self_eq_true, usizeFull, isizeFull, List.length_range, List.length_map, Array.size_range,
        Std.Rcc.length_toList, Std.Rco.length_toList, Std.Rci.length_toList,
        Std.Roc.length_toList, Std.Roo.length_toList, Std.Roi.length_toList,
        Std.Ric.length_toList, Std.Rio.length_toList, Std.Rii.length_toList] <;> decide +kernel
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
  let remaining ← Tactic.run goal.mvarId! (Tactic.evalTactic tac)
  unless remaining.isEmpty do throwError "certified_decide: incomplete source proof"
  let proof ← instantiateMVars goal
  let name ← withOptions (Elab.async.set · false) do
    mkAuxLemma [] p proof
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
private def replayProof (root : Name) (word literals locals : Bool) (fuel : Nat) (result : Bool)
    (spent : IO.Ref (Nat × Array StepCost)) : DecisionM (Name × Name × KernelTime) := do
  let ns := root ++ `certified
  let input := mkConst (ns ++ `input)
  let program := if word then mkConst (ns ++ `program)
    else mkApp (mkConst ``Closing.Input.program) input
  let fn := mkApp (mkConst ``Closing.Input.function) input
  let id := mkApp (mkConst ``Closing.Input.identifier) input
  let runtime := mkApp (mkConst (if literals then ``Replay.applicationRuntime else ``EndToEnd.dispatcher))
    program
  let handler := mkApp2 (mkConst (if literals then ``Replay.applications else ``Replay.heap)) program
    (mkNatLit fuel)
  let out ← withLocalDeclD `b (mkConst ``Bool) fun b =>
    mkLambdaFVars #[b] (mkApp (mkConst ``Concrete.Value.int)
      (mkApp (mkConst ``UInt8.toUInt32) (mkApp (mkConst ``Bool.toUInt8) b)))
  let args := mkApp (mkConst ``List.nil [0]) (mkConst ``Concrete.Value)
  let observation := toExpr result
  let rhs ← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[fn, mkApp out observation]]
  let start := if locals then
      mkApp4 (mkConst ``Replay.localStart) program (mkConst (ns ++ `evaluation)) id (mkNatLit fuel)
    else mkApp (mkConst ``Concrete.Global.initialMemory)
      (mkApp (mkConst ``Concrete.CheckedProgram.input) program)
  let check := mkApp2 (mkConst ``Replay.checkRounds) runtime start
  let totalProof := if locals then mkApp3 (mkConst ``Replay.totalFrom) runtime (mkConst ``Bool) start
    else mkApp2 (mkConst ``Replay.total) runtime (mkConst ``Bool)
  let lhs := mkAppN check #[program, handler, id, args, mkNatLit fuel]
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
  -- inside this proof uses rounds. The runtime handler keeps its own bound.
  let proof := mkAppN (mkConst ``Replay.checkFrom_of_rounds)
    #[runtime, start, program, handler, id, args, mkNatLit fuel, rhs.appArg!, proof]
  let replayCost ← addCallsTheorem runName (← inferType proof) proof
    "Kernel replay of the initialized Clight call, including its runtime operations."
  let add (name : Name) (value run : Expr) := do
    let proof := mkAppN totalProof #[program, handler,
      id, fn, args, mkNatLit (Replay.stepBound fuel), out,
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
      let proof ← liftM (sourceProof p)
      let eq ← mkEqSymm (mkApp3 (mkConst ``decide_eq_true) p body.appArg! proof)
      add total (mkConst root) (← transportRun fn out (mkConst runName) eq)
  let costs := (← spent.get).2
  let certify := (StepCost.total ((costs.push (← StepCost.since mark "replay" [runName] replayCost))
    |>.push (← StepCost.since mark "total" [total] totalCost))).kernel
  let observation ← add observed observation (mkConst runName)
  let _ ← auditedAxioms [total, observed]
  return (total, observed, { certify, observation })

register_option certified.replayFuel : Nat := {
  defValue := 4096
  descr := "outer replay rounds (up to four Clight steps each) and runtime worklist budget"
}

register_option certified.linkLimit : Nat := {
  defValue := 64
  descr := "maximum imported functions to try linking for a certified_decide root"
}

/-- A closed call whose usual routes gave no total claim can still admit direct Clight replay.
Failure to reach an outer return within the bound leaves the original diagnostic intact. -/
private def replayRoot? (root recordName : Name) (recording : Recording) :
    DecisionM (Option (Name × Name × KernelTime × Bool)) := do
  if (← noTotalReason? root).isSome then return none
  let evaluation := evaluate Config.lp64InlineClosure recording
  let .ok e := evaluation | return none
  let some index := e.definitions.findIdx? (·.declaration.name == root) | return none
  let some d := e.definitions[index]? | return none
  unless d.declaration.params.isEmpty do return none
  let .ok linked := Config.lp64InlineClosure.linkWord e | return none
  let fuel := certified.replayFuel.get (← getOptions)
  let p := linked.program
  let id := EmitC.LP64ClightContext.sourceIdentifier d.definition.name
  let initial := Concrete.Global.initialMemory p.input
  let plain := Replay.checkRounds initial p (Replay.heap p fuel) id [] fuel
  let direct := plain <|> Replay.checkRounds initial p (Replay.applications p fuel) id [] fuel
  let some (_, .int bit) := direct <|> Replay.checkRounds (Replay.localStart p e id fuel)
      p (Replay.applications p fuel) id [] fuel | return none
  unless bit == 0 || bit == 1 do return none
  let ns := root ++ `certified
  let spent ← IO.mkRef (0, #[])
  let _ ← checkEvaluation spent root ns true evaluation
  let input ← callsInputOf (mkConst recordName) (mkConst (ns ++ `evaluation))
    (mkConst (ns ++ `valid)) (mkConst (ns ++ `checks)) index true
  addDefinition (ns ++ `input) (mkConst ``Closing.Input) input
    "The root selected from the checked recording for closed Clight execution."
  let word := EmitC.WordBoundary.demanded (e.fileUnit Config.lp64InlineClosure)
  let (total, observed, cost) ← replayProof root word plain.isNone direct.isNone fuel (bit == 1) spent
  return some (total, observed, cost, bit == 1)

/-- Symbolic search can expand a tree of nested closure applications before
discovering a missing rule. Prefer replay when both the root and a separate callee
allocate closures. Inspect the existing recording without lowering the file again.
This hint only orders proof search. Both routes use the same checked recording. -/
private def preferReplay (root : Name) (recording : Recording) : Bool :=
  let allocates := fun (decl : Compiler.LCNF.Decl .impure) =>
    match decl.value with
    | .code code => Closing.ProjectedLineReady.hasPartialApplication code
    | .extern _ => false
  recording.localDeclarations.any (fun d => d.name == root && allocates d) &&
    recording.localDeclarations.any (fun d => !root.isPrefixOf d.name && allocates d)

private def checkedTotals (root : Name) (unlinked : Array (Name × String)) :
    TermElabM (Name × Name × KernelTime) := do
  let before ← saveState
  let verbose := certified.verbose.get (← getOptions)
  let (name, recording, general) ← match ← (prepareDeclaration root).run with
    | .ok prepared => pure prepared
    | .error why =>
      before.restore
      throwError (← explainRejection root unlinked verbose why)
  let ready ← saveState
  let replay : TermElabM (Option (Name × Name × KernelTime)) := do
    let attempt ← tryCatchRuntimeEx (replayRoot? root name recording).run fun err => do
      if err.isInterrupt then throw err
      if err.isMaxHeartbeat then
        throwError "certified_decide: Lean reached the proof checking limit."
      trace[CertiLean.kernel] "closed replay of {root} failed: {err.toMessageData}"
      return .ok none
    match attempt with
    | .ok (some (total, observed, cost, result)) =>
      unless result do
        throwError "certified_decide: the proposition is false: the certified program of the \
          root {root} returns false"
      return some (total, observed, cost)
    | .error why =>
      trace[CertiLean.kernel] "closed replay of {root} rejected: {why.reason}"
      return none
    | .ok none => return none
  let first := preferReplay root recording
  if first then
    if let some proof ← replay then return proof
    ready.restore
  let standard ← try tryRoot root unlinked general verbose catch e =>
    if e.isInterrupt then throw e
    pure (.error (throw e))
  match standard with
  | .ok (refines, total, certify) =>
    let (observed, observation) ← addObservation root refines
    return (total, observed, { certify, observation })
  | .error original =>
    unless first do
      ready.restore
      if let some proof ← replay then return proof
    before.restore
    throwError (← original)

/-- The proof of `p` (with the instance `inst`), with its `KernelTime`: a new root `decide p`
(`addRoot`), with the compiled functions of other modules that it calls linked into its C file
(`linkCallees`). `checkedTotals` proves the level-(3) claim and `root.observed`, then
`Source.Claim.TotalCorrect.of_totalCorrect_true` concludes. The linked declarations are removed
afterwards (`unlinkCallees`), also when `certify` rejects the root. -/
def proveWithRoot (p inst : Expr) : TermElabM (Name × Expr × KernelTime) := do
  let root ← addRoot p inst
  let (linked, unlinked) ← linkCallees root (certified.linkLimit.get (← getOptions))
  try
    let (total, observed, cost) ← checkedTotals root unlinked
    let totalE ← atRuntime (mkConst total)
    let observedE ← atRuntime (mkConst observed)
    let hr ← mkEqRefl (mkApp2 (mkConst ``Decidable.decide) p inst)
    let proof ← mkAppOptM ``Source.Claim.TotalCorrect.of_totalCorrect_true
      #[none, none, none, none, none, none, none, none, some p, some inst, some totalE,
        some (mkConst ``Unit.unit), some hr, some observedE]
    return (root, proof, cost)
  finally
    unlinkCallees linked

/-- The certified proof and its kernel time, omitting the auxiliary root name. -/
def proveByCertifiedCodeTimed (p inst : Expr) : TermElabM (Expr × KernelTime) :=
  return (← proveWithRoot p inst).2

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
`certified_decide` proves a closed decidable goal `p` from the compiled decision procedure.
The kernel checks that the Clight entry computes `decide p` and returns `true`, using the ordinary
certificates or checked replay from initial memory. `Source.Claim.TotalCorrect.of_totalCorrect_true`
then gives `p`. There is no native mode. The allowed axioms are `propext`, `Classical.choice`
and `Quot.sound`.
-/
syntax (name := certifiedDecide) "certified_decide" : tactic

@[tactic certifiedDecide] def evalCertifiedDecide : Tactic := fun _ => do
  closeMainGoalUsing `certified_decide fun expectedType _ => do
    let (p, inst) ← goalProposition expectedType
    proveByCertifiedCode p inst

/-- Opt into a direct proof of the closed Lean proposition. This mode checks the
proof and its transitive axioms, without generating a Clight certificate. -/
elab "certified_decide" " +fast" : tactic => do
  closeMainGoalUsing `certified_decide fun expectedType _ => do
    let (p, _) ← goalProposition expectedType
    try sourceProof p
    catch err =>
      if err.isInterrupt || certified.verbose.get (← getOptions) then throw err
      let detail ← err.toMessageData.toString
      unless detail.startsWith "Tactic `decide` failed to reduce" do throw err
      throwError "certified_decide +fast: The kernel could not reduce this decision.\n\
        Use `set_option certified.verbose true` to see where reduction stopped."

end CertiLean.Tactic.Decide
