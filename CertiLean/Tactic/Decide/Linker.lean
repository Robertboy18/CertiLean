/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Exported
public import Lean
public import Lean.Compiler.LCNF.EmitUtil

public section

namespace CertiLean.Tactic.Decide

open Lean

/-!
# Recompiling imported functions

The linker depends only on Lean and `CertiLean.Source.redirect`. Callers supply the header lookup
used to decide whether an external function has a supported boxing wrapper.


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

/-- What the impure LCNF declarations of some functions call and do not define, directly or through
the local declarations that they call (`calledElsewhere`). -/
structure CalledElsewhere where
  /-- The compiled functions of other modules. -/
  functions : Array Name
  /-- The `@[extern]` functions (a linked one is a local declaration without a body). -/
  externs : Array Name
  /-- The number of local declarations that a recording of these functions defines. -/
  declarations : Nat

/-- A linker may ask only for calls in a selected section. The selection is
computed afresh after each link, when a new body can reveal a direct call
to a function whose address was the only use so far. Return the set once
per traversal. A predicate on names can repeat the walk at every lookup. -/
abbrev BodySelection :=
  Environment → Array (Compiler.LCNF.Decl .impure) → Option NameSet

/-- The functions without a local body that the impure LCNF declarations of `names` call, directly
or through the local declarations that they call, in the order in which
`Lean.Compiler.LCNF.collectUsedDecls` finds them. With `chains := false`, the initializers of the
closed terms that they read are not entered, except those of simple ground values: these are the
calls of a recording that leaves the chains of its closed terms out
(`EmitC.Resolve.collectUsedDeclsCut`). The search then runs without the bodies of those closed
terms, of which it finds the signatures only. With `select?`, inspect only
the names that a section needs as bodies. The original declarations and
signatures remain in the environment for comparison with the emitter. -/
private def calledIn (names : Array Name) (chains : Bool)
    (select? : Option BodySelection) : CoreM CalledElsewhere := do
  let env ← getEnv
  let mut (locals, signatures) ← Compiler.LCNF.collectUsedDecls names
  unless chains do
    let left := locals.filter fun declaration => !names.contains declaration.name &&
      isClosedTermName env declaration.name && !Compiler.LCNF.isSimpleGroundDecl env declaration.name
    try
      setEnv <| Compiler.LCNF.impureExt.modifyState env fun bodies =>
        left.foldl (fun bodies declaration => bodies.erase declaration.name) bodies
      (locals, signatures) ← Compiler.LCNF.collectUsedDecls names
    finally setEnv env
    signatures := signatures.filter fun signature => !left.any (·.name == signature.name)
  if let some keep := select?.bind (fun select => select env locals) then
    locals := locals.filter fun d => keep.contains d.name
    signatures := signatures.filter fun sig => keep.contains sig.name
  let (externs, functions) := (signatures.map (·.name)).partition (isExtern env)
  return { functions, externs := externs ++ (locals.map (·.name)).filter (isExtern env)
           declarations := locals.size }

/-- Collect external calls from the full declaration graph. -/
def calledElsewhere (names : Array Name) (chains : Bool := true) : CoreM CalledElsewhere :=
  calledIn names chains none

/-- The compiled functions of other modules that the impure LCNF declarations of `names` call,
directly or through the local declarations that they call: the signatures that
`Lean.Compiler.LCNF.collectUsedDecls` finds for no local declaration, in the order in which it
finds them, without the `@[extern]` functions (whose C code is a function of `lean.h` or of the
runtime, which a header row describes, or a Lean function that another module exports,
`implementation?`). -/
def otherModuleCallees (names : Array Name) : CoreM (Array Name) :=
  return (← calledElsewhere names).functions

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
  /-- The expressions under which the closed terms among `declarations` that the environment could
  not call were added to the closed-term cache (`Lean.cacheClosedTermName`), in that order. -/
  closedTerms : Array Expr := #[]
  /-- The closed-term cache (`Lean.closedTermCacheExt`) before the link and right after it, which
  `unlinkCallees` restores (`restoreCache`). -/
  caches : ClosedTermCache × ClosedTermCache
  /-- Original impure declarations, each saved by the first link that redirected one of its
  calls. Later redirections of the same caller share this snapshot (`redirectExtern`). -/
  redirected : Array (Compiler.LCNF.Decl .impure) := #[]
  /-- The functions that the linked declarations call and whose impure signature the environment did
  not have: the link gave it (`nameCallees`). -/
  signatures : Array Name := #[]
  /-- The functions whose C name, an `@[extern]` or `@[export]` attribute, the environment did not
  have: the link gave it (`nameCallees`, `redirectExtern`). -/
  named : Array Name := #[]
  /-- Local signatures that preceded their bodies and must survive unlinking. -/
  retained : Array Name := #[]

/-- The closed-term cache `cache` without the insertions that a link made, from the cache `before`
the link to the cache `after` it: `before` with the entries that `cache` has in front of the
history of `after`, oldest first (`Lean.takeNewEntriesRev`), each bound to the name that `cache`
binds it to. Every insertion of the link is undone, however often it inserted an expression, and
the work after the link is kept: when `cache` is `after` with entries inserted by
`Lean.cacheClosedTermName`, the result is `before` with the same insertions in the same order, and
every expression of its history has a binding, as the replay of `Lean.closedTermCacheExt` requires
(which, unlike this function, conses the new entries newest first, so it reverses their order). -/
def restoreCache (cache before after : ClosedTermCache) : ClosedTermCache :=
  (takeNewEntriesRev cache.revExprs after.revExprs).foldl (init := before) fun s e =>
    match cache.map.find? e with
    | some c =>
      { map := s.map.insert e c, constNames := s.constNames.insert c, revExprs := e :: s.revExprs }
    | none => s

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

/-- Runs `passes` in their order on the mono-phase declarations `decls`, each pass in its phase
and followed by the checks that it always runs (`Pass.shouldAlwaysRunCheck`), as
`Lean.Compiler.LCNF.main` runs the passes of its pass manager; the declarations at the end, which
must be impure. -/
def runPasses (passes : Array Compiler.LCNF.Pass) (decls : Array (Compiler.LCNF.Decl .pure)) :
    Compiler.LCNF.CompilerM (Array (Compiler.LCNF.Decl .impure)) := do
  let mut state : (pu : Compiler.LCNF.Purity) × Array (Compiler.LCNF.Decl pu) := ⟨.pure, decls⟩
  for pass in passes do
    let current := state
    -- Extraction can introduce new calls after the stored declaration was checked.
    -- Check the actual input in the environment that will lower it.
    if pass.phaseOut == .impure then
      if let ⟨.pure, inputs⟩ := current then
        for input in inputs do
          if let some name := (unresolvedReferences (← getEnv) input)[0]? then
            throwError "{input.name} refers to {name} before {pass.name}, but it is not available"
    let decls ← Compiler.LCNF.withPhase pass.phase do
      current.fst.withAssertPurity pass.phase.toPurity fun h => pass.run (h ▸ current.snd)
    state := ⟨_, decls⟩
    Compiler.LCNF.withPhase pass.phaseOut <|
      Compiler.LCNF.checkpoint pass.name decls pass.shouldAlwaysRunCheck
  match state with
  | ⟨.impure, decls⟩ => return decls
  | ⟨.pure, _⟩ => throwError "the passes after `saveMono` do not end in the impure phase"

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

/-- Whether `name` is an auxiliary name `f ++ <start><n>` of the compiler: `start` begins its last
component, the last one before the macro scopes when `f` has macro scopes (`Lean.Name.append` keeps
them at the end). -/
def auxiliaryForm (start : String) (name : Name) : Bool :=
  match name.eraseMacroScopes with
  | .str _ last => last.startsWith start
  | _ => false

/-- Whether `name` has the form of the closed terms that Lean's closed-term extraction adds
(`Lean.Compiler.LCNF.extractClosed`), `f._closed_<n>`. -/
def closedTermForm : Name → Bool := auxiliaryForm "_closed_"

/-- Whether `name` has the form of the constants that Lean's boxing pass adds for a boxed scalar
(`Lean.Compiler.LCNF.ExplicitBoxing`), `f._boxed_const_<n>`. The boxed scalar can be a closed term,
so a function can read a closed term through such a constant alone, as an array literal reads its
elements of type `Float`. -/
def boxedConstantForm : Name → Bool := auxiliaryForm "_boxed_const_"

/-- The closed terms that the compiled function `g` reads in the IR that `source` stores
(`Lean.IR.findEnvDecl`), directly or through the closed terms and the boxed constants
(`boxedConstantForm`) they read, each after the closed terms that it reads, without repetition. All
of them are found, however long the chain is: a function compiled without one of them in the cache
gets other closed terms than its module has. -/
def storedClosedTerms (source : Environment) (g : Name) : Array Name :=
  Id.run do
    let reads (c : Name) : Array (Name × Bool) :=
      match IR.findEnvDecl source c with
      | some (.fdecl (body := body) ..) =>
          ((irConstants body).filter fun n => closedTermForm n || boxedConstantForm n).reverse.map
            (·, false)
      | _ => #[]
    -- A name is pushed back with `true` above the names it reads, and a closed term is added to the
    -- order when it is popped with `true`, after them. A name enters `seen` once, so the loop ends.
    let mut pending := reads g
    let mut seen : NameSet := {}
    let mut order : Array Name := #[]
    repeat
      let some (c, read) := pending.back? | break
      pending := pending.pop
      if read then
        if closedTermForm c then order := order.push c
      else if !seen.contains c then
        seen := seen.insert c
        pending := pending.push (c, true) ++ reads c
    return order

/-- Whether the environment `env` can call `c`: it has a mono-phase declaration or an impure
signature of `c`. -/
def callable (env : Environment) (c : Name) : Bool :=
  (Compiler.LCNF.getDeclCore? env Compiler.LCNF.monoExt c).isSome ||
    (Compiler.LCNF.getSigCore? env Compiler.LCNF.impureSigExt c).isSome

/-- The body of the closed term `c` that `source` stores: the code of its mono-phase declaration,
when that declaration has a body and no parameter. -/
def storedClosedCode? (source : Environment) (c : Name) : Option (Compiler.LCNF.Code .pure) := do
  let stored ← Compiler.LCNF.getDeclCore? source Compiler.LCNF.monoExt c
  let .code code := stored.value | none
  guard stored.params.isEmpty
  return code

/-- The constants of the module of the mono-phase declaration `decl` (in `source`) with no
parameter that `decl` reads (`codeReferences`) and that the environment `env` has not compiled:
without a local impure declaration, not `@[extern]`, not a closed term, and with a body that
`source` stores (`storedClosedCode?`), without repetition. Lean finds that a closed term which
reads such a constant is a simple ground value (`Lean.Compiler.LCNF.isSimpleGroundDecl`, which no
module stores) only when the constant was compiled before it in the same environment, that is, in
the module of `decl`, so `linkCalleesWith` links them first; a constant of a third module is never
compiled before a reader in its module, and is not among them. -/
def uncompiledConstants (env source : Environment) (decl : Compiler.LCNF.Decl .pure) :
    Array Name :=
  match decl.value, source.getModuleIdxFor? decl.name with
  | .code code, some module =>
      (codeReferences code).foldl (init := #[]) fun names name =>
        if name == decl.name || names.contains name || isExtern env name ||
            isClosedTermName env name || source.getModuleIdxFor? name != some module ||
            ((Compiler.LCNF.impureExt.getState env).find? name).isSome ||
            (storedClosedCode? source name).isNone then names
        else names.push name
  | _, _ => #[]

/-- A declaration of `link` that is a simple ground value in the environment `env`
(`Lean.Compiler.LCNF.isSimpleGroundDecl`) and whose IR reads a simple ground value of a module other
than its own (in `source`; `module` for a declaration of no module), or one of no module that is
not in `link`, with that value. Lean's simple ground values are not stored with a module, so in its
own module such a declaration reads a value that is not static there, and is itself a once cell
that the module's initializer sets. -/
def foreignGround? (env source : Environment) (module : Option ModuleIdx) (link : Linked) :
    Option (Name × Name) :=
  link.declarations.findSome? fun n => do
    guard (Compiler.LCNF.isSimpleGroundDecl env n)
    let some (.fdecl (body := body) ..) := IR.findEnvDecl env n | none
    let own := source.getModuleIdxFor? n <|> module
    let c ← (irConstants body).find? fun c =>
      Compiler.LCNF.isSimpleGroundDecl env c &&
        match source.getModuleIdxFor? c with
        | some m => own != some m
        | none => !link.declarations.contains c
    return (n, c)

/-- Adds to the closed-term cache of the environment (`Lean.cacheClosedTermName`) the closed terms
that the compiled function `g` reads (`storedClosedTerms`) and that the current environment can
call (`callable`), under the expressions of their stored mono-phase declarations
(`storedClosedCode?`). Closed-term extraction keys its cache by these expressions
(`Lean.Compiler.LCNF.Code.toExpr`) and the cache is not stored with a module. `linkCalleeWith`
links first the closed terms that the environment cannot call, which a module of the module system
keeps private, so that they are callable here. The C emitter recognizes the reused names as closed
terms (`Lean.isClosedTermName`). -/
def cacheClosedTerms (source : Environment) (g : Name) : CoreM Unit := do
  for c in storedClosedTerms source g do
    let some code := storedClosedCode? source c | continue
    -- A module can share a closed term with a private declaration of another
    -- function. Reuse the name only when the lowering environment can call it.
    if callable (← getEnv) c then
      modifyEnv fun env => cacheClosedTermName env code.toExpr c

open Compiler.LCNF in
/-- Check every store of the final pass against its output and the local tables. A map
difference alone cannot distinguish a second store under an old key from no store. -/
private def checkStores (before after : Environment) (output : Array (Decl .impure)) :
    Except String Unit := do
  let (old, known) := declOrderExt.getState before
  let (order, recorded) := declOrderExt.getState after
  unless takeNewEntriesRev order old == output.toList.map (·.name) do
    throw "the recorded order differs from the final impure declarations"
  for d in output do
    if let some prior := (impureExt.getState before).find? d.name then
      if prior != d then throw s!"the compilation would replace the impure body of {d.name}"
      throw s!"the compilation would record {d.name} a second time"
    if known.contains d.name || !recorded.contains d.name ||
        (impureExt.getState after).find? d.name != some d ||
        (impureSigExt.getState after).find? d.name != some d.toSignature then
      throw s!"the local recording of {d.name} differs from the final impure declaration"
  unless recorded.size == known.size + output.size do
    throw "the compilation did not record distinct impure declarations"

/-- Check ownership against the destination, which may differ from the environment
that ran the passes. Unlinking may only remove entries introduced by this link. -/
private def checkDestination (target compiled : Environment) (names : Array Name) :
    Except String (Array Name) := do
  let mut retained := #[]
  for name in names do
    if let some prior := (Compiler.LCNF.impureExt.getState target).find? name then
      unless (Compiler.LCNF.impureExt.getState compiled).find? name == some prior do
        throw s!"the linked impure body of {name} differs from the local one"
      throw s!"{name} already has a local impure declaration"
    if (Compiler.LCNF.declOrderExt.getState target).2.contains name ||
        (Compiler.LCNF.monoExt.getState target).contains name ||
        (Compiler.LCNF.baseExt.getState target).contains name ||
        (IR.declMapExt.getState target).contains name then
      throw s!"{name} already has local compiler data"
    if let some prior := (Compiler.LCNF.impureSigExt.getState target).find? name then
      if let some d := (Compiler.LCNF.impureExt.getState compiled).find? name then
        unless prior == d.toSignature do
          throw s!"the linked signature of {name} differs from the local one"
      retained := retained.push name
  return retained

/-- The compilation of `linkCalleeWith` from the declarations that `source` stores, once the closed
terms that `g` reads are callable: the linked declarations of `g`, or, with the environment
unchanged, why `g` is not linked. -/
def linkStoredWith (hasHeader : Name → CoreM Bool) (g : Name) (source : Environment)
    (closedTerms : Bool) : CoreM (Except String Linked) := do
  let env0 ← getEnv
  let f := compiledOf source g
  -- The reason why `g` is not linked, from the reason why its compilation `f` is not.
  let why (reason : String) : String :=
    if f == g then reason else s!"the IR wrapper {g} of {f} is not linked: {reason}"
  let some stored := Compiler.LCNF.getDeclCore? source Compiler.LCNF.monoExt f
    | return .error (why s!"its module stores no mono-phase declaration of {f}")
  -- The boxing pass can generate a wrapper from a signature. Require a registered
  -- header proof for the wrapped external. Its actual call is still checked below.
  if (stored.value matches .extern ..) &&
      (f == g || !(← hasHeader f)) then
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
  let count ← try
    withOptions (Compiler.LCNF.compiler.extract_closed.set · extract) do
    Compiler.LCNF.CompilerM.run (phase := .mono) do
      let decls ← runPasses passes #[← stored.internalize]
      if let .error reason := checkStores env0 (← getEnv) decls then throwError "{reason}"
      discard <| IR.compile (← IR.toIR decls)
      pure decls.size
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
  unless impure.size == count do
    return ← failure "the added impure declarations differ from the recorded declarations"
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
  let retained ← match checkDestination env0 env declarations with
    | .ok retained => pure retained
    | .error reason => return ← failure reason
  return .ok { callee := g, declarations, retained
               ir := newKeys (IR.declMapExt.getState env0) (IR.declMapExt.getState env)
               caches := (closedTermCacheExt.getState env0, closedTermCacheExt.getState env) }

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
its module, as in its module's IR, instead of computing them in its body. A closed term that `g`
reads, directly or through other closed terms, and that the current environment cannot call
(`callable`), as a closed term that a module of the module system keeps private, of `g` or of
another function of its module, is linked first in the same way (`storedClosedTerms`, each after
the closed terms it reads), as a closed term of the cache, and its declarations are linked with
`g`; when one is not linked, `g` is not. An IR wrapper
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
* each final declaration has a fresh name locally, is recorded once in compilation order,
  and agrees with the stored impure body and signature,
* the compilation adds the impure LCNF declaration of `g`, whose signature is equal to the impure
  signature that the module of `g` stores (`Lean.Compiler.LCNF.impureSigExt`), and
* no declaration of the link (`g`, the closed terms linked with it and those that its
  compilation extracts) is a simple ground value that reads one of a module other than its own
  (`foreignGround?`): Lean compiles such a declaration in its own module as a once cell that the
  module's initializer sets. As every link is checked, a linked declaration is a static value
  here only when it is one in its module's C.

With `source?`, the stored declarations and signatures are read in that environment instead of
the current one: a module of the module system exports the mono-phase declaration of a function
without its body unless the function is transparent (`Lean.Compiler.LCNF.isDeclTransparent`), and
an environment that imports the modules at the private level (with their `.ir` data) has the
bodies. So the linked body of `g` is the one that the passes after `saveMono` in the current
compiler environment compute from the stored mono-phase declaration of `g`. No check compares it with the
impure body or the C code that the module of `g` compiled: an `.olean` stores no impure body
(`Lean.Compiler.LCNF.impureExt` is not persistent), and the passes after `saveMono` of the current
environment may differ from those of that module. -/
private def compileCalleeWith (hasHeader : Name → CoreM Bool) (g : Name)
    (source? : Option Environment := none) (closedTerms : Bool := false) :
    CoreM (Except String Linked) := do
  let env0 ← getEnv
  let source := source?.getD env0
  let mut closed : Array Linked := #[]
  if closedTerms then
    for c in storedClosedTerms source (compiledOf source g) do
      if callable (← getEnv) c then continue
      let some code := storedClosedCode? source c | continue
      -- Cached first, so that `c` is compiled as a closed term, without extraction.
      modifyEnv (cacheClosedTermName · code.toExpr c)
      match ← linkStoredWith hasHeader c source true with
      | .ok link => closed := closed.push { link with closedTerms := #[code.toExpr] }
      | .error reason =>
        setEnv env0
        return .error s!"the closed term {c} that {g} reads is not linked: {reason}"
  match ← linkStoredWith hasHeader g source closedTerms with
  | .ok link =>
    let link := { link with
      declarations := closed.foldr (·.declarations ++ ·) link.declarations
      retained := closed.foldr (·.retained ++ ·) link.retained
      ir := closed.foldr (·.ir ++ ·) link.ir
      closedTerms := closed.foldr (·.closedTerms ++ ·) link.closedTerms
      caches := (closedTermCacheExt.getState env0, link.caches.2) }
    -- A declaration is static here only when it is static in its module's C: refuse one that is
    -- static here by reading another module's static value. The converse is not checked.
    if let some (n, c) := foreignGround? (← getEnv) source (source.getModuleIdxFor? g) link then
      setEnv env0
      return .error s!"{n} would be a static value here, reading the static value {c} of \
        another module, but in its own module it is a once cell that the initializer sets"
    return .ok link
  | .error reason =>
    setEnv env0
    return .error reason

/-! ## `@[extern]` functions that a Lean function implements

The C function `s` of an `@[extern "s"]` function `f` can be a compiled Lean function `g` of another
module, exported under that name (`@[export s]`). Lean's library uses such pairs where a module
calls a function of a module that imports it, as `String.Internal.isEmpty` of
`Init.Data.String.Bootstrap`, which `String.Internal.isEmptyImpl` of `Init.Data.String.Defs`
implements. The C linker resolves the calls of `f` to `g` by the C name. The linker here does the
same: it finds `g` by the export attribute (`implementation?`), compares the declarations of the two
(`implementationMismatch?`), links the body of `g`, and lets the calls of `f` name `g`
(`redirectExtern`). The C of a call is the same text, a call of `s`; the C file now defines `s`.

Two functions of Lean's runtime library only pass their arguments on to an exported function
(`runtimeForwards`). The linker defines such a function as the declaration with that one call
(`forwardDeclaration`), so here too the C of a call is the same text. -/

/-- The C functions of Lean's runtime library whose whole body is a call of a compiled Lean
function, each with the C name of that function: `lean_array_to_list(a)` is
`lean_array_to_list_impl(lean_box(0), a)` and `lean_array_mk(l)` is
`lean_list_to_array(lean_box(0), l)` (`src/runtime/object.cpp`). The first argument stands for the
element type, an erased parameter, which the C call of the `@[extern]` function leaves out. -/
def runtimeForwards : List (String × String) :=
  [("lean_array_to_list", "lean_array_to_list_impl"), ("lean_array_mk", "lean_list_to_array")]

/-- The Lean function that implements an `@[extern]` function. -/
structure Implementation where
  /-- The function whose body runs. -/
  function : Name
  /-- The C name of the extern when it is a function of `runtimeForwards`, which calls `function`;
  `none` when `function` is exported under the C name of the extern itself. -/
  forward? : Option String := none

/-- The functions that `envs` export, by C name (`Lean.exportAttr`), those of their imported modules
and those of their main modules. -/
def exportedFunctions (envs : Array Environment) : Std.HashMap Name (Array Name) := Id.run do
  let add (found : Std.HashMap Name (Array Name)) (g symbol : Name) :=
    let others := found.getD symbol #[]
    if others.contains g then found else found.insert symbol (others.push g)
  let mut found := {}
  for env in envs do
    found := (exportAttr.ext.getState env).2.foldl add found
    for index in [0:env.header.moduleNames.size] do
      for (g, symbol) in exportAttr.ext.getModuleEntries env index do
        found := add found g symbol
  return found

/-- `type` without its annotations, among them the `@&` of a borrowed parameter. -/
partial def withoutAnnotations (type : Expr) : Expr :=
  type.replace fun
    | .mdata _ type => some (withoutAnnotations type)
    | _ => none

/-- Why the calls of the `@[extern]` function `f` cannot be calls of the function `g` with its C
name, read in the first of `envs` that knows each; `none` when they can. The two must have

* definitionally equal types after removing annotations and aligning universe parameters,
* impure signatures with the same result type and, parameter by parameter, the same type and the
  same borrow annotation, so that the same side releases each argument, and
* no erased parameter, unless the call is `forwarded` (`runtimeForwards`): the C call of an
  `@[extern]` function leaves an erased argument out (`Lean.Compiler.LCNF.EmitC`), and the C
  function of `g` takes it. -/
def implementationMismatch? (envs : Array Environment) (f g : Name) (forwarded : Bool := false) :
    Option String :=
  match envs.findSome? (·.find? f), envs.findSome? (·.find? g),
      envs.findSome? (Compiler.LCNF.getSigCore? · Compiler.LCNF.impureSigExt f),
      envs.findSome? (Compiler.LCNF.getSigCore? · Compiler.LCNF.impureSigExt g) with
  | some declared, some implemented, some call, some body =>
    let levels := declared.levelParams.map mkLevelParam
    let left := withoutAnnotations declared.type
    let right := withoutAnnotations <|
      if levels.length == implemented.levelParams.length then
        implemented.type.instantiateLevelParams implemented.levelParams levels
      else implemented.type
    -- Forward declarations may name an abbreviation for the function type.
    -- Ask the kernel only in an environment containing both declarations.
    -- The compiled signatures and their borrow annotations must still match.
    if levels.length != implemented.levelParams.length ||
        (left != right && !envs.any fun env =>
          env.find? f |>.any fun f' => f'.type == declared.type &&
            (env.find? g).any (fun g' => g'.type == implemented.type) &&
            (Kernel.isDefEq env {} left right).toOption == some true) then
      some s!"{f} and {g} have different types"
    else if call.type != body.type || call.params.map (·.type) != body.params.map (·.type) then
      some s!"{f} and {g} have different impure types"
    else if call.params.map (·.borrow) != body.params.map (·.borrow) then
      some s!"{f} and {g} borrow different parameters"
    else if !forwarded && call.params.any (·.type.isErased) then
      some s!"{f} has an erased parameter, which its C call leaves out"
    else none
  | _, _, _, _ => some s!"no declaration or impure signature of {f} or {g} is known"

/-- The function that implements the `@[extern]` function `f`: the one function that is exported
(`exported`) under the C name of `f` for the C backend, or under the C name that the runtime
function of that name calls (`runtimeForwards`). `none` when `f` has no C name or no function is
exported so (a function of `lean.h` or of the runtime); the reason when several are, or when the
declarations differ (`implementationMismatch?`). -/
def implementation? (envs : Array Environment) (exported : Std.HashMap Name (Array Name))
    (f : Name) : Except String (Option Implementation) := do
  let some symbol := envs.findSome? (getExternNameFor · `c f) | return none
  let exportedAs (symbol : String) := exported.getD (.mkSimple symbol) #[]
  let (target, forward?) := match exportedAs symbol, runtimeForwards.lookup symbol with
    | #[], some target => (target, some symbol)
    | _, _ => (symbol, none)
  match exportedAs target with
  | #[] => return none
  | #[g] =>
    if let some reason := implementationMismatch? envs f g forward?.isSome then
      throw s!"{g} is exported under the C name {target} for {f}, but {reason}"
    return some { function := g, forward? }
  | several => throw s!"several functions are exported under the C name {target} for {f}: {several}"

/-- The declaration `name` of a function of `runtimeForwards` for an `@[extern]` function with the
impure signature `signature`: its parameters are those that are not erased, as in the C call of
the extern, and its body returns the call of `g` with them and, for each erased parameter, a
variable that holds the erased value (`lean_box(0)`). -/
def forwardDeclaration (name : Name) (signature : Compiler.LCNF.Signature .impure) (g : Name) :
    CoreM (Compiler.LCNF.Decl .impure) := do
  let mut params := #[]
  let mut erased : Array (Compiler.LCNF.LetDecl .impure) := #[]
  let mut arguments := #[]
  for param in signature.params do
    let fvarId ← mkFreshFVarId
    if param.type.isErased then
      erased := erased.push ⟨fvarId, param.binderName, param.type, .erased⟩
    else params := params.push { param with fvarId }
    arguments := arguments.push (.fvar fvarId)
  let fvarId ← mkFreshFVarId
  let call := { fvarId, binderName := `result, type := signature.type, value := .fap g arguments }
  let value := .code (erased.foldr .let (.let call (.return fvarId)))
  return { signature with name, params, value, inlineAttr? := none }

/-- The environment `env` with the value `value?` of the attribute `attr` for the declaration
`name`, or with none, where Lean reads it (`Lean.ParametricAttribute.getParam?`): among the entries
of the module of `name` when the environment has a module index for `name`, and in the state of the
current module otherwise. An environment can have the index without the attribute: a module that is
reached only through a `meta import` is loaded from its `.ir` file alone, which lists the names of
its functions, and `getParam?` reads the entries of the `.olean` file.
These attributes are temporary and must stay on the current environment branch. The default
`.mainOnly` mode of a parametric attribute rejects writes during asynchronous proofs. -/
def withAttribute {α : Type} (attr : ParametricAttribute α) (env : Environment) (name : Name)
    (value? : Option α) : Environment :=
  match env.getModuleIdxFor? name with
  | some index => attr.ext.toEnvExtension.modifyState (asyncMode := .local) env fun state =>
      { state with importedEntries := state.importedEntries.modify index fun entries =>
          let others := entries.filter (·.1 != name)
          match value? with
          | some value => others.binInsert (fun a b => Name.quickLt a.1 b.1) (name, value)
          | none => others }
  | none => attr.ext.modifyState (asyncMode := .local) env fun (order, values) =>
      match value? with
      | some value => (name :: order, values.insert name value)
      | none => (order.erase name, values.erase name)

/-- The names a link has to undo. Only wrappers this invocation generated may be reused. -/
private structure Redirections where
  forwards : Std.HashMap String Name := {}
  saved : NameSet := {}

/-- Avoid even names that only have compiler data. Unlinking a wrapper must leave that data
untouched in both the caller's environment and the one used to compile imported definitions. -/
private partial def freshForward (env workshop : Environment) (base : Name) (i : Nat := 0) :
    Name :=
  let name := if i == 0 then base else base.appendIndexAfter i
  let taken (e : Environment) :=
    e.contains name || (e.getModuleIdxFor? name).isSome ||
    ((Compiler.LCNF.impureExt.getState e).find? name).isSome ||
    (Compiler.LCNF.getSigCore? e Compiler.LCNF.impureSigExt name).isSome ||
    (Compiler.LCNF.getDeclCore? e Compiler.LCNF.monoExt name).isSome ||
    (Compiler.LCNF.getDeclCore? e Compiler.LCNF.baseExt name).isSome ||
    (Compiler.LCNF.declOrderExt.getState e).2.contains name ||
    (IR.findEnvDecl e name).isSome || (getExternAttrData? e name).isSome ||
    (getExportNameFor? e name).isSome
  if taken env || taken workshop then freshForward env workshop base (i + 1) else name

/-- Redirect the full calls of `f` reachable from `root` to its implementation. Runtime forwards
drop erased arguments and share one generated wrapper per C symbol. Save a caller once, before
its first redirection, even when a later link redirects another call to an earlier callee. -/
private def redirectExtern (root f : Name) (implementation : Implementation)
    (workshop : Environment) (changes : Redirections) :
    CoreM (Array (Compiler.LCNF.Decl .impure) × Array Name × Redirections) := do
  let mut changes := changes
  let (locals, _) ← Compiler.LCNF.collectUsedDecls #[root]
  let some signature ← Compiler.LCNF.getImpureSignature? f
    | throwError "no impure signature of {f} is stored"
  let mut target : Source.ResolvedCall := { function := implementation.function }
  let mut added := #[]
  if let some symbol := implementation.forward? then
    let env ← getEnv
    let known := changes.forwards[symbol]?
    let forward := match known with
      | some existing => existing
      | none => freshForward env workshop (f.str "_forward")
    target := { function := forward, dropped := signature.params.toList.map (·.type.isErased) }
    if known.isNone then
      let declaration ← forwardDeclaration forward signature implementation.function
      modifyEnv fun env =>
        let env := Compiler.LCNF.saveImpureDeclCore env declaration
        Compiler.LCNF.recordFinalImpureDecl
          (withAttribute exportAttr env forward (some (.mkSimple symbol))) forward
      added := #[forward]
      changes := { changes with forwards := changes.forwards.insert symbol forward }
  let to (n : Name) := if n == f then some target else none
  let mut redirected := #[]
  for declaration in locals do
    let changed := { declaration with value := declaration.value.mapCode (Source.redirect to) }
    unless changed == declaration do
      modifyEnv fun env => Compiler.LCNF.impureExt.modifyState env (·.insert changed.name changed)
      unless changes.saved.contains declaration.name do
        redirected := redirected.push declaration
        changes := { changes with saved := changes.saved.insert declaration.name }
  return (redirected, added, changes)

/-- The functions that the impure declaration `declaration` calls or applies partially. -/
def calledNames (declaration : Compiler.LCNF.Decl .impure) : CoreM (Array Name) := do
  let (_, names) ← (declaration.value.forCodeM (·.forM fun
    | .let binding _ => match binding.value with
      | .fap f .. | .pap f .. => modify (·.push f)
      | _ => pure ()
    | _ => pure ()) : StateRefT (Array Name) CoreM Unit).run #[]
  return names

/-- References followed by Lean's `collectUsedDecls`, including initializers. -/
private def calleeReferences (decl : Compiler.LCNF.Decl .impure) : CoreM (Array Name) := do
  let env ← getEnv
  let init := getBuiltinInitFnNameFor? env decl.name <|> getInitFnNameFor? env decl.name
  return (← calledNames decl) ++ init.toArray

/-- Check the collector's precondition before asking it for the ordered callees.
A local body takes precedence over an imported signature of the same name. -/
private partial def missingReference? (roots : Array Name) : CoreM (Option Name) := do
  return (← visit roots |>.run {}).1
where
  visit (names : Array Name) : StateRefT NameSet CoreM (Option Name) := do
    for name in names do
      if (← get).contains name then continue
      modify (·.insert name)
      if let some d ← Compiler.LCNF.getLocalImpureDecl? name then
        if let some missing ← visit (← calleeReferences d) then return some missing
      else if (← Compiler.LCNF.getImpureSignature? name).isNone then
        return some name
    return none

/-- Gives the current environment what it lacks to print the calls of the linked declarations of
`link`: for each of them and each function that they call, the impure signature and the C name (the
`@[extern]` or `@[export]` attribute, `withAttribute`) that `source` has, when it has none. The
result is `link` with the names that were given one. -/
def nameCallees (source : Environment) (link : Linked) : CoreM Linked := do
  let mut names := link.declarations
  for name in link.declarations do
    if let some declaration := (Compiler.LCNF.impureExt.getState (← getEnv)).find? name then
      names := names ++ (← calleeReferences declaration)
  let mut signatures := link.signatures
  let mut named := link.named
  for name in names.toList.eraseDups do
    let env ← getEnv
    if (Compiler.LCNF.getSigCore? env Compiler.LCNF.impureSigExt name).isNone then
      if let some signature := Compiler.LCNF.getSigCore? source Compiler.LCNF.impureSigExt name then
        modifyEnv (Compiler.LCNF.impureSigExt.addEntry · signature)
        signatures := signatures.push name
    if (getExternAttrData? env name).isNone && (getExportNameFor? env name).isNone then
      let extern? := getExternAttrData? source name
      let export? := getExportNameFor? source name
      if extern?.isSome || export?.isSome then
        modifyEnv fun env =>
          withAttribute exportAttr (withAttribute externAttr env name extern?) name export?
        named := named.push name
  return { link with signatures, named }

/-- Install the call metadata in the destination and check the reachable declarations
there. Restore the entire destination on failure, including compiler caches. -/
private def finishLink (target source : Environment) (link : Linked) :
    CoreM (Except String Linked) := do
  let link ← nameCallees source link
  if let some missing ← missingReference? #[link.callee] then
    setEnv target
    return .error s!"{link.callee} needs an impure declaration or signature for {missing}"
  return .ok link

/-- Compile a single callee and check its calls in the environment that will record it. -/
def linkCalleeWith (hasHeader : Name → CoreM Bool) (g : Name)
    (source? : Option Environment := none) (closedTerms : Bool := false) :
    CoreM (Except String Linked) := do
  let target ← getEnv
  match ← compileCalleeWith hasHeader g source? closedTerms with
  | .error why => return .error why
  | .ok link => finishLink target (source?.getD target) link

open Compiler.LCNF in
/-- Stage a carry without modifying the target. Use the workshop's compilation order
and require it to account for every linked body exactly once. -/
private def carryInto (target compiled : Environment) (link : Linked) :
    Except String (Linked × Environment) := do
  let linked := link.declarations
  let retained ← checkDestination target compiled linked
  let mut env := target
  for name in linked do
    if let some declaration := (baseExt.getState compiled).find? name then
      env := saveBaseDeclCore env declaration
    if let some declaration := (monoExt.getState compiled).find? name then
      env := saveMonoDeclCore env declaration
    if let some value := getSimpleGroundExpr compiled name then
      env := addSimpleGroundDecl env name value
  let (order, recorded) := declOrderExt.getState compiled
  let mut pending := linked.foldl (init := ({} : NameSet)) fun names name =>
    if (impureExt.getState compiled).contains name then names.insert name else names
  unless pending.contains link.callee do
    throw s!"the workshop has no linked impure body for {link.callee}"
  for name in order.reverse do
    unless linked.contains name do continue
    let some d := (impureExt.getState compiled).find? name
      | throw s!"the workshop recorded {name} without a body"
    unless pending.contains name && recorded.contains name && d.name == name &&
        (impureSigExt.getState compiled).find? name == some d.toSignature do
      throw s!"inconsistent workshop recording for {name}"
    pending := pending.erase name
    env := recordFinalImpureDecl (saveImpureDeclCore env d) name
  unless pending.isEmpty do
    throw "the workshop order omits linked impure declarations"
  for name in link.ir do
    if (IR.declMapExt.getState env).contains name then
      throw s!"{name} already has a local IR declaration"
    let some declaration := (IR.declMapExt.getState compiled).find? name
      | throw s!"the workshop has no IR declaration for {name}"
    env := IR.declMapExt.addEntry env declaration
  for expr in takeNewEntriesRev link.caches.2.revExprs link.caches.1.revExprs do
    if let some name := link.caches.2.map.find? expr then
      env := cacheClosedTermName env expr name
  let caches := (closedTermCacheExt.getState target, closedTermCacheExt.getState env)
  return ({ link with retained, caches }, env)

/-- Install the linked LCNF and IR declarations, static values and cache entries together,
or leave the current environment unchanged. -/
def carry (compiled : Environment) (link : Linked) : CoreM Linked := do
  let (link, env) ← ofExcept (carryInto (← getEnv) compiled link)
  setEnv env
  return link

/-- Whether `g` can be compiled in the environment `target` as in its module: `target` has a module
index for `g`, and the C name of `g` that `workshop` has. Without its `@[export]` attribute (see
`withAttribute`) Lean would infer other borrowed parameters for `g`. -/
def compilesHere (target workshop : Environment) (g : Name) : Bool :=
  (target.getModuleIdxFor? g).isSome && getExportNameFor? target g == getExportNameFor? workshop g

/-- Links `g` (`linkCalleeWith`) in the current environment when it can be compiled there
(`compilesHere`), and otherwise, or when it is refused there and `source?` is given, in `workshop`:
an environment that imports the module of `g` with all its data, with the bodies linked there
before. A module that calls an `@[extern]` function usually does not import its implementation, so
it does not know the types and the functions that the lowering of `g` reads. The declarations
compiled in the workshop are carried over (`carry`). In both cases every function that the linked
declarations call gets the C name of its module (`nameCallees`). The second component is the
workshop after the link. When `g` is not linked, both environments are unchanged and the reason is
that of the first attempt when both compilations fail. -/
def linkFrom (hasHeader : Name → CoreM Bool) (g : Name) (source? : Option Environment)
    (workshop : Environment) (closedTerms : Bool) :
    CoreM (Except String Linked × Environment) := do
  let target ← getEnv
  let mut refusal? : Option String := none
  if compilesHere target workshop g then
    match ← linkCalleeWith hasHeader g source? closedTerms with
    | .ok link => return (.ok link, workshop)
    | .error reason =>
      if source?.isNone then return (.error reason, workshop)
      refusal? := some reason
  setEnv workshop
  let result ← compileCalleeWith hasHeader g source? closedTerms
  let compiled ← getEnv
  setEnv target
  match result with
  | .ok link =>
    let (carried, env) ← match carryInto target compiled link with
      | .ok result => pure result
      | .error why => return (.error why, workshop)
    setEnv env
    match ← finishLink target compiled carried with
    | .ok link => return (.ok link, compiled)
    | .error why => return (.error why, workshop)
  | .error reason => return (.error (refusal?.getD reason), workshop)

/-- What `linkCalleesWith` did, and what the recording of the root has to do. -/
structure Links where
  /-- The functions linked, in the order of linking. -/
  linked : Array Linked := #[]
  /-- The functions that are not linked, each with the reason: the refused ones, and those that the root calls after the
  link and that the search did not try, or whose link it undid. -/
  unlinked : Array (Name × String) := #[]
  /-- Whether the recording has to leave the initializers of closed terms out (`EmitC.Resolve.collectUsedDeclsCut`)
  although it has room for them: the search ended before it had linked what they call, and the environment no longer
  shows it, since the links made for them are undone. When a recording with the initializers is too large as it is, its
  size alone decides, and this is `false`. -/
  cut : Bool := false

/-- Links (`linkCallee`) every compiled function of another module that the root `root` calls,
directly or through the functions linked before it (`otherModuleCallees`), trying at most `limit`
functions, with the stored declarations of `source?` (`linkFrom`). Before a function, the
functions that its stored declaration refers to and that the environment does not resolve
(`unresolvedReferences`) are linked, when `source?` stores them with a body. With `closedTerms`,
so are the constants of its own module that it reads and that the environment has not compiled
(`uncompiledConstants`), in the order in which its module compiled them before it, so that a
closed term which reads one is a static value when it is one in that module. A constant of a
third module is not linked ahead of it, and a function or constant whose link (with its closed
terms) has a declaration that would be a static value only here is not linked (`linkCalleeWith`,
`foreignGround?`). A constant linked ahead that is not linked is reported only when the root
calls it.

The functions are linked in the order in which `calledElsewhere` finds them. With
`recorded? = some declarations`, those that the root calls outside the initializers of closed terms
come first. Then come the functions that only such initializers call, all or none of them: when a
recording of the root with the initializers gets more than `declarations` declarations, or the
`limit` tries are used before all of these functions are tried, the environment is again the one
before the first of them and the recording leaves the initializers out (`Links.cut`).

An `@[extern]` function that the root calls and that a Lean function implements (`implementation?`,
among the functions that the environment and `source?` export) comes before the others, unless it
has a header row (`hasHeader`): its implementation is linked, by the same rules, and its calls
become calls of the implementation (`redirectExtern`). One whose implementation is refused or not
linked is reported with the reason; one without an implementation is not reported. Without
`recorded?`, neither is one that the search did not reach. -/
def linkSelectedWith (select? : Option BodySelection) (hasHeader : Name → CoreM Bool)
    (root : Name) (limit : Nat) (source? : Option Environment) (closedTerms : Bool)
    (recorded? : Option Nat) : CoreM Links := do
  let mut linked : Array Linked := #[]
  let mut changes : Redirections := {}
  let mut unlinked : Array (Name × String) := #[]
  -- A failed link restores the environment. Only a successful compilation can
  -- change the reachable signatures or their order.
  -- The constants linked ahead of their readers that were not linked.
  let mut ahead : Array Name := #[]
  -- The externs that keep their calls: without an implementation, or with one that is not linked.
  let mut kept : Array Name := #[]
  let start ← getEnv
  let mut workshop := source?.getD start
  let exported := Thunk.mk fun _ => exportedFunctions (#[start] ++ source?.toArray)
  let implementationOf (f : Name) : CoreM (Except String (Option Implementation)) := do
    if ← hasHeader f then return .ok none
    return implementation? (#[← getEnv] ++ source?.toArray) exported.get f
  -- The boxed wrapper of an extern calls the C function, so it can be linked when that function has
  -- a header row or an implementation.
  let hasBody (f : Name) : CoreM Bool := do
    if ← hasHeader f then return true
    return (← implementationOf f) matches .ok (some _)
  -- An implemented definition may have code only under its implementation name.
  -- A retry must start at the requested root in this very environment.
  if let some missing ← missingReference? #[root] then
    return { unlinked := #[(root, s!"no impure declaration or signature for {missing}")] }
  let inspect (chains : Bool) := calledIn #[root] chains select?
  let mut called ← inspect recorded?.isNone
  -- What is linked and refused before the calls that only initializers of closed terms make.
  let mut outside? : Option (Environment × Array Linked × Nat) := none
  let mut tried := 0
  -- Why the search ended before it had tried every call.
  let exhausted := s!"the root calls more than {limit} functions of other modules"
  let mut stop? : Option String := none
  repeat
    if let (some _, some declarations) := (outside?, recorded?) then
      if called.declarations > declarations then
        stop? := some "a recording with all of them is too large"
        break
    -- Without a rule for the recording, no extern is inspected once the tries are used.
    if recorded?.isNone && tried ≥ limit then
      stop? := some exhausted
      break
    let mut next? : Option (Name × Option (Name × Implementation)) := none
    for f in called.externs do
      if kept.contains f then continue
      match ← implementationOf f with
      | .ok (some implementation) =>
        next? := some (implementation.function, some (f, implementation))
        break
      | .ok none => kept := kept.push f
      | .error reason =>
        kept := kept.push f
        unlinked := unlinked.push (f, reason)
    let some (callee, extern?) := next? <|>
        (called.functions.find? fun g => !unlinked.any (·.1 == g)).map (·, none)
      | if recorded?.isNone || outside?.isSome then break
        outside? := some (← getEnv, linked, unlinked.size)
        called ← inspect true
        continue
    if tried ≥ limit then
      stop? := some exhausted
      break
    tried := tried + 1
    -- A function of another module that the stored declaration of `callee` refers to and that the
    -- environment does not resolve is linked first, following such references (at most `limit`),
    -- and with `closedTerms` so is a constant of another module that it reads.
    let mut g := callee
    let mut constant := false
    for _ in [0:limit] do
      let target ← getEnv
      let env := if compilesHere target workshop g then target else workshop
      let source := source?.getD env
      let some stored := Compiler.LCNF.getDeclCore? source Compiler.LCNF.monoExt
          (compiledOf source g) | break
      if let some next := (unresolvedReferences env stored).find? (fun name =>
          !unlinked.any (·.1 == name) && (Compiler.LCNF.getDeclCore? source Compiler.LCNF.monoExt
            name).any (·.value matches .code ..)) then
        g := next
        constant := false
      else if let some next := (if closedTerms then uncompiledConstants env source stored
          else #[]).find? (fun name => !unlinked.any (·.1 == name) && !ahead.contains name) then
        g := next
        constant := true
      else break
    let cache := closedTermCacheExt.getState (← getEnv)
    -- An implementation that is a local declaration already needs no link.
    let target ← getEnv
    let isLocal := ((Compiler.LCNF.impureExt.getState target).find? g).isSome
    let (result, compiled) ← if isLocal then
        let link : Linked := { callee := g, declarations := #[], ir := #[], caches := (cache, cache) }
        if let some missing ← missingReference? #[g] then
          pure (.error s!"{g} needs an impure declaration or signature for {missing}", workshop)
        else if g != callee then
          -- A reader compiled in the workshop can ask for a prerequisite
          -- already linked in the target. A no-op would leave the reader
          -- waiting for exactly the same declaration at every iteration.
          match linked.find? (·.declarations.contains g) with
          | none => pure (.error s!"no linked declaration to transfer for {g}", workshop)
          | some owner =>
            match carryInto workshop target owner with
            | .ok (_, updated) => pure (.ok link, updated)
            | .error why => pure (.error why, workshop)
        else pure (.ok link, workshop)
      else linkFrom hasBody g source? workshop closedTerms
    workshop := compiled
    let resolved? := if g == callee then extern? else none
    match result with
    | .ok link =>
      -- Only the workshop changed. The target already owns this link and
      -- its pending calls are unchanged.
      if isLocal && g != callee then continue
      let (redirected, added, updated) ← match resolved? with
        | some (f, implementation) => redirectExtern root f implementation workshop changes
        | none => pure (#[], #[], changes)
      changes := updated
      let extend (link : Linked) := { link with
        declarations := link.declarations ++ added
        named := link.named ++ added
        redirected := link.redirected ++ redirected }
      match if isLocal then linked.findIdx? (·.callee == g) else none with
      | some index => linked := linked.modify index extend
      | none => linked := linked.push (extend link)
      called ← inspect (recorded?.isNone || outside?.isSome)
    | .error reason =>
      if let some (f, _) := resolved? then
        kept := kept.push f
        unlinked := unlinked.push (f, s!"its implementation {g} is not linked: {reason}")
      else if constant && !called.functions.contains g then ahead := ahead.push g
      else unlinked := unlinked.push (g, reason)
  let some stop := stop? | return { linked, unlinked }
  let some declarations := recorded?
    | for g in called.functions do
        unless unlinked.any (·.1 == g) do unlinked := unlinked.push (g, stop)
      return { linked, unlinked }
  let mut refused := unlinked.size
  if let some (env, before, refusedBefore) := outside? then
    setEnv env
    linked := before
    refused := refusedBefore
  let outside ← inspect false
  let left ← inspect true
  -- The reason for a function that only an undone link calls goes with that link.
  unlinked := unlinked.extract 0 refused ++ (unlinked.extract refused).filter fun (g, _) =>
    left.functions.contains g || left.externs.contains g
  let why (g : Name) : String :=
    if outside.functions.contains g || outside.externs.contains g then stop
    else s!"only initializers of closed terms call it, and {stop}"
  for g in left.functions do
    unless unlinked.any (·.1 == g) do unlinked := unlinked.push (g, why g)
  for f in left.externs do
    unless kept.contains f || unlinked.any (·.1 == f) do
      match ← implementationOf f with
      | .ok (some _) => unlinked := unlinked.push (f, why f)
      | .ok none => pure ()
      | .error reason => unlinked := unlinked.push (f, reason)
  return { linked, unlinked
           cut := outside.declarations < left.declarations && left.declarations ≤ declarations }

/-- Removes the declarations of `linked` from the environment: the local LCNF declarations of the
base, mono and impure phases with their impure signatures and their places in the order of the
impure declarations (`Lean.Compiler.LCNF.declOrderExt`), and the local IR declarations; so the C
file of the module (`Lean.Compiler.LCNF.emitC`, which prints the local impure declarations) and its
`.olean` do not define the functions of other modules. The closed-term cache is restored too, in
the reverse order of linking (`restoreCache`), so that a later extraction does not read a linked
closed term by name: its map, names and history are those before the links, with the entries that
other work inserted after them. The calls of an `@[extern]` function that a link made calls of its
implementation are calls of that function again (`Linked.redirected`), and the signatures and C
names that a link gave the environment are removed (`Linked.signatures`, `Linked.named`). Signatures
already present before linking and constants that `certify` and `certified_decide` added for the
root are kept. -/
def unlinkCallees (linked : Array Linked) : CoreM Unit := do
  let names := linked.foldl (init := #[]) (· ++ ·.declarations)
  let ir := linked.foldl (init := #[]) (· ++ ·.ir)
  let signatures := linked.foldl (init := #[]) fun acc link =>
    acc ++ link.declarations.filter (!link.retained.contains ·) ++ link.signatures
  let named := linked.foldl (init := #[]) (· ++ ·.named)
  if names.isEmpty && ir.isEmpty && linked.all (·.redirected.isEmpty) then return
  modifyEnv fun env => Id.run do
    let mut env := env
    for name in names do
      env := Compiler.LCNF.impureExt.modifyState env (·.erase name)
      env := Compiler.LCNF.monoExt.modifyState env (·.erase name)
      env := Compiler.LCNF.baseExt.modifyState env (·.erase name)
    for name in signatures do
      env := Compiler.LCNF.impureSigExt.modifyState env (·.erase name)
    for name in named do
      env := withAttribute exportAttr (withAttribute externAttr env name none) name none
    env := Compiler.LCNF.declOrderExt.modifyState env fun (order, set) =>
      (order.filter (!names.contains ·), names.foldl (·.erase ·) set)
    let irExt : PersistentEnvExtension IR.Decl IR.Decl (List IR.Decl × IR.DeclMap) :=
      IR.declMapExt
    env := irExt.modifyState env fun (entries, map) =>
      (entries.filter (!ir.contains ·.name), ir.foldl (·.erase ·) map)
    -- Each caller has a single snapshot, independent of callee order.
    for link in linked.reverse do
      for declaration in link.redirected.reverse do
        unless names.contains declaration.name do
          env := Compiler.LCNF.impureExt.modifyState env (·.insert declaration.name declaration)
    env := closedTermCacheExt.modifyState env fun cache =>
      linked.foldr (init := cache) fun link cache => restoreCache cache link.caches.1 link.caches.2
    return env

/-- Link all reachable bodies with the supplied header lookup. The full graph
includes callees used only through function values. -/
def linkCalleesWith (hasHeader : Name → CoreM Bool) (root : Name) (limit : Nat := 64)
    (source? : Option Environment := none)
    (closedTerms : Bool := false) (recorded? : Option Nat := none) : CoreM Links :=
  linkSelectedWith none hasHeader root limit source? closedTerms recorded?

end CertiLean.Tactic.Decide
