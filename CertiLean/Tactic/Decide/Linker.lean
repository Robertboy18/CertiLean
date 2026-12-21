/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module
public import Lean
public import Lean.Compiler.LCNF.EmitUtil

public section

namespace CertiLean.Tactic.Decide

open Lean

/-!
# Recompiling imported functions

The linker depends only on Lean. Callers supply the header lookup used to
decide whether an external function has a supported boxing wrapper.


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
  /-- The expressions under which the closed terms among `declarations` that the environment could
  not call were added to the closed-term cache (`Lean.cacheClosedTermName`), in that order. -/
  closedTerms : Array Expr := #[]
  /-- The closed-term cache (`Lean.closedTermCacheExt`) before the link and right after it, which
  `unlinkCallees` restores (`restoreCache`). -/
  caches : ClosedTermCache × ClosedTermCache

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

/-- Whether `name` has the form of the closed terms that Lean's closed-term extraction adds
(`Lean.Compiler.LCNF.extractClosed`): its last component is `_closed_<n>`. -/
def closedTermForm : Name → Bool
  | .str _ last => last.startsWith "_closed_"
  | _ => false

/-- The closed terms that the compiled function `g` reads in the IR that `source` stores
(`Lean.IR.findEnvDecl`), directly or through the closed terms they read, each after the closed
terms that it reads, without repetition, in at most `limit` steps. -/
def storedClosedTerms (source : Environment) (g : Name) (limit : Nat := 256) : Array Name :=
  Id.run do
    let reads (c : Name) : Array (Name × Bool) :=
      match IR.findEnvDecl source c with
      | some (.fdecl (body := body) ..) =>
          ((irConstants body).filter closedTermForm).reverse.map (·, false)
      | _ => #[]
    -- A closed term is pushed back with `true` above the closed terms it reads, and is added to
    -- the order when it is popped with `true`, after them.
    let mut pending := reads g
    let mut seen : Array Name := #[]
    let mut order : Array Name := #[]
    for _ in [0:limit] do
      let some (c, read) := pending.back? | break
      pending := pending.pop
      if read then
        order := order.push c
      else if !seen.contains c then
        seen := seen.push c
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
def cacheClosedTerms (source : Environment) (g : Name) (limit : Nat := 256) : CoreM Unit := do
  for c in storedClosedTerms source g limit do
    let some code := storedClosedCode? source c | continue
    -- A module can share a closed term with a private declaration of another
    -- function. Reuse the name only when the lowering environment can call it.
    if callable (← getEnv) c then
      modifyEnv fun env => cacheClosedTermName env code.toExpr c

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
def linkCalleeWith (hasHeader : Name → CoreM Bool) (g : Name)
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

/-- Links (`linkCallee`) every compiled function of another module that the root `root` calls,
directly or through the functions linked before it (`otherModuleCallees`), trying at most `limit`
functions, with the stored declarations of `source?` (`linkCallee`): the functions linked, in the
order of linking, and the functions not linked, each with the reason. Before a function, the
functions that its stored declaration refers to and that the environment does not resolve
(`unresolvedReferences`) are linked, when `source?` stores them. With `closedTerms`, so are the
constants of its own module that it reads and that the environment has not compiled
(`uncompiledConstants`), in the order in which its module compiled them before it, so that a
closed term which reads one is a static value when it is one in that module. A constant of a
third module is not linked ahead of it, and a function or constant whose link (with its closed
terms) has a declaration that would be a static value only here is not linked (`linkCalleeWith`,
`foreignGround?`). A constant linked ahead that is not linked is reported only when the root
calls it. -/
def linkCalleesWith (hasHeader : Name → CoreM Bool) (root : Name) (limit : Nat := 64)
    (source? : Option Environment := none)
    (closedTerms : Bool := false) :
    CoreM (Array Linked × Array (Name × String)) := do
  let mut linked : Array Linked := #[]
  let mut unlinked : Array (Name × String) := #[]
  -- A failed link restores the environment. Only a successful compilation can
  -- change the reachable signatures or their order.
  -- The constants linked ahead of their readers that were not linked.
  let mut ahead : Array Name := #[]
  let mut callees ← otherModuleCallees #[root]
  for _ in [0:limit] do
    let some callee := callees.find? fun g => !unlinked.any (·.1 == g)
      | break
    -- A function of another module that the stored declaration of `callee` refers to and that the
    -- environment does not resolve is linked first, following such references (at most `limit`),
    -- and with `closedTerms` so is a constant of another module that it reads.
    let mut g := callee
    let mut constant := false
    for _ in [0:limit] do
      let env ← getEnv
      let source := source?.getD env
      let some stored := Compiler.LCNF.getDeclCore? source Compiler.LCNF.monoExt
          (compiledOf source g) | break
      if let some next := (unresolvedReferences env stored).find? (fun name =>
          !unlinked.any (·.1 == name) &&
            (Compiler.LCNF.getDeclCore? source Compiler.LCNF.monoExt name).isSome) then
        g := next
        constant := false
      else if let some next := (if closedTerms then uncompiledConstants env source stored
          else #[]).find? (fun name => !unlinked.any (·.1 == name) && !ahead.contains name) then
        g := next
        constant := true
      else break
    match ← linkCalleeWith hasHeader g source? closedTerms with
    | .ok link =>
      linked := linked.push link
      callees ← otherModuleCallees #[root]
    | .error reason =>
      if constant && !callees.contains g then ahead := ahead.push g
      else unlinked := unlinked.push (g, reason)
  for g in callees do
    unless unlinked.any (·.1 == g) do
      unlinked := unlinked.push (g, s!"the root calls more than {limit} functions of other modules")
  return (linked, unlinked)

/-- Removes the declarations of `linked` from the environment: the local LCNF declarations of the
base, mono and impure phases with their impure signatures and their places in the order of the
impure declarations (`Lean.Compiler.LCNF.declOrderExt`), and the local IR declarations; so the C
file of the module (`Lean.Compiler.LCNF.emitC`, which prints the local impure declarations) and its
`.olean` do not define the functions of other modules. The closed-term cache is restored too, in
the reverse order of linking (`restoreCache`), so that a later extraction does not read a linked
closed term by name: its map, names and history are those before the links, with the entries that
other work inserted after them. The constants that `certify` and `certified_decide` added for the
root are kept. -/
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
    env := closedTermCacheExt.modifyState env fun cache =>
      linked.foldr (init := cache) fun link cache => restoreCache cache link.caches.1 link.caches.2
    return env

end CertiLean.Tactic.Decide
