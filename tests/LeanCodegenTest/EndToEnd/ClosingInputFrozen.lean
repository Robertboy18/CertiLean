/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.EndToEnd.CallChain.Mid
import LeanCodegen.EndToEnd.Closing
import LeanCodegen.EndToEnd.Closing.Callee
import LeanCodegen.EndToEnd.Closing.Counted
import LeanCodegen.EndToEnd.Closing.Ground
import LeanCodegen.EndToEnd.Closing.GroundConstructor
import LeanCodegen.EndToEnd.Closing.GroundLiteral
import LeanCodegen.EndToEnd.Closing.GroundString
import LeanCodegen.EndToEnd.Closing.Module
import LeanCodegen.EndToEnd.Closing.Once
import LeanCodegen.EndToEnd.Closing.OnceCold
import LeanCodegen.EndToEnd.Closing.Shaped
import LeanCodegen.EndToEnd.Closing.ShapedLinked
import LeanCodegen.EndToEnd.Closing.ShapedModule
import LeanCodegen.EndToEnd.Closing.Wrapper
import LeanCodegen.EndToEnd.DefinedHeader
import LeanCodegen.Runtime.Contract.Closing
import LeanCodegen.Runtime.Contract.Header
import LeanCodegen.Source.Claim.ImageCall
import LeanCodegen.Source.Claim.ImmediateCall

/-!
# Frozen statements over `Closing.Input`

The structure `Closing.Input` has changed (its field `checks` holds
`Evaluation.DefinedChecks`, and the fields `filtered`, `kept`, `clight1`, `definable` are new), and
so did the statements of the declarations over it. This file states 51 of the old statements as
their frozen text, over namespace copies of the old definitions:

* `LeanCodegenTest.FrozenInput.Input` is the old structure, word for word, and
  `LeanCodegenTest.FrozenInput.Input.embed` the explicit embedding `Closing.Input.ofChecks` of its
  fields (also a coercion);
* the old definitions whose statement or body changed are copied word for word, under
  `LeanCodegenTest.FrozenInput.Input`, under `LeanCodegenTest.FrozenInput.<full name>` (`topInput`,
  `definedCertificate`, the two `readyCallee` and `BodyProfile.headerContract`, whose nested
  proofs are auxiliary declarations named under the copy) or with the suffix `_original`, each
  with its commutation
  `#commutes`: the copy at an old input is the new definition at its embedding, by `rfl` (checked by
  the kernel); the unchanged theorem `topInputReady` is restated at the frozen `topInput` (proved
  from the new one), as the frozen `topReady` names its callee by it;
* `#forward_input` adds, for every other declaration `Closing.Input.X` of an input, the forwarder
  `LeanCodegenTest.FrozenInput.Input.X` (the declaration at the embedding), so that the old dotted
  names resolve;
* every old theorem is restated, its binders of type `Input` over the old structure, under the name
  `<name>_original`, and proved from the new declaration (`frozen_by`); the instance
  `LeanCodegenTest.FrozenInput.Input.sameEmbed` (`SameInput` of the copy `program` and the program of
  the embedding, by `rfl`) stands where the old texts use `SameInput.refl`.

`#frozen_check` checks that the frozen texts are the old statements: for each frozen declaration it
computes the statement hash of its elaborated statement, after mapping the copies, the forwarders
and the old structure to the names they stand for and dropping the embedding (`sameEmbed` read as
`SameInput.refl`), and compares it with the hash of the old declaration given next to
its name; it also checks that each frozen theorem depends only on `propext`, `Classical.choice` and
`Quot.sound` (no `sorryAx`). `#frozen_rejected` is its mutation test: a weakened copy of one old
statement (an extra premise) has a different hash.

`#frozen_closure` checks that no declaration of `changedDecls` (the statement or body changed from
the frozen version to the tree of this file) other than the accepted ones is reached from the given roots
(through the types, the bodies of the definitions and the constructors they use). A commutation
listed after `with` reads a changed declaration at its frozen copy; a commutation with hypotheses
(its `∀` binders that the side `D ..` does not use) reads it only at occurrences where each
hypothesis is proved by a binder in scope or by a theorem `T.discharge<suffix>`, and reports the
other roots as CONDITIONAL. This file runs `#frozen_closure` only in its error test below. Not
checked here: proofs, and the statements of `tests/` declarations.

`Closing.Input`, `Closing.Input.mk` and `Closing.Input.checks` are checked as the old structure here;
the library keeps no declaration with their old statements.
-/

open Lean Meta Elab Command Tactic

namespace LeanCodegenTest.FrozenInput

/-- The old structure. -/
def oldInput : Name := `LeanCodegenTest.FrozenInput.Input
/-- The embedding. -/
def embedName : Name := `LeanCodegenTest.FrozenInput.Input.embed
/-- The instance `SameInput` of the copy `program` and the program of the embedding. -/
def sameEmbedName : Name := `LeanCodegenTest.FrozenInput.Input.sameEmbed
/-- The new structure. -/
def newInput : Name := `LeanCodegen.EndToEnd.Closing.Input

/-- The frozen name of a copy, a forwarder, the old structure or its fields: a copy
`LeanCodegenTest.FrozenInput.<full name>` is `<full name>`. -/
def oldName (n : Name) : Name :=
  let n := if (`LeanCodegenTest.FrozenInput.LeanCodegen).isPrefixOf n then
    n.replacePrefix `LeanCodegenTest.FrozenInput .anonymous else n
  let n := if oldInput.isPrefixOf n then n.replacePrefix oldInput newInput else n
  match n with
  | .str p s =>
    if s.endsWith "_original" then .str p (String.ofList (s.toList.take (s.length - 9))) else n
  | _ => n

/-- Drop the embedding (`embed x`, `List.map embed xs`) and rename to the old names. -/
partial def inv (e : Expr) : Expr :=
  e.replace fun s =>
    if s.isAppOfArity embedName 1 then some (inv s.appArg!)
    else if s.isAppOfArity sameEmbedName 1 then
      some (mkApp (mkConst ``LeanCodegen.EndToEnd.Closing.Input.SameInput.refl)
        (mkApp (mkConst ``LeanCodegen.EndToEnd.Closing.Input.program) (inv s.appArg!)))
    else if s.isAppOfArity ``List.map 4 && (s.getArg! 2).isConstOf embedName then
      some (inv (s.getArg! 3))
    else match s with
      | .const n ls => some (.const (oldName n) ls)
      | _ => none

/-! The statement hash of a declaration. -/

def hashLevel (ps : List Name) : Level → UInt64
  | .zero => 11
  | .succ l => mixHash 13 (hashLevel ps l)
  | .max a b => mixHash 17 (mixHash (hashLevel ps a) (hashLevel ps b))
  | .imax a b => mixHash 19 (mixHash (hashLevel ps a) (hashLevel ps b))
  | .param n => match ps.idxOf? n with
    | some i => mixHash 23 (UInt64.ofNat i)
    | none => mixHash 29 (hash n)
  | .mvar _ => 31

def hashLevels (ps : List Name) (ls : List Level) : UInt64 :=
  ls.foldl (fun h l => mixHash h (hashLevel ps l)) 37

def hashBinder : BinderInfo → UInt64
  | .default => 41 | .implicit => 43 | .strictImplicit => 47 | .instImplicit => 53

def hashNat (n : Nat) : UInt64 :=
  if n < 2 ^ 64 then mixHash 59 (UInt64.ofNat n) else mixHash 61 (hash (toString n))

unsafe def hashExpr (ps : List Name) (e : Expr) : StateM (Std.HashMap USize UInt64) UInt64 := do
  let k := ptrAddrUnsafe e
  if let some h := (← get)[k]? then return h
  let h ← match e with
    | .bvar i => pure (mixHash 2 (UInt64.ofNat i))
    | .fvar id => pure (mixHash 3 (hash id.name))
    | .mvar id => pure (mixHash 5 (hash id.name))
    | .sort l => pure (mixHash 7 (hashLevel ps l))
    | .const n ls => pure (mixHash 71 (mixHash (hash n) (hashLevels ps ls)))
    | .app f a => do pure (mixHash 73 (mixHash (← hashExpr ps f) (← hashExpr ps a)))
    | .lam _ t b bi => do
      pure (mixHash 79 (mixHash (mixHash (← hashExpr ps t) (← hashExpr ps b)) (hashBinder bi)))
    | .forallE _ t b bi => do
      pure (mixHash 83 (mixHash (mixHash (← hashExpr ps t) (← hashExpr ps b)) (hashBinder bi)))
    | .letE _ t v b _ => do
      pure (mixHash 89 (mixHash (← hashExpr ps t) (mixHash (← hashExpr ps v) (← hashExpr ps b))))
    | .lit (.natVal n) => pure (mixHash 97 (hashNat n))
    | .lit (.strVal s) => pure (mixHash 101 (hash s))
    | .mdata _ b => hashExpr ps b
    | .proj s i b => do
      pure (mixHash 103 (mixHash (hash s) (mixHash (UInt64.ofNat i) (← hashExpr ps b))))
  modify (·.insert k h)
  return h

unsafe def hashOfImpl (ps : List Name) (e : Expr) : UInt64 := (hashExpr ps e |>.run' {}).run

@[implemented_by hashOfImpl] opaque hashOf (ps : List Name) (e : Expr) : UInt64

def hex (h : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 h.toNat)
  "".pushn '0' (16 - s.length) ++ s

def endsInSort (t : Expr) : Bool := t.getForallBody.consumeMData.isSort

/-- The statement hash of the declaration, after `inv`. -/
def stmtHash (env : Environment) (ci : ConstantInfo) : String :=
  let ps := ci.levelParams
  let th := hashOf ps (inv ci.type)
  match ci with
  | .inductInfo v =>
    let cs := v.ctors.foldl (fun h c => match env.find? c with
      | some cc => mixHash h (mixHash (hash (oldName c)) (hashOf cc.levelParams (inv cc.type)))
      | none => mixHash h (hash (oldName c))) 107
    hex (mixHash th (mixHash (UInt64.ofNat v.numParams) (mixHash (UInt64.ofNat v.numIndices) cs)))
  | .defnInfo d =>
    hex (if endsInSort ci.type then mixHash th (mixHash 109 (hashOf ps (inv d.value))) else th)
  | _ => hex th

/-! The embedding of the arguments and the proofs from the new declarations. -/

/-- An old input as a new one (`embed`), a list of old inputs as a list of new ones. -/
def embedArg (x : Expr) : MetaM Expr := do
  let t ← whnfR (← inferType x)
  if t.isConstOf oldInput then return mkApp (mkConst embedName) x
  if t.isAppOfArity ``List 1 && t.appArg!.isConstOf oldInput then
    return mkAppN (mkConst ``List.map [Level.zero, Level.zero])
      #[mkConst oldInput, mkConst newInput, mkConst embedName, x]
  return x

/-- The last local whose name is `n` (up to macro scopes). -/
def findLocal (n : Name) : MetaM (Option LocalDecl) := do
  let mut found := none
  for d in ← getLCtx do
    if !d.isImplementationDetail && d.userName.eraseMacroScopes == n then found := some d
  return found

/-- The declaration `name` applied: each argument a local of the same name (`embedArg`), an
argument `header_eq` by `rfl`, the others by unifying its conclusion with `target` and by instance
synthesis; the arguments left are returned as goals. -/
def applyNew (name : Name) (target? : Option Expr) : MetaM (Expr × Array MVarId) := do
  let info ← getConstInfo name
  let us ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  let type := info.type.instantiateLevelParams info.levelParams us
  let names := type.getForallBinderNames
  let (ms, bis, concl) ← forallMetaTelescope type
  for m in ms, n in names do
    if ← m.mvarId!.isAssigned then continue
    match ← findLocal n with
    | some d =>
      let v ← embedArg d.toExpr
      if ← isDefEq (← inferType m) (← inferType v) then discard <| isDefEq m v
    | none =>
      if n == `header_eq then
        let t ← whnfR (← instantiateMVars (← inferType m))
        if let some (_, l, _) := t.eq? then
          let r ← mkEqRefl l
          if ← isDefEq (← inferType m) (← inferType r) then discard <| isDefEq m r
  if let some target := target? then
    unless ← isDefEq concl target do
      throwError "the conclusion of {name}{indentExpr concl}\ndoes not match{indentExpr target}"
  for m in ms, bi in bis do
    if bi.isInstImplicit && !(← m.mvarId!.isAssigned) then
      try discard <| isDefEq m (← synthInstance (← inferType m)) catch _ => pure ()
  let e ← instantiateMVars (mkAppN (mkConst name us) ms)
  let goals ← ms.filterMapM fun m => do
    if ← m.mvarId!.isAssigned then pure none else pure (some m.mvarId!)
  return (e, goals)

/-- `from_new d`: the goal by the declaration `d` (`applyNew`); its arguments left are goals. -/
elab "from_new " id:ident : tactic => do
  let name ← realizeGlobalConstNoOverloadWithInfo id
  let g ← getMainGoal
  let (_, g) ← g.intros
  g.withContext do
    let (e, goals) ← applyNew name (some (← g.getType))
    g.assign e
    replaceMainGoal goals.toList

/-- `frozen_by d`: `from_new d`, each argument left by a hypothesis (at an old input, at the
embedding of an old list), or by `rfl`. -/
macro "frozen_by " id:ident : tactic =>
  `(tactic| (from_new $id <;> first
    | assumption
    | rfl
    | (simp only [List.forall_mem_map]; assumption)
    | (rw [List.map_map]; assumption)
    | exact LeanCodegen.EndToEnd.Closing.headerCertificates _
    | exact $(mkIdent `LeanCodegenTest.FrozenInput.Input.forall_mem_embed_pair) (by assumption)
    | exact List.mem_map_of_mem (f := $(mkIdent `LeanCodegenTest.FrozenInput.Input.embed)) (by assumption)))

/-- `#commutes copy new`: the theorem `copy_embed`: the copy at its arguments is the new
declaration at their embedding (`applyNew`), by `rfl`, checked by the kernel. -/
elab "#commutes " c:ident n:ident : command => liftTermElabM do
  let copy ← realizeGlobalConstNoOverloadWithInfo c
  let new ← realizeGlobalConstNoOverloadWithInfo n
  let info ← getConstInfo copy
  let levels := info.levelParams.map Level.param
  let (type, proof) ← forallTelescope info.type fun xs _ => do
    -- an old input (the copy of `topInput`) is compared at its embedding
    let lhs ← embedArg (mkAppN (mkConst copy levels) xs)
    let (rhs, goals) ← applyNew new (some (← inferType lhs))
    for g in goals do
      unless ← g.assumptionCore do throwError "#commutes {copy}: argument left{indentExpr (← g.getType)}"
    let rhs ← instantiateMVars rhs
    if rhs.hasMVar then throwError "#commutes {copy}: {rhs} has metavariables"
    unless ← isDefEq lhs rhs do throwError "#commutes {copy}: not definitionally equal"
    return (← mkForallFVars xs (← mkEq lhs rhs), ← mkLambdaFVars xs (← mkEqRefl lhs))
  let declName := copy ++ `embed_eq
  addDecl (.thmDecl { name := declName, levelParams := info.levelParams, type, value := proof })

/-- The module-local caches of matchers (`Lean.Meta.Match.matcherExt`) and sparse `casesOn`
combinators (`Lean.Meta.sparseCasesOnCacheExt`), both private to their modules: run `x` with them
empty (`fresh`) or as they are, and restore them afterwards. The states are only held and set
back, never read. -/
private unsafe def withMatchCachesImpl (fresh : Bool) (x : CommandElabM Unit) :
    CommandElabM Unit := do
  let priv (m n : Name) : Name := (Name.num (`_private ++ m) 0) ++ n
  let env ← getEnv
  let matcher ← ofExcept <| env.evalConst (EnvExtension (PersistentHashMap Unit Unit)) (← getOptions)
    (priv `Lean.Meta.Match.Match `Lean.Meta.Match.matcherExt)
  let sparse ← ofExcept <| env.evalConst (EnvExtension (PersistentHashMap Unit Unit)) (← getOptions)
    (priv `Lean.Meta.Constructions.SparseCasesOn `Lean.Meta.sparseCasesOnCacheExt)
  let savedMatcher := matcher.getState env
  let savedSparse := sparse.getState env
  if fresh then
    modifyEnv fun env => sparse.modifyState (matcher.modifyState env fun _ => {}) fun _ => {}
  try x
  finally
    modifyEnv fun env =>
      sparse.modifyState (matcher.modifyState env fun _ => savedMatcher) fun _ => savedSparse

@[implemented_by withMatchCachesImpl]
private opaque withMatchCaches : Bool → CommandElabM Unit → CommandElabM Unit

/-- `#fresh_caches cmd`: `cmd` elaborated with the module's caches of auxiliary lemmas, matchers and
sparse `casesOn` combinators empty, so that no nested proof or matcher of an earlier copy here
stands for one of its own: its original, in another module than those copies, made its own. The caches are restored after `cmd`. -/
elab "#fresh_caches " cmd:command : command => do
  let saved := Meta.auxLemmasExt.getState (← getEnv)
  modifyEnv fun env => Meta.auxLemmasExt.modifyState env fun _ => {}
  try
    withMatchCaches true (elabCommand cmd)
  finally
    modifyEnv fun env => Meta.auxLemmasExt.modifyState env fun _ => saved

/-- `#kept_caches cmd`: `cmd` elaborated with the module's caches of auxiliary lemmas, matchers and
sparse `casesOn` combinators as they are, which are set back afterwards: a copy kept under its old
name makes its nested proofs and matchers as its original did, and none of them stands for one of a later
declaration here. -/
elab "#kept_caches " cmd:command : command => do
  let saved := Meta.auxLemmasExt.getState (← getEnv)
  try
    withMatchCaches false (elabCommand cmd)
  finally
    modifyEnv fun env => Meta.auxLemmasExt.modifyState env fun _ => saved

/-- The first explicit binder of type `Closing.Input`: its position. -/
def inputBinder? : Expr → Nat → Option Nat
  | .forallE _ t b bi, k =>
    if bi.isExplicit && t.isConstOf newInput then some k else inputBinder? b (k + 1)
  | _, _ => none

/-- `#forward_input x₁ ...`: for every declaration `Closing.Input.X` with an explicit argument of
type `Closing.Input`, not one of the `xᵢ`, a field, or generated, the forwarder
`LeanCodegenTest.FrozenInput.Input.X`: the declaration at the embedding of an old input (reducible). -/
elab "#forward_input " skip:ident* : command => liftTermElabM do
  let env ← getEnv
  let skip := skip.map (·.getId) ++
    #[`recording, `evaluation, `inlineClosure, `valid, `checks, `index, `index_lt, `filtered,
      `kept, `clight1, `definable, `mk, `ofChecks, `embed]
  let mut count := 0
  for (c, ci) in env.constants.toList do
    let .str p s := c | continue
    unless p == newInput do continue
    if skip.contains (.mkSimple s) || c.isInternalDetail || isPrivateName c then continue
    if ci matches .recInfo _ || ci matches .ctorInfo _ || isAuxRecursor env c ||
      isNoConfusion env c || (← isMatcher c) then continue
    let some k := inputBinder? ci.type 0 | continue
    let levels := ci.levelParams.map Level.param
    let fwd := oldInput ++ .mkSimple s
    if env.contains fwd then continue
    let (type, value) ← forallBoundedTelescope ci.type (some k) fun pre rest => do
      let .forallE bn _ body bi := rest | throwError "{c}: no input binder"
      withLocalDecl bn bi (mkConst oldInput) fun i => do
        let e := mkApp (mkConst embedName) i
        return (← mkForallFVars (pre.push i) (body.instantiate1 e),
          ← mkLambdaFVars (pre.push i) (mkAppN (mkConst c levels) (pre.push e)))
    if ci matches .thmInfo _ then
      addDecl (.thmDecl { name := fwd, levelParams := ci.levelParams, type, value })
    else
      addDecl (.defnDecl {
        name := fwd, levelParams := ci.levelParams, type := type, value := value,
        hints := ReducibilityHints.abbrev, safety := .safe })
      setReducibleAttribute fwd
    count := count + 1
  if count == 0 then throwError "#forward_input: no declaration of Closing.Input forwarded"

syntax (name := frozenCheck) "#frozen_check" (ppLine ident str)* : command
syntax (name := frozenRejected) "#frozen_rejected" (ppLine ident str)* : command

/-- `#frozen_check d₁ "h₁" ...`: the statement hash of each `dᵢ` (`stmtHash`) is `hᵢ`, the hash of the
old declaration in the frozen version. -/
elab_rules : command
  | `(#frozen_check $[$ns:ident $hs:str]*) => liftTermElabM do
    let env ← getEnv
    let mut bad : Array MessageData := #[]
    for n in ns, h in hs do
      let name ← realizeGlobalConstNoOverloadWithInfo n
      let got := stmtHash env (← getConstInfo name)
      unless got == h.getString do bad := bad.push m!"{name}: {got}, frozen {h.getString}"
      for a in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
          bad := bad.push m!"{name} depends on {a}"
    unless bad.isEmpty do throwError MessageData.joinSep bad.toList "\n"
    logInfo m!"checked {ns.size} frozen statements: each is the frozen statement of its \
      declaration, proved within [propext, Classical.choice, Quot.sound]"

/-- `#frozen_rejected d₁ "h₁" ...`: the mutation test: the statement hash of each `dᵢ` differs from
`hᵢ`. -/
elab_rules : command
  | `(#frozen_rejected $[$ns:ident $hs:str]*) => liftTermElabM do
    let env ← getEnv
    for n in ns, h in hs do
      let name ← realizeGlobalConstNoOverloadWithInfo n
      if stmtHash env (← getConstInfo name) == h.getString then
        throwError "{name}: accepted as the frozen statement"
    logInfo m!"rejected {ns.size} mutated statement(s)"

/-- The declarations whose statement or body changed from the frozen version to the tree of this file. -/
def changedDecls : List Name := [
    `LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.headerContract,
    `LeanCodegen.CompCert.V318.Concrete.Runtime.ContractLine.checkValue,
    `LeanCodegen.EmitC.GeneratedMain.InlineHeaderClight.resolveFreshIdentifier,
    `LeanCodegen.EmitC.GeneratedMain.InlineHeaderClight.resolveIdentifier,
    `LeanCodegen.EmitC.RuntimeHeaderClight.identifiers,
    `LeanCodegen.EndToEnd.CallChain.topInput,
    `LeanCodegen.EndToEnd.CallChain.topReady,
    `LeanCodegen.EndToEnd.Closing.Input,
    `LeanCodegen.EndToEnd.Closing.Input.BodyReady,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.bodiesRefine,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.bodiesRefineAt_mpzTied,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.contractCallRefinesTied_linked,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.contractCallRefines_linked,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.entryCountedRefines,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.entryCountedRefines_linked,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.exists_countedCallee,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundCallRefines,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundConstructorInitialRefines,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundConstructorInitialRuns,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundConstructorObjects,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundInitialRefines,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundLinkedCallRefines,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundStringInitialRefines,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundStringInitialRuns,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.headerContractCallRefines_linked,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.onceCellsCallRefines,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.onceCellsLinkedCallRefines,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.onceColdCallRefines,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.onceColdReadsCallRefines,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.readyCallee,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_images,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_silentImmediates,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_silentNatImmediates,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeReady.bodiesRefine,
    `LeanCodegen.EndToEnd.Closing.Input.CalleeReady.entryCountedRefines,
    `LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.entryCountedRefines,
    `LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.entryCountedRefines_linked,
    `LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.readyCallee,
    `LeanCodegen.EndToEnd.Closing.Input.checks,
    `LeanCodegen.EndToEnd.Closing.Input.constructorLiteralCheck,
    `LeanCodegen.EndToEnd.Closing.Input.findSymbol_pointerTarget,
    `LeanCodegen.EndToEnd.Closing.Input.groundReadCheck,
    `LeanCodegen.EndToEnd.Closing.Input.groundStringCheck,
    `LeanCodegen.EndToEnd.Closing.Input.headerProgram,
    `LeanCodegen.EndToEnd.Closing.Input.header_mem,
    `LeanCodegen.EndToEnd.Closing.Input.index,
    `LeanCodegen.EndToEnd.Closing.Input.mk,
    `LeanCodegen.EndToEnd.Closing.Input.of_constructorLiteralCheck,
    `LeanCodegen.EndToEnd.Closing.Input.of_groundReadCheck,
    `LeanCodegen.EndToEnd.Closing.Input.of_groundStringCheck,
    `LeanCodegen.EndToEnd.Closing.Input.program,
    `LeanCodegen.EndToEnd.Closing.Input.programCertificate,
    `LeanCodegen.EndToEnd.Closing.Input.shapedCallRefines_of_validateShaped,
    `LeanCodegen.EndToEnd.Closing.Input.shapedCallRefines_of_validateShaped_linked,
    `LeanCodegen.EndToEnd.Closing.Input.shapedModuleCallRefines_of_validateShaped,
    `LeanCodegen.EndToEnd.Closing.Input.withEvaluation,
    `LeanCodegen.EndToEnd.Closing.Input.wrapperCallRefines,
    `LeanCodegen.EndToEnd.Closing.bodyCertificate,
    `LeanCodegen.EndToEnd.Closing.moduleCallRefines,
    `LeanCodegen.EndToEnd.Closing.moduleCallRefines_linked,
    `LeanCodegen.EndToEnd.Closing.moduleCallRefines_linked_at,
    `LeanCodegen.EndToEnd.Closing.moduleEntryCountedRefines,
    `LeanCodegen.EndToEnd.Closing.moduleEntryCountedRefinesAt_linked,
    `LeanCodegen.EndToEnd.Closing.moduleEntryCountedRefines_linked,
    `LeanCodegen.EndToEnd.Evaluation.Valid.definedCertificate,
    `LeanCodegen.EndToEnd.Evaluation.Valid.definedProgram,
    `LeanCodegen.EndToEnd.Evaluation.Valid.mem_definedProgram,
    `LeanCodegen.EndToEnd.Examples.answer.codegen.input,
    `LeanCodegen.EndToEnd.Examples.choose.codegen.input,
    `LeanCodegen.EndToEnd.Examples.classify.codegen.input,
    `LeanCodegen.EndToEnd.Examples.colorCode.codegen.input,
    `LeanCodegen.EndToEnd.Examples.identity.codegen.input,
    `LeanCodegen.EndToEnd.Examples.mask.codegen.input,
    `LeanCodegen.EndToEnd.Examples.mixed.codegen.input,
    `LeanCodegen.EndToEnd.Examples.pick.codegen.input,
    `LeanCodegen.EndToEnd.Examples.second.codegen.input,
    `LeanCodegen.EndToEnd.GetOr0.getOr0.codegen.input,
    `LeanCodegen.EndToEnd.IsSome.isSome'.codegen.input,
    `LeanCodegen.Tactic.Codegen.Calls.intSlice,
    `LeanCodegen.Tactic.Codegen.Calls.unboxHeaderMember,
    `LeanCodegen.Tactic.Codegen.Module.addMembers,
    `LeanCodegen.Tactic.Codegen.callsInputOf,
    `LeanCodegen.Tactic.Codegen.certifyRecordedCostingWith,
    `LeanCodegen.Tactic.CountedPapTests.addTo_bodyReady,
    `LeanCodegenTest.Codegen.LinkCaller.callTagInput,
    `LeanCodegen.EmitC.ToClight.ofNatBodies,
    `LeanCodegen.EmitC.ToClight.definedFunctionNames,
    `LeanCodegen.EmitC.ToClight.headerDefinitions,
    `LeanCodegen.Tactic.Codegen.Calls.headerNodes,
    `LeanCodegen.Tactic.Codegen.Contract.contractCallee?,
    `LeanCodegen.Tactic.Codegen.Contract.holeReason?]

/-- The `∀` binders of `t` and its body, as `Expr.getForallBody` strips them. -/
def commTelescope : Expr → Array Name → Array Name × Expr
  | .forallE n _ b _, acc => commTelescope b (acc.push n)
  | e, acc => (acc, e)

/-- The hypotheses of a commutation of type `t` (`∀ .., F .. = D ..`): the positions and names
of its `∀` binders that the side `D ..` does not use. -/
def commHyps (t : Expr) : Array (Nat × Name) :=
  let (bs, body) := commTelescope t #[]
  match body.consumeMData.eq? with
  | some (_, _, r) =>
    let k := bs.size
    (Array.range k).filterMap fun i =>
      if r.hasLooseBVar (k - 1 - i) then none else some (i, bs[i]!.eraseMacroScopes)
  | none => #[]

/-- `ht` (a hypothesis instance) is proved by a local hypothesis (a binder above the occurrence) or
by a discharge `dn` of `dis`: its conclusion matches `ht` and the match assigns all its binders. -/
def provedBy (dis : Array Name) (ht : Expr) : MetaM Bool := do
  for ld in (← getLCtx) do
    if ld.isImplementationDetail then continue
    if ← withoutModifyingState (withReducible (isDefEq ld.type ht)) then return true
  for dn in dis do
    let ok ← withoutModifyingState do
      let dc ← getConstInfo dn
      let ty ← instantiateTypeLevelParams dc.toConstantVal
        (← dc.levelParams.mapM fun _ => mkFreshLevelMVar)
      let (ds, _, dt) ← forallMetaTelescope ty
      if !(← withReducible (isDefEq dt ht)) then return false
      ds.allM fun m => return !(← instantiateMVars m).hasExprMVar
    if ok then return true
  return false

/-- The occurrence `occ` (an application of `D`) is read at the frozen copy through the
commutation `T`, whose hypotheses are at the positions `hyps`: the side `D ..` of `T` matches
`occ` (its first arguments), the match assigns every binder of `T` other than the hypotheses, and
each hypothesis at those arguments is proved (`provedBy`). -/
def dischargedAt (T : Name) (hyps : Array Nat) (dis : Array Name) (occ : Expr) : MetaM Bool :=
  withoutModifyingState do
    let ci ← getConstInfo T
    let ty ← instantiateTypeLevelParams ci.toConstantVal
      (← ci.levelParams.mapM fun _ => mkFreshLevelMVar)
    let (ms, _, body) ← forallMetaTelescope ty
    let some (_, _, r) := body.consumeMData.eq? | return false
    let r := r.consumeMData
    let n := r.getAppNumArgs
    if occ.getAppNumArgs < n then return false
    let occ' := mkAppN occ.getAppFn (occ.getAppArgs.extract 0 n)
    unless ← withReducible (isDefEq r occ') do return false
    for i in [:ms.size] do
      if hyps.contains i then continue
      if (← instantiateMVars ms[i]!).hasExprMVar then return false
    for i in hyps do
      let ht ← instantiateMVars (← inferType ms[i]!)
      if ht.hasExprMVar then return false
      unless ← provedBy dis ht do return false
    return true

/-- Every occurrence of the constant `d` in `e` satisfies `ok`, called in the local context of the
binders above it with the occurrence's application (a bare `d` with no arguments). -/
partial def allOcc (d : Name) (ok : Expr → MetaM Bool) (e : Expr) : MetaM Bool := do
  if (e.find? (·.isConstOf d)).isNone then return true
  match e with
  | .app .. =>
    let f := e.getAppFn
    if f.isConstOf d then
      unless ← ok e do return false
    else
      unless ← allOcc d ok f do return false
    e.getAppArgs.allM (allOcc d ok)
  | .const .. => ok e
  | .lam n t b bi | .forallE n t b bi =>
    unless ← allOcc d ok t do return false
    withLocalDecl n bi t fun x => allOcc d ok (b.instantiate1 x)
  | .letE n t v b _ =>
    unless ← allOcc d ok t do return false
    unless ← allOcc d ok v do return false
    withLetDecl n t v fun x => allOcc d ok (b.instantiate1 x)
  | .mdata _ b | .proj _ _ b => allOcc d ok b
  | _ => return true

/-- The terms of a declaration that the closure walk reads: the type, and the value of a
definition (an inductive type's constructors are walked as declarations of their own). -/
def walkTerms : ConstantInfo → Array Expr
  | .defnInfo v => #[v.type, v.value]
  | ci => #[ci.type]

/-- `#frozen_closure accepted with t₁ ... : d₁ ...`: no declaration of `changedDecls` outside
`accepted` and the structure `Closing.Input` is reached from the `dᵢ`: through the types of the
declarations, the bodies of definitions, and the constructors of inductive types of the library, of
the frozen copies `LeanCodegenTest.FrozenInput.LeanCodegen.*` and of this file (not through the
embedding, an accepted declaration, or another declaration outside the library). Each `tᵢ` is a
commutation `∀ .., F .. = D ..` of a declaration `D` with its frozen copy
`F = LeanCodegenTest.FrozenInput.D`: `D` is read at `F`. A commutation with hypotheses (`commHyps`)
holds where they do: each `dᵢ` whose walk reaches an occurrence of `D` in a declaration's terms that
does not discharge them (`dischargedAt`) is reported CONDITIONAL, with the commutation, its
hypotheses and the declarations of those occurrences. -/
elab "#frozen_closure " acc:ident* " with " comms:ident* " : " ns:ident* : command =>
    liftTermElabM do
  let env ← getEnv
  let changed : NameSet := changedDecls.foldl (·.insert ·) {}
  let accepted : NameSet := acc.foldl (fun s n => s.insert n.getId) ((∅ : NameSet).insert newInput)
  let mut copyOf : NameMap Name := {}
  let mut condOf : NameMap (Name × Array (Nat × Name)) := {}
  for t in comms do
    let tn ← realizeGlobalConstNoOverloadWithInfo t
    let ci ← getConstInfo tn
    let some (_, l, r) := ci.type.getForallBody.consumeMData.eq?
      | throwError "{tn}: not a commutation `∀ .., F .. = D ..`"
    let (some f, some d) := (l.getAppFn.constName?, r.getAppFn.constName?)
      | throwError "{tn}: the sides are not constants applied"
    unless ci matches .thmInfo _ && f == `LeanCodegenTest.FrozenInput ++ d do
      throwError "{tn}: {f} is not the frozen copy of {d}"
    copyOf := copyOf.insert d f
    let hs := commHyps ci.type
    unless hs.isEmpty do condOf := condOf.insert d (tn, hs)
  -- the discharges `T.discharge<suffix>` of the commutations with hypotheses
  let condTs : NameSet := condOf.foldl (fun s _ th => s.insert th.1) {}
  let disOf : NameMap (Array Name) := env.constants.fold (init := {}) fun m n ci =>
    match n with
    | .str p s =>
      if ci matches .thmInfo _ && s.startsWith "discharge" && condTs.contains p then
        m.insert p (((m.find? p).getD #[]).push n)
      else m
    | _ => m
  let mut todo : Array Name := #[]
  for n in ns do todo := todo.push (← realizeGlobalConstNoOverloadWithInfo n)
  let roots := todo
  let mut seen : NameSet := {}
  let mut hits : Array Name := #[]
  let mut read : Array Name := #[]
  while h : todo.size > 0 do
    let c := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if c == embedName || accepted.contains c then continue
    if let some f := copyOf.find? c then read := read.push c; todo := todo.push f; continue
    if changed.contains c then hits := hits.push c; continue
    let inLib := (`LeanCodegenTest.FrozenInput.LeanCodegen).isPrefixOf c ||
      match env.getModuleIdxFor? c with
      | some i => env.header.moduleNames[i.toNat]!.getRoot == `LeanCodegen
      | none => true
    unless inLib do continue
    let some ci := env.find? c | continue
    let deps := match ci with
      | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
      | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray
      | _ => ci.type.getUsedConstants
    todo := todo ++ deps
  unless hits.isEmpty do throwError "changed declarations reached: {hits.toList}"
  -- per statement, the occurrences of a declaration read through a
  -- commutation with hypotheses that its walk reaches undischarged
  let mut disMemo : NameMap (Array (Name × Bool)) := {}
  let mut conditional : Array (Name × Array (Name × Name)) := #[]
  for root in roots do
    let mut vis : NameSet := {}
    let mut work : Array Name := #[root]
    let mut cs : Array (Name × Name) := #[]
    if condOf.contains root then cs := cs.push (root, root)
    while h : work.size > 0 do
      let c := work[work.size - 1]
      work := work.pop
      if vis.contains c then continue
      vis := vis.insert c
      if c == embedName || accepted.contains c then continue
      if let some f := copyOf.find? c then work := work.push f; continue
      if changed.contains c then continue
      let inLib := (`LeanCodegenTest.FrozenInput.LeanCodegen).isPrefixOf c ||
        match env.getModuleIdxFor? c with
        | some i => env.header.moduleNames[i.toNat]!.getRoot == `LeanCodegen
        | none => true
      unless inLib do continue
      let some ci := env.find? c | continue
      let deps := match ci with
        | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
        | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray
        | _ => ci.type.getUsedConstants
      for d in deps do
        let some (t, hs) := condOf.find? d | continue
        let mut ok := false
        match ((disMemo.find? c).getD #[]).find? (·.1 == d) with
        | some (_, b) => ok := b
        | none =>
          let dis := (disOf.find? t).getD #[]
          ok ← try (walkTerms ci).allM fun e => allOcc d (dischargedAt t (hs.map (·.1)) dis) e
            catch _ => pure false
          disMemo := disMemo.insert c (((disMemo.find? c).getD #[]).push (d, ok))
        unless ok do cs := cs.push (d, c)
      work := work ++ deps
    unless cs.isEmpty do conditional := conditional.push (root, cs)
  let sorted := read.qsort Name.lt
  let lines := String.join (sorted.toList.map fun n => s!"\n  {n}")
  -- one line per declaration read conditionally: its commutation and hypotheses, the declarations
  -- whose terms reach it undischarged, and the statements whose closure does
  let allDs := (conditional.foldl (fun a (_, cs) => a ++ cs.map (·.1)) #[]).qsort Name.lt
    |>.toList.eraseDups
  let condLines := String.join (allDs.map fun d =>
    let (t, hs) := (condOf.find? d).getD (d, #[])
    let rs := (conditional.filter (·.2.any (·.1 == d))).map (·.1) |>.qsort Name.lt
    let ys := (conditional.foldl (fun a (_, cs) => a ++ (cs.filter (·.1 == d)).map (·.2)) #[]).qsort
      Name.lt |>.toList.eraseDups
    let ws := ys.map fun y => if y == d then "the statement itself" else toString y
    let wh := ", ".intercalate (ws.take 3) ++ (if ws.length > 3 then s!" and {ws.length - 3} more" else "")
    let who := if rs.size == roots.size && roots.size > 1 then s!"all {roots.size} statements" else
      s!"{rs.size} of {roots.size}:" ++ String.join (rs.toList.map fun r => s!"\n    {r}")
    s!"\n  {d} by {t} ({", ".intercalate (hs.toList.map (toString ·.2))}) at {wh}: {who}")
  let condText := if conditional.isEmpty then "" else
    s!"\nCONDITIONAL ({conditional.size} of {roots.size}; read through a \
      commutation whose hypotheses are not discharged at the occurrence):{condLines}"
  logInfo m!"closure: no changed declaration is reached outside the {acc.size} \
    accepted;\nread at their frozen copies through their commutations ({sorted.size}):{lines}\
    {condText}"

end LeanCodegenTest.FrozenInput

-- `Closing.Input` (frozen; LeanCodegen/EndToEnd/Closing.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
namespace Closing
/-- `Closing.Input` (frozen; LeanCodegen/EndToEnd/Closing.lean), word for word. -/
structure _root_.LeanCodegenTest.FrozenInput.Input where
  recording : Recording
  evaluation : Evaluation
  inlineClosure : Bool
  valid : evaluation.Valid (Config.lp64With inlineClosure) recording
  checks : evaluation.Checks (Config.lp64WithFacts inlineClosure) recording
  index : Nat
  index_lt : index < evaluation.definitions.length

/-- The explicit embedding of an old input: `Closing.Input.ofChecks` of its fields. -/
def _root_.LeanCodegenTest.FrozenInput.Input.embed (old : LeanCodegenTest.FrozenInput.Input) : Input :=
  Input.ofChecks old.recording old.evaluation old.inlineClosure old.valid old.checks old.index
    old.index_lt

instance : Coe LeanCodegenTest.FrozenInput.Input Input := ⟨LeanCodegenTest.FrozenInput.Input.embed⟩
instance : Coe (List LeanCodegenTest.FrozenInput.Input) (List Input) := ⟨List.map LeanCodegenTest.FrozenInput.Input.embed⟩

/-- A property of the two members of a literal list of old inputs holds at their embeddings. -/
theorem _root_.LeanCodegenTest.FrozenInput.Input.forall_mem_embed_pair {p : Input → Prop} {a b : LeanCodegenTest.FrozenInput.Input}
    (h : ∀ o ∈ [a, b], p o.embed) : ∀ o ∈ [a.embed, b.embed], p o := by
  intro o mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact h a (by simp)
  · exact h b (by simp)
end Closing
end LeanCodegen.EndToEnd

#forward_input programCertificate program headerProgram program_eq_headerProgram groundReadCheck constructorLiteralCheck groundStringCheck BodyReady

-- `Closing.Input.programCertificate` (frozen; LeanCodegen/EndToEnd/Closing.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
namespace Closing
namespace Input
variable (input : LeanCodegenTest.FrozenInput.Input)
noncomputable def _root_.LeanCodegenTest.FrozenInput.Input.programCertificate :
    Program.Certificate input.recording.moduleName input.recording.declarationNames
      (input.evaluation.output input.recording) input.resolved input.runtime
      LP64ClightContext.context (Config.lp64WithFacts input.inlineClosure).header
      Config.lp64.main :=
  input.valid.programCertificate (Config.lp64WithFacts input.inlineClosure) input.checks

#commutes LeanCodegenTest.FrozenInput.Input.programCertificate LeanCodegen.EndToEnd.Closing.Input.programCertificate
end Input
end Closing
end LeanCodegen.EndToEnd

-- `Closing.Input.program` (frozen; LeanCodegen/EndToEnd/Closing.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
namespace Closing
namespace Input
variable (input : LeanCodegenTest.FrozenInput.Input)
noncomputable def _root_.LeanCodegenTest.FrozenInput.Input.program : CheckedProgram :=
  input.valid.program (Config.lp64WithFacts input.inlineClosure) input.checks

#commutes LeanCodegenTest.FrozenInput.Input.program LeanCodegen.EndToEnd.Closing.Input.program
end Input
end Closing
end LeanCodegen.EndToEnd

-- `Evaluation.Valid.definedCertificate` (frozen; LeanCodegen/EndToEnd/DefinedHeader.lean)
namespace LeanCodegen.EmitC.Program
open Lean
open LeanCodegen.CompCert.V318
end LeanCodegen.EmitC.Program
namespace LeanCodegen.EndToEnd
open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
namespace Evaluation.Valid
variable {cfg : Config} {r : Recording} {e : Evaluation}
def _root_.LeanCodegenTest.FrozenInput.LeanCodegen.EndToEnd.Evaluation.Valid.definedCertificate (valid : e.Valid cfg r) (facts : cfg.Facts)
    (checks : e.DefinedChecks facts r) :
    Program.Certificate r.moduleName r.declarationNames (e.output r)
      valid.section r.runtime cfg.context (facts.header.withoutDefined e.lowered.definitions)
      cfg.main where
  clight := valid.clightFile checks.render_eq
  strings := strings e
  program :=
    Program.assembled facts.helpers (facts.header.withoutDefined e.lowered.definitions) e.lowered
      (strings e) cfg.main
  assemble_eq := by
    refine Program.assemble_eq_ok facts.helpers_eq ?_ checks.resolved
    have nodup := Program.nodup_of_prelude
      (headerDefinitions := (facts.header.withoutDefined e.lowered.definitions).definitions)
      (((List.filter_sublist.append_left facts.helpers).map Prod.fst).nodup facts.prelude_nodup)
      ((((Program.withoutRepeatedDeclarations_sublist
        (facts.header.withoutDefined e.lowered.definitions).definitions
          e.lowered.definitions).append_left e.lowered.stringGlobals).map Prod.fst).nodup
            checks.own)
      checks.disjoint
    rwa [Program.withoutRepeatedDeclarations_idem] at nodup

#commutes LeanCodegenTest.FrozenInput.LeanCodegen.EndToEnd.Evaluation.Valid.definedCertificate LeanCodegen.EndToEnd.Evaluation.Valid.definedCertificate
end Evaluation.Valid
end LeanCodegen.EndToEnd

-- `definedProgram` (frozen; LeanCodegen/EndToEnd/DefinedHeader.lean)
namespace LeanCodegen.EmitC.Program
open Lean
open LeanCodegen.CompCert.V318
end LeanCodegen.EmitC.Program
namespace LeanCodegen.EndToEnd
open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
namespace Evaluation.Valid
variable {cfg : Config} {r : Recording} {e : Evaluation}
def definedProgram_original (valid : e.Valid cfg r) (facts : cfg.Facts)
    (checks : e.DefinedChecks facts r) : Concrete.CheckedProgram where
  input := (LeanCodegenTest.FrozenInput.LeanCodegen.EndToEnd.Evaluation.Valid.definedCertificate valid facts checks).program
  composites := facts.composites
  compositeCheck := facts.composites_eq

#commutes LeanCodegen.EndToEnd.Evaluation.Valid.definedProgram_original LeanCodegen.EndToEnd.Evaluation.Valid.definedProgram
end Evaluation.Valid
end LeanCodegen.EndToEnd

-- `Closing.Input.headerProgram` (frozen; LeanCodegen/EndToEnd/Closing/Shaped.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
open LeanCodegen.Simulation.Concrete.Heap (ShapeContext)
namespace Closing
namespace Input
noncomputable abbrev _root_.LeanCodegenTest.FrozenInput.Input.headerProgram (input : LeanCodegenTest.FrozenInput.Input) (inline : input.inlineClosure = true) :
    CheckedProgram :=
  input.programCertificate.lp64_headerCheckedProgram [] (inlineHeader_eq inline)

#commutes LeanCodegenTest.FrozenInput.Input.headerProgram LeanCodegen.EndToEnd.Closing.Input.headerProgram
end Input
end Closing
end LeanCodegen.EndToEnd

-- `Closing.Input.program_eq_headerProgram` (frozen; LeanCodegen/EndToEnd/Closing/Shaped.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
open LeanCodegen.Simulation.Concrete.Heap (ShapeContext)
namespace Closing
namespace Input
theorem _root_.LeanCodegenTest.FrozenInput.Input.program_eq_headerProgram (input : LeanCodegenTest.FrozenInput.Input) (inline : input.inlineClosure = true) :
    input.program = input.headerProgram inline :=
  CheckedProgram.eq_of_input rfl
end Input
end Closing
end LeanCodegen.EndToEnd

-- `Closing.Input.groundReadCheck` (frozen; LeanCodegen/EndToEnd/Closing/Ground.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
end Closing.Input
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
noncomputable def _root_.LeanCodegenTest.FrozenInput.Input.groundReadCheck (input : LeanCodegenTest.FrozenInput.Input) (names : List (Name × String)) : Bool :=
  decide ((names.map Prod.fst).Nodup) &&
    names.all fun entry =>
      match ToClight.pointerTarget? input.programCertificate.surfaceUnit.items entry.2 with
      | some target => !(names.map Prod.snd).contains target
      | none => false

#commutes LeanCodegenTest.FrozenInput.Input.groundReadCheck LeanCodegen.EndToEnd.Closing.Input.groundReadCheck
end Closing.Input
end LeanCodegen.EndToEnd

-- `Closing.Input.constructorLiteralCheck` (frozen; LeanCodegen/EndToEnd/Closing/GroundLiteral.lean)
namespace LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
end LeanCodegen.CompCert.V318.Concrete.Runtime
namespace LeanCodegen.EmitC.Program
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Global
open LeanCodegen.EmitC
end LeanCodegen.EmitC.Program
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.Source.Claim (Immediate)
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
noncomputable def _root_.LeanCodegenTest.FrozenInput.Input.constructorLiteralCheck (input : LeanCodegenTest.FrozenInput.Input) (names : List (Name × String)) : Bool :=
  names.all fun entry =>
    match (ToClight.pointerTarget? input.programCertificate.surfaceUnit.items entry.2).bind
        (ToClight.flatConstructor? input.programCertificate.surfaceUnit.items) with
    | some object =>
        input.recording.internalized.declarations.toList.any fun static =>
          decide (static.name = entry.1) &&
            match constructorLiteral? static with
            | some (tag, payloads) => isConstructorLiteralObject object tag payloads
            | none => false
    | none => false

#commutes LeanCodegenTest.FrozenInput.Input.constructorLiteralCheck LeanCodegen.EndToEnd.Closing.Input.constructorLiteralCheck
end Closing.Input
end LeanCodegen.EndToEnd

-- `Closing.Input.groundStringCheck` (frozen; LeanCodegen/EndToEnd/Closing/GroundString.lean)
namespace LeanCodegen.EmitC.ToClight
end LeanCodegen.EmitC.ToClight
namespace LeanCodegen.CompCert.V318.Concrete.Runtime
end LeanCodegen.CompCert.V318.Concrete.Runtime
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
#fresh_caches
noncomputable def _root_.LeanCodegenTest.FrozenInput.Input.groundStringCheck (input : LeanCodegenTest.FrozenInput.Input) (names : List (Name × String))
    (strings : List (Name × String)) : Bool :=
  names.all fun entry =>
    (strings.any fun string =>
      decide (string.1 = entry.1) &&
        (match ToClight.pointerGroundValue? input.programCertificate.surfaceUnit.items 1
            entry.2 with
          | some (.string data) => decide (data = string.2)
          | _ => false) &&
        input.recording.internalized.declarations.toList.any fun static =>
          decide (static.name = entry.1) && decide (stringLiteral? static = some string.2)) &&
      match ToClight.pointerTarget? input.programCertificate.surfaceUnit.items entry.2 with
      | some target =>
          match ToClight.findGlobalDefinition? input.programCertificate.surfaceUnit.items target with
          | some definition => definition.const
          | none => false
      | none => false

#commutes LeanCodegenTest.FrozenInput.Input.groundStringCheck LeanCodegen.EndToEnd.Closing.Input.groundStringCheck
end Closing.Input
end LeanCodegen.EndToEnd

-- `CallChain.topInput` (frozen; LeanCodegen/EndToEnd/CallChain/Mid.lean)
namespace LeanCodegen.EndToEnd.CallChain
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
noncomputable section
def _root_.LeanCodegenTest.FrozenInput.LeanCodegen.EndToEnd.CallChain.topInput : LeanCodegenTest.FrozenInput.Input where
  recording := recording
  evaluation := evaluation
  inlineClosure := false
  valid := valid
  checks := checks
  index := 2
  index_lt := by decide +kernel

#commutes LeanCodegenTest.FrozenInput.LeanCodegen.EndToEnd.CallChain.topInput LeanCodegen.EndToEnd.CallChain.topInput

/-- `topInputReady` at the frozen `topInput`: the frozen `topReady` names the callee
`topInputReady.callee` at the old input, as its original does at `topInput`. -/
theorem _root_.LeanCodegenTest.FrozenInput.LeanCodegen.EndToEnd.CallChain.topInputReady :
    LeanCodegenTest.FrozenInput.LeanCodegen.EndToEnd.CallChain.topInput.LineCalleeReady := by
  frozen_by LeanCodegen.EndToEnd.CallChain.topInputReady

end
end LeanCodegen.EndToEnd.CallChain

-- `Closing.Input.BodyReady` (frozen; LeanCodegen/EndToEnd/Closing/Callee.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing
namespace Input
variable (input : LeanCodegenTest.FrozenInput.Input)
variable {input}
variable (input) in
abbrev _root_.LeanCodegenTest.FrozenInput.Input.BodyReady (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (functions : Name → Option Clight.Function) (callee : GeneratedCallee input.program runtime) :
    Prop :=
  CalleeBodyReady input.programCertificate input.program runtime projectionIds [input.declaration]
    (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])) functions callee
    input.code

#commutes LeanCodegenTest.FrozenInput.Input.BodyReady LeanCodegen.EndToEnd.Closing.Input.BodyReady
end Input
end Closing
end LeanCodegen.EndToEnd

-- `CalleeEntryReady.readyCallee` (frozen; LeanCodegen/EndToEnd/Closing/Module.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
namespace Closing
namespace Input
variable {input : LeanCodegenTest.FrozenInput.Input}
#kept_caches
noncomputable def CalleeEntryReady.readyCallee_original (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (partialApplicationsReady :
      Nonempty
        (PartialApplicationReadiness.CodeReady (clightModel program runtime)
          input.directContext LP64ClightContext.context input.code))
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : LeanCodegen.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (lookup : functions input.declaration.name = some input.function)
    (bodyReady :
      CalleeBodyReady input.programCertificate program runtime projectionIds P primitives
        functions (ready.calleeWith body program runtime partialApplicationsReady) input.code) :
    ReadyCallee input.programCertificate program runtime projectionIds P primitives
      functions input.declaration where
  callee := ready.calleeWith body program runtime partialApplicationsReady
  declaration_eq := rfl
  baseContext_eq := rfl
  functionLookup := lookup
  ready := bodyReady

#commutes LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.readyCallee_original LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.readyCallee
end Input
end Closing
end LeanCodegen.EndToEnd

-- `Closing.Input.CalleeEntryReady.readyCallee` (frozen; LeanCodegen/EndToEnd/Closing/Module.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
namespace Closing
namespace Input
variable {input : LeanCodegenTest.FrozenInput.Input}
noncomputable def _root_.LeanCodegenTest.FrozenInput.LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.readyCallee (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    (partialApplicationsReady :
      Nonempty
        (PartialApplicationReadiness.CodeReady (clightModel program runtime)
          input.directContext LP64ClightContext.context input.code))
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : LeanCodegen.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (lookup : functions input.declaration.name = some input.function)
    (bodyReady :
      CalleeBodyReady input.programCertificate program runtime projectionIds P primitives
        functions (ready.calleeWith body program runtime partialApplicationsReady) input.code) :
    ReadyCallee input.programCertificate program runtime projectionIds P primitives
      functions input.declaration where
  callee := ready.calleeWith body program runtime partialApplicationsReady
  declaration_eq := rfl
  baseContext_eq := rfl
  functionLookup := lookup
  ready := bodyReady

#commutes LeanCodegenTest.FrozenInput.LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.readyCallee LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.readyCallee
end Input
end Closing
end LeanCodegen.EndToEnd

-- `LineCalleeReady.readyCallee` (frozen; LeanCodegen/EndToEnd/Closing/Module.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
namespace Closing
namespace Input
variable {input : LeanCodegenTest.FrozenInput.Input}
#kept_caches
noncomputable def LineCalleeReady.readyCallee_original (ready : input.LineCalleeReady)
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : LeanCodegen.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (lookup : functions input.declaration.name = some input.function)
    (bodyReady :
      CalleeBodyReady input.programCertificate program runtime projectionIds P primitives
        functions (ready.callee program runtime) input.code) :
    ReadyCallee input.programCertificate program runtime projectionIds P primitives
      functions input.declaration :=
  ready.toCalleeEntryReady.readyCallee_original ready.calleeBody ready.body.partialApplicationsReady lookup
    bodyReady

#commutes LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.readyCallee_original LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.readyCallee
end Input
end Closing
end LeanCodegen.EndToEnd

-- `Closing.Input.LineCalleeReady.toCalleeEntryReady` (frozen; LeanCodegen/EndToEnd/Closing/Module.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
namespace Closing
namespace Input
variable {input : LeanCodegenTest.FrozenInput.Input}
/-- `LineCalleeReady.toCalleeEntryReady` at an old input (a forwarder): the frozen
`LineCalleeReady.readyCallee` passes it, as its original passes the projection, as a constant
at its variables (the projection at `input.embed` would be a nested proof of the copy). -/
theorem _root_.LeanCodegenTest.FrozenInput.Input.LineCalleeReady.toCalleeEntryReady {input : LeanCodegenTest.FrozenInput.Input}
    (ready : input.LineCalleeReady) : input.embed.CalleeEntryReady :=
  _root_.LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.toCalleeEntryReady ready

noncomputable def _root_.LeanCodegenTest.FrozenInput.LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.readyCallee (ready : input.LineCalleeReady)
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : LeanCodegen.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (lookup : functions input.declaration.name = some input.function)
    (bodyReady :
      CalleeBodyReady input.programCertificate program runtime projectionIds P primitives
        functions (ready.callee program runtime) input.code) :
    ReadyCallee input.programCertificate program runtime projectionIds P primitives
      functions input.declaration :=
  LeanCodegenTest.FrozenInput.LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.readyCallee
    (LeanCodegenTest.FrozenInput.Input.LineCalleeReady.toCalleeEntryReady ready) ready.calleeBody ready.body.partialApplicationsReady lookup
    bodyReady

#commutes LeanCodegenTest.FrozenInput.LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.readyCallee LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.readyCallee
end Input
end Closing
end LeanCodegen.EndToEnd

-- `BodyProfile.headerContract` (frozen; LeanCodegen/Runtime/Contract/Header.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
namespace Closing
namespace Input
variable {input : LeanCodegenTest.FrozenInput.Input}
end Input
end Closing
end LeanCodegen.EndToEnd
namespace LeanCodegen.CompCert.V318.Concrete.Runtime
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
#kept_caches
noncomputable def BodyProfile.headerContract_original (input : LeanCodegenTest.FrozenInput.Input)
    (inline : input.inlineClosure = true) (globals : GlobalInfo) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) :
    BodyProfile input.program (EndToEnd.headerContractRuntime input.program entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (EndToEnd.Config.lp64WithFacts input.inlineClosure).header
      (Source.Model.prims.withPartialApply globals) where
  literal := some ⟨prims_withPartialApply_literalRefinement globals⟩
  boxing := some ⟨prims_withPartialApply_boxingRefinement globals⟩
  littleEndian := some ⟨rfl⟩
  boxHeader :=
    some ⟨GeneratedMain.InlineRuntimeHeaderClight.boxCertificate_of_build _ _ _
      (EndToEnd.inlineHeader_eq inline)⟩
  literalHeader :=
    some ⟨GeneratedMain.InlineRuntimeHeaderClight.literalCertificate_of_build _ _ _
      (EndToEnd.inlineHeader_eq inline)⟩
  setterHeader :=
    some ⟨by
      obtain ⟨ids, initialization⟩ :=
        GeneratedMain.InlineRuntimeHeaderClight.initializationBoundaryCertificate_of_build _ _ _
          (EndToEnd.inlineHeader_eq inline)
      exact ⟨{ ids, initialization }⟩⟩
  scalarBoxHeader :=
    some ⟨fun type =>
      GeneratedMain.InlineRuntimeHeaderClight.scalarBoxCertificate_of_build _ _ _ type
        (EndToEnd.inlineHeader_eq inline)⟩
  unreachableHeader :=
    some ⟨GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _
      (UnreachableHeaderClight.spec _)
      (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs
        (UnreachableHeaderClight.spec_mem_externalSpecs _) (by decide))
      (EndToEnd.inlineHeader_eq inline)⟩
  scalarBoxingLayer := some ⟨((DataRuntimeIncludes.dataRuntime _ _ _).lift _).scalarBoxing⟩
  constructorLayer := some ⟨((DataRuntimeIncludes.dataRuntime _ _ _).lift _).constructor⟩
  setterLayer := some ⟨((DataRuntimeIncludes.dataRuntime _ _ _).lift _).scalarSet⟩
  projectionHeader := some ⟨rfl⟩
  emittedProgram :=
    some ⟨input.program_eq_headerProgram inline ▸
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram input.programCertificate
        [] (EndToEnd.inlineHeader_eq inline)⟩
  composites := some ⟨input.program_eq_headerProgram inline ▸ rfl⟩
  externCalls := some ⟨fun _ _ _ _ _ call => call⟩
  decrement := some ⟨prims_withPartialApply_decrementRefinement globals⟩
  counts :=
    some ⟨⟨((DataRuntimeIncludes.dataRuntime _ _ _).lift _).refCount,
      EndToEnd.inlineOwnershipHeader (EndToEnd.inlineHeader_eq inline)⟩⟩
  setters := some (ScalarSetters.ofInlineBuild (EndToEnd.inlineHeader_eq inline))

#commutes LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.headerContract_original LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.headerContract
end LeanCodegen.CompCert.V318.Concrete.Runtime

-- `BodyProfile.headerContract` (frozen; LeanCodegen/Runtime/Contract/Header.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
namespace Closing
namespace Input
variable {input : LeanCodegenTest.FrozenInput.Input}
end Input
end Closing
end LeanCodegen.EndToEnd
namespace LeanCodegen.CompCert.V318.Concrete.Runtime
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
#fresh_caches
noncomputable def _root_.LeanCodegenTest.FrozenInput.LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.headerContract (input : LeanCodegenTest.FrozenInput.Input)
    (inline : input.inlineClosure = true) (globals : GlobalInfo) (entry : BlockAllocation)
    (entryHeap : LeanCodegen.Runtime.Heap) :
    BodyProfile input.program (EndToEnd.headerContractRuntime input.program entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (EndToEnd.Config.lp64WithFacts input.inlineClosure).header
      (Source.Model.prims.withPartialApply globals) where
  literal := some ⟨prims_withPartialApply_literalRefinement globals⟩
  boxing := some ⟨prims_withPartialApply_boxingRefinement globals⟩
  littleEndian := some ⟨rfl⟩
  boxHeader :=
    some ⟨GeneratedMain.InlineRuntimeHeaderClight.boxCertificate_of_build _ _ _
      (EndToEnd.inlineHeader_eq inline)⟩
  literalHeader :=
    some ⟨GeneratedMain.InlineRuntimeHeaderClight.literalCertificate_of_build _ _ _
      (EndToEnd.inlineHeader_eq inline)⟩
  setterHeader :=
    some ⟨by
      obtain ⟨ids, initialization⟩ :=
        GeneratedMain.InlineRuntimeHeaderClight.initializationBoundaryCertificate_of_build _ _ _
          (EndToEnd.inlineHeader_eq inline)
      exact ⟨{ ids, initialization }⟩⟩
  scalarBoxHeader :=
    some ⟨fun type =>
      GeneratedMain.InlineRuntimeHeaderClight.scalarBoxCertificate_of_build _ _ _ type
        (EndToEnd.inlineHeader_eq inline)⟩
  unreachableHeader :=
    some ⟨GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _
      (UnreachableHeaderClight.spec _)
      (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs
        (UnreachableHeaderClight.spec_mem_externalSpecs _) (by decide))
      (EndToEnd.inlineHeader_eq inline)⟩
  scalarBoxingLayer := some ⟨((DataRuntimeIncludes.dataRuntime _ _ _).lift _).scalarBoxing⟩
  constructorLayer := some ⟨((DataRuntimeIncludes.dataRuntime _ _ _).lift _).constructor⟩
  setterLayer := some ⟨((DataRuntimeIncludes.dataRuntime _ _ _).lift _).scalarSet⟩
  projectionHeader := some ⟨rfl⟩
  emittedProgram :=
    some ⟨input.program_eq_headerProgram inline ▸
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram input.programCertificate
        [] (EndToEnd.inlineHeader_eq inline)⟩
  composites := some ⟨input.program_eq_headerProgram inline ▸ rfl⟩
  externCalls := some ⟨fun _ _ _ _ _ call => call⟩
  decrement := some ⟨prims_withPartialApply_decrementRefinement globals⟩
  counts :=
    some ⟨⟨((DataRuntimeIncludes.dataRuntime _ _ _).lift _).refCount,
      EndToEnd.inlineOwnershipHeader (EndToEnd.inlineHeader_eq inline)⟩⟩
  setters := some (ScalarSetters.ofInlineBuild (EndToEnd.inlineHeader_eq inline))

#commutes LeanCodegenTest.FrozenInput.LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.headerContract LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.headerContract
end LeanCodegen.CompCert.V318.Concrete.Runtime

/-- The field `index` of an embedded input is its field `index`. -/
theorem LeanCodegenTest.FrozenInput.Input.embed_index (old : LeanCodegenTest.FrozenInput.Input) :
    old.embed.index = old.index :=
  rfl

/-- The copy `program` of an old input and the program of its embedding have the same input
(they are definitionally equal, `program.embed_eq`): the instance at the old texts that use
`SameInput.refl` at the old program; `#frozen_check` reads it as `SameInput.refl`. -/
instance LeanCodegenTest.FrozenInput.Input.sameEmbed (input : LeanCodegenTest.FrozenInput.Input) :
    LeanCodegen.EndToEnd.Closing.Input.SameInput input.program input.embed.program :=
  ⟨rfl⟩

-- `topReady` (frozen; LeanCodegen/EndToEnd/CallChain/Mid.lean)
namespace LeanCodegen.EndToEnd.CallChain
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
noncomputable section
theorem topReady_original {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : LeanCodegen.Runtime.Primitives} :
    CalleeBodyReady LeanCodegenTest.FrozenInput.LeanCodegen.EndToEnd.CallChain.topInput.programCertificate LeanCodegenTest.FrozenInput.LeanCodegen.EndToEnd.CallChain.topInput.program runtime projectionIds
      chainDeclarations primitives functions (LeanCodegenTest.FrozenInput.LeanCodegen.EndToEnd.CallChain.topInputReady.callee LeanCodegenTest.FrozenInput.LeanCodegen.EndToEnd.CallChain.topInput.program runtime)
      LeanCodegenTest.FrozenInput.LeanCodegen.EndToEnd.CallChain.topInput.code := by
  frozen_by LeanCodegen.EndToEnd.CallChain.topReady
end
end LeanCodegen.EndToEnd.CallChain

-- `bodyCertificate` (frozen; LeanCodegen/EndToEnd/Closing.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
namespace Closing
namespace Input
variable (input : LeanCodegenTest.FrozenInput.Input)
end Input
theorem bodyCertificate_original
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {main : Clight.Ident} {inlineClosure : Bool}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context (Config.lp64WithFacts inlineClosure).header
        main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {outerMemory : Memory.State}
    {sourceState : LeanCodegen.Runtime.State} {code : Code .impure}
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    {emitted :
      EmittedFunctionStartPlacement directContext code LP64ClightContext.context lowered
        continuation}
    {fragment : Fragment}
    (root :
      LocatedRoot program runtime projectionIds directContext lowered
        continuation entryLocals entryTemps allocation outerMemory JoinEnv.empty sourceState code
        emitted)
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (accepts : fragment.accepts directContext code = true)
    (contract : fragment.Contract primitives)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty sourceState code sourceResult) :
    Nonempty
      (BodyCertificate
        (ResultRelation program runtime primitives projectionIds
          continuation.callContinuation entryLocals allocation)
        directContext LP64ClightContext.context (Clight1FunctionEntry program runtime) lowered
        continuation entryLocals entryTemps outerMemory JoinEnv.empty sourceState code
        sourceResult emitted) := by
  frozen_by LeanCodegen.EndToEnd.Closing.bodyCertificate
end Closing
end LeanCodegen.EndToEnd

-- `moduleCallRefines` (frozen; LeanCodegen/EndToEnd/Closing/Module.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
namespace Closing
namespace Input
variable {input : LeanCodegenTest.FrozenInput.Input}
end Input
theorem moduleCallRefines_original {input : LeanCodegenTest.FrozenInput.Input} {members : List LeanCodegenTest.FrozenInput.Input}
    (callees :
      ∀ member ∈ members,
        Nonempty
          (ReadyCallee input.programCertificate input.program (dispatcher input.program)
            dispatcherIds (members.map Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            (moduleFunctions members) member.declaration))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {member : LeanCodegenTest.FrozenInput.Input} (mem : member ∈ members)
    (value : member.declaration.value = .code member.code)
    (lookup : moduleFunctions members member.declaration.name = some member.function) :
    ModuleCallRefines input.program (members.map Input.declaration) member.function
      member.declaration member.code := by
  frozen_by LeanCodegen.EndToEnd.Closing.moduleCallRefines
end Closing
end LeanCodegen.EndToEnd

-- `moduleCallRefines_linked` (frozen; LeanCodegen/EndToEnd/Closing/Module.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
namespace Closing
namespace Input
variable {input : LeanCodegenTest.FrozenInput.Input}
end Input
theorem moduleCallRefines_linked_original {input : LeanCodegenTest.FrozenInput.Input} {members : List LeanCodegenTest.FrozenInput.Input}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (callees :
      ∀ member ∈ members,
        Nonempty
          (ReadyCallee input.programCertificate input.program (dispatcher input.program)
            dispatcherIds (members.map Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            (moduleLinkedFunctions members links) member.declaration))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {member : LeanCodegenTest.FrozenInput.Input} (mem : member ∈ members)
    (value : member.declaration.value = .code member.code)
    (lookup : moduleLinkedFunctions members links member.declaration.name = some member.function) :
    ModuleCallRefines input.program (members.map Input.declaration) member.function
      member.declaration member.code := by
  frozen_by LeanCodegen.EndToEnd.Closing.moduleCallRefines_linked
end Closing
end LeanCodegen.EndToEnd

-- `moduleCallRefines_linked_at` (frozen; LeanCodegen/EndToEnd/Closing/Module.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
namespace Closing
namespace Input
variable {input : LeanCodegenTest.FrozenInput.Input}
end Input
theorem moduleCallRefines_linked_at_original {input : LeanCodegenTest.FrozenInput.Input} {members : List LeanCodegenTest.FrozenInput.Input}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (callees :
      ∀ member ∈ members,
        Nonempty
          (ReadyCallee input.programCertificate input.program runtime projectionIds
            (members.map Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            (moduleLinkedFunctions members links) member.declaration))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {member : LeanCodegenTest.FrozenInput.Input} (mem : member ∈ members)
    (value : member.declaration.value = .code member.code)
    (lookup : moduleLinkedFunctions members links member.declaration.name = some member.function) :
    ModuleCallRefinesAt input.program runtime projectionIds (members.map Input.declaration)
      member.function member.declaration member.code := by
  frozen_by LeanCodegen.EndToEnd.Closing.moduleCallRefines_linked_at
end Closing
end LeanCodegen.EndToEnd

-- `moduleEntryCountedRefines` (frozen; LeanCodegen/EndToEnd/Closing/Counted.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing
namespace Input
variable {input : LeanCodegenTest.FrozenInput.Input}
end Input
theorem moduleEntryCountedRefines_original {input : LeanCodegenTest.FrozenInput.Input} {members : List LeanCodegenTest.FrozenInput.Input} {counted : Bool}
    (callees :
      ∀ member ∈ members,
        ∃ callee : GeneratedCallee input.program (dispatcher input.program),
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleFunctions members member.declaration.name = some callee.lowered.function ∧
            CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
              dispatcherIds (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (moduleFunctions members) callee counted [] callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    {member : LeanCodegenTest.FrozenInput.Input} (mem : member ∈ members)
    (value : member.declaration.value = .code member.code)
    (lookup : moduleFunctions members member.declaration.name = some member.function) :
    ModuleEntryCountedRefines input.program (members.map Input.declaration) member.function
      member.declaration member.code 0 := by
  frozen_by LeanCodegen.EndToEnd.Closing.moduleEntryCountedRefines
end Closing
end LeanCodegen.EndToEnd

-- `moduleEntryCountedRefinesAt_linked` (frozen; LeanCodegen/EndToEnd/Closing/Counted.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing
namespace Input
variable {input : LeanCodegenTest.FrozenInput.Input}
end Input
theorem moduleEntryCountedRefinesAt_linked_original {input : LeanCodegenTest.FrozenInput.Input} {members : List LeanCodegenTest.FrozenInput.Input}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (checkedProgramInput : program.input = input.programCertificate.program)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {counted : Bool}
    (callees :
      ∀ member ∈ members,
        ∃ callee : GeneratedCallee program runtime,
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            CalleeBodyReadyAt input.programCertificate program runtime projectionIds
              (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (moduleLinkedFunctions members links) callee counted [] callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    {member : LeanCodegenTest.FrozenInput.Input} (mem : member ∈ members)
    (value : member.declaration.value = .code member.code)
    (lookup : moduleLinkedFunctions members links member.declaration.name = some member.function) :
    ModuleEntryCountedRefinesAt program runtime projectionIds (members.map Input.declaration)
      member.function member.declaration member.code 0 := by
  frozen_by LeanCodegen.EndToEnd.Closing.moduleEntryCountedRefinesAt_linked
end Closing
end LeanCodegen.EndToEnd

-- `moduleEntryCountedRefines_linked` (frozen; LeanCodegen/EndToEnd/Closing/Counted.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing
namespace Input
variable {input : LeanCodegenTest.FrozenInput.Input}
end Input
theorem moduleEntryCountedRefines_linked_original {input : LeanCodegenTest.FrozenInput.Input} {members : List LeanCodegenTest.FrozenInput.Input}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {counted : Bool}
    (callees :
      ∀ member ∈ members,
        ∃ callee : GeneratedCallee input.program (dispatcher input.program),
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
              dispatcherIds (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (moduleLinkedFunctions members links) callee counted [] callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    {member : LeanCodegenTest.FrozenInput.Input} (mem : member ∈ members)
    (value : member.declaration.value = .code member.code)
    (lookup : moduleLinkedFunctions members links member.declaration.name = some member.function) :
    ModuleEntryCountedRefines input.program (members.map Input.declaration) member.function
      member.declaration member.code 0 := by
  frozen_by LeanCodegen.EndToEnd.Closing.moduleEntryCountedRefines_linked
end Closing
end LeanCodegen.EndToEnd

-- `findSymbol_pointerTarget` (frozen; LeanCodegen/EndToEnd/Closing/Ground.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
end Closing.Input
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem findSymbol_pointerTarget_original {names : List (Name × String)}
    {memory : Memory.State}
    (initialized : Global.initialMemory input.programCertificate.program = some memory)
    {address : Name → SourceAddress} {reserved : Block → Prop} {allocation : BlockAllocation}
    (placed : (GroundStatics.mk (names.map fun entry =>
        (entry.1, LP64ClightContext.sourceIdentifier entry.2)) address).Placed
      input.programCertificate.program reserved allocation memory)
    (reads : ∀ entry ∈ names.map fun entry =>
        (entry.1, LP64ClightContext.sourceIdentifier entry.2),
      ∃ cName target, entry.2 = LP64ClightContext.sourceIdentifier cName ∧
        ToClight.pointerTarget? input.programCertificate.surfaceUnit.items cName = some target ∧
        ∀ other ∈ names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2),
          other.2 ≠ LP64ClightContext.sourceIdentifier target) :
    ∀ entry ∈ names, ∃ cTarget,
      ToClight.pointerTarget? input.programCertificate.surfaceUnit.items entry.2 = some cTarget ∧
      (Global.ofProgram input.programCertificate.program).findSymbol
          (LP64ClightContext.sourceIdentifier cTarget) =
        some (allocation.embedding.toBlock (address entry.1)) := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.findSymbol_pointerTarget
end Closing.Input
end LeanCodegen.EndToEnd

-- `header_mem` (frozen; LeanCodegen/Runtime/Contract/Closing.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing
namespace Input
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem header_mem_original {identifier : Clight.Ident} {definition : Clight.GlobDef}
    (lp64 : input.inlineClosure = false)
    (lookup : lp64Header.definitions.lookup identifier = some definition) :
    (identifier, definition) ∈ input.program.input.definitions := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.header_mem
end Input
end Closing
end LeanCodegen.EndToEnd

-- `of_constructorLiteralCheck` (frozen; LeanCodegen/EndToEnd/Closing/GroundLiteral.lean)
namespace LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
end LeanCodegen.CompCert.V318.Concrete.Runtime
namespace LeanCodegen.EmitC.Program
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Global
open LeanCodegen.EmitC
end LeanCodegen.EmitC.Program
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.Source.Claim (Immediate)
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem of_constructorLiteralCheck_original {names : List (Name × String)}
    (checked : input.constructorLiteralCheck names = true) :
    ∀ entry ∈ names, ∀ {target object},
      ToClight.pointerTarget? input.programCertificate.surfaceUnit.items entry.2 = some target →
      ToClight.flatConstructor? input.programCertificate.surfaceUnit.items target = some object →
      ∃ static ∈ input.recording.internalized.declarations.toList, static.name = entry.1 ∧
        ∃ tag payloads, constructorLiteral? static = some (tag, payloads) ∧
          object = constructorLiteralObject tag payloads := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.of_constructorLiteralCheck
end Closing.Input
end LeanCodegen.EndToEnd

-- `of_groundReadCheck` (frozen; LeanCodegen/EndToEnd/Closing/Ground.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
end Closing.Input
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem of_groundReadCheck_original {names : List (Name × String)}
    (checked : input.groundReadCheck names = true) :
    ((names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2)).map
        Prod.fst).Nodup ∧
      ∀ entry ∈ names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2),
        ∃ cName target, entry.2 = LP64ClightContext.sourceIdentifier cName ∧
          ToClight.pointerTarget? input.programCertificate.surfaceUnit.items cName =
            some target ∧
          ∀ other ∈ names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2),
            other.2 ≠ LP64ClightContext.sourceIdentifier target := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.of_groundReadCheck
end Closing.Input
end LeanCodegen.EndToEnd

-- `of_groundStringCheck` (frozen; LeanCodegen/EndToEnd/Closing/GroundString.lean)
namespace LeanCodegen.EmitC.ToClight
end LeanCodegen.EmitC.ToClight
namespace LeanCodegen.CompCert.V318.Concrete.Runtime
end LeanCodegen.CompCert.V318.Concrete.Runtime
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem of_groundStringCheck_original {names strings : List (Name × String)}
    (checked : input.groundStringCheck names strings = true) :
    ∀ entry ∈ names, ∃ string, (entry.1, string) ∈ strings ∧
      ToClight.pointerGroundValue? input.programCertificate.surfaceUnit.items 1 entry.2 =
        some (.string string) ∧
      (∃ static ∈ input.recording.internalized.declarations.toList, static.name = entry.1 ∧
        stringLiteral? static = some string) ∧
      ∃ target definition,
        ToClight.pointerTarget? input.programCertificate.surfaceUnit.items entry.2 = some target ∧
        ToClight.findGlobalDefinition? input.programCertificate.surfaceUnit.items target =
          some definition ∧
        definition.const = true := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.of_groundStringCheck
end Closing.Input
end LeanCodegen.EndToEnd

-- `shapedCallRefines_of_validateShaped` (frozen; LeanCodegen/EndToEnd/Closing/Shaped.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
open LeanCodegen.Simulation.Concrete.Heap (ShapeContext)
namespace Closing
namespace Input
theorem shapedCallRefines_of_validateShaped_original (input : LeanCodegenTest.FrozenInput.Input) (inline : input.inlineClosure = true)
    {shapes : ShapeContext}
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : callee.declaration = input.declaration)
    (code_eq : callee.code = input.code)
    (lowered_eq : callee.lowered = input.lowered) {witness : ShapedWitness}
    (checked :
      BodyModule.validateShaped
          (BodyProfile.header input.programCertificate [] (inlineHeader_eq inline)
            (GlobalInfo.ofDecls [input.declaration]))
          ({} : BodyModule (input.headerProgram inline) (fun _ => none))
          (some (ObjectTagLayer.header input.programCertificate [] (inlineHeader_eq inline)
            (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          shapes [input.declaration] none callee witness input.code = true) :
    ShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes
      input.function input.declaration input.code := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.shapedCallRefines_of_validateShaped
end Input
end Closing
end LeanCodegen.EndToEnd

-- `shapedCallRefines_of_validateShaped_linked` (frozen; LeanCodegen/EndToEnd/Closing/ShapedLinked.lean)
namespace LeanCodegen.CompCert.V318.Concrete.Runtime
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.Simulation.Concrete.Heap
namespace ShapedBodyReady
variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {shapes : ShapeContext}
end ShapedBodyReady
end LeanCodegen.CompCert.V318.Concrete.Runtime
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
open LeanCodegen.Simulation.Concrete.Heap (ShapeContext)
namespace Closing
namespace Input
theorem shapedCallRefines_of_validateShaped_linked_original (input : LeanCodegenTest.FrozenInput.Input)
    (inline : input.inlineClosure = true) {shapes : ShapeContext}
    (notExtern : input.declaration.name ∉ Source.primNames)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (table : BodyModule (input.headerProgram inline) (fun name => links.lookup name))
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : callee.declaration = input.declaration)
    (code_eq : callee.code = input.code)
    (lowered_eq : callee.lowered = input.lowered)
    {witness : ShapedWitness}
    (checked :
      BodyModule.validateShaped
          (BodyProfile.header input.programCertificate [] (inlineHeader_eq inline)
            (GlobalInfo.ofDecls [input.declaration]))
          table
          (some (ObjectTagLayer.header input.programCertificate [] (inlineHeader_eq inline)
            (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          shapes [input.declaration] none callee witness input.code = true) :
    ShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes
      input.function input.declaration input.code := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.shapedCallRefines_of_validateShaped_linked
end Input
end Closing
end LeanCodegen.EndToEnd

-- `shapedModuleCallRefines_of_validateShaped` (frozen; LeanCodegen/EndToEnd/Closing/ShapedModule.lean)
namespace LeanCodegen.CompCert.V318.Concrete.Runtime
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.Simulation.Concrete.Heap
namespace ShapedBodyReady
variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {shapes : ShapeContext}
end ShapedBodyReady
end LeanCodegen.CompCert.V318.Concrete.Runtime
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
open LeanCodegen.Simulation.Concrete.Heap (ShapeContext)
namespace Closing
namespace Input
theorem shapedModuleCallRefines_of_validateShaped_original (input : LeanCodegenTest.FrozenInput.Input)
    (inline : input.inlineClosure = true) {members : List LeanCodegenTest.FrozenInput.Input}
    (callees :
      ∀ member ∈ members,
        Nonempty
          (ReadyCallee input.programCertificate (input.headerProgram inline)
            (input.headerRuntime inline) Program.GeneratedMainInlineHeader.identifiers.projection
            (members.map Input.declaration)
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration)))
            (moduleFunctions members) member.declaration))
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {shapes : ShapeContext}
    (module : BodyModule (input.headerProgram inline) (moduleFunctions members))
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : callee.declaration = input.declaration)
    (code_eq : callee.code = input.code)
    (lowered_eq : callee.lowered = input.lowered)
    {witness : ShapedWitness}
    (checked :
      BodyModule.validateShaped
          (BodyProfile.header input.programCertificate [] (inlineHeader_eq inline)
            (GlobalInfo.ofDecls (members.map Input.declaration)))
          module
          (some (ObjectTagLayer.header input.programCertificate [] (inlineHeader_eq inline)
            (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          shapes (members.map Input.declaration) none callee witness input.code = true) :
    ShapedModuleCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes
      (members.map Input.declaration) input.function input.declaration input.code := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.shapedModuleCallRefines_of_validateShaped
end Input
end Closing
end LeanCodegen.EndToEnd

-- `wrapperCallRefines` (frozen; LeanCodegen/EndToEnd/Closing/Wrapper.lean)
namespace LeanCodegen.CompCert.V318.Concrete.Runtime
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.Simulation.Concrete.Heap
end LeanCodegen.CompCert.V318.Concrete.Runtime
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
open LeanCodegen.Simulation.Concrete.Heap (ShapeContext argumentsFit)
namespace Closing
namespace Input
theorem wrapperCallRefines_original (input : LeanCodegenTest.FrozenInput.Input) (inline : input.inlineClosure = true)
    (member : LeanCodegenTest.FrozenInput.Input) {calleeShapes callerShapes : ShapeContext}
    (memberClaim :
      ShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
        Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims calleeShapes
        member.function member.declaration member.code)
    (memberValue : member.declaration.value = .code member.code)
    (notExtern : ∀ other ∈ [input, member], other.declaration.name ∉ Source.primNames)
    (lookup : moduleFunctions [input, member] member.declaration.name = some member.function)
    (ready :
      ReadyCallee input.programCertificate (input.headerProgram inline)
        (input.headerRuntime inline) Program.GeneratedMainInlineHeader.identifiers.projection
        [member.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [member.declaration]))
        (moduleFunctions [input, member]) input.declaration)
    (function_eq : ready.callee.lowered.function = input.function)
    (code_eq : ready.callee.code = input.code)
    {decl : LetDecl .impure} {arguments : Array (Arg .impure)} {x : FVarId}
    (wrapper_eq : input.code = .let decl (.return x))
    (call_eq : decl.value = .fap member.declaration.name arguments)
    (fit :
      argumentsFit callerShapes calleeShapes member.declaration.params.toList
        arguments.toList = true) :
    ShapedModuleCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims callerShapes
      [member.declaration] input.function input.declaration input.code := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.wrapperCallRefines
end Input
end Closing
end LeanCodegen.EndToEnd

-- `mem_definedProgram` (frozen; LeanCodegen/EndToEnd/DefinedHeader.lean)
namespace LeanCodegen.EmitC.Program
open Lean
open LeanCodegen.CompCert.V318
end LeanCodegen.EmitC.Program
namespace LeanCodegen.EndToEnd
open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
namespace Evaluation.Valid
variable {cfg : Config} {r : Recording} {e : Evaluation}
theorem mem_definedProgram_original (valid : e.Valid cfg r) (facts : cfg.Facts)
    (checks : e.DefinedChecks facts r) {definition : Clight.Ident × Clight.GlobDef}
    (member : definition ∈ facts.header.definitions) :
    definition ∈ (valid.definedProgram_original facts checks).input.definitions ∨
      ∃ external arguments result convention function,
        definition.2 = .function (.external external arguments result convention) ∧
          (definition.1, .function (.internal function)) ∈
            (valid.definedProgram_original facts checks).input.definitions ∧
          function.parameters.map Prod.snd = arguments ∧ function.returnType = result ∧
          function.callingConvention = convention := by
  frozen_by LeanCodegen.EndToEnd.Evaluation.Valid.mem_definedProgram
end Evaluation.Valid
end LeanCodegen.EndToEnd

-- `CalleeEntryReady.bodiesRefine` (frozen; LeanCodegen/EndToEnd/Closing/Callee.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing
namespace Input
variable (input : LeanCodegenTest.FrozenInput.Input)
variable {input}
theorem CalleeEntryReady.bodiesRefine_original (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : LeanCodegen.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (own : functions input.declaration.name = some input.function)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program runtime projectionIds [input.declaration]
        primitives functions (ready.callee body input.program runtime) input.code) :
    BodiesRefine input.program runtime projectionIds [input.declaration] primitives functions := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.bodiesRefine
end Input
end Closing
end LeanCodegen.EndToEnd

-- `CalleeEntryReady.entryCountedRefines` (frozen; LeanCodegen/EndToEnd/Closing/Counted.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing
namespace Input
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem CalleeEntryReady.entryCountedRefines_original (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {globals : GlobalInfo}
    {counted : Bool}
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply globals)
        input.functions (ready.callee body input.program (dispatcher input.program)) counted []
        input.code) :
    EntryCountedRefines input.program input.function input.declaration input.code 0 globals := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.entryCountedRefines
end Input
end Closing
end LeanCodegen.EndToEnd

-- `CalleeEntryReady.entryCountedRefines_linked` (frozen; LeanCodegen/EndToEnd/Closing/Counted.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing
namespace Input
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem CalleeEntryReady.entryCountedRefines_linked_original (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {globals : GlobalInfo}
    {counted : Bool}
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply globals)
        (input.linkedFunctions links) (ready.callee body input.program (dispatcher input.program))
        counted [] input.code) :
    EntryCountedRefines input.program input.function input.declaration input.code 0 globals := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.entryCountedRefines_linked
end Input
end Closing
end LeanCodegen.EndToEnd

-- `CalleeEntryReady.exists_countedCallee` (frozen; LeanCodegen/EndToEnd/Closing/Counted.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing
namespace Input
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem CalleeEntryReady.exists_countedCallee_original (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {P : List (Decl .impure)}
    {primitives : LeanCodegen.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {counted : Bool} (lookup : functions input.declaration.name = some input.function)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds P primitives functions
        (ready.callee body input.program (dispatcher input.program)) counted [] input.code) :
    ∃ callee : GeneratedCallee input.program (dispatcher input.program),
      callee.declaration = input.declaration ∧
        callee.baseContext = input.resolved.context input.runtime ∧
        functions input.declaration.name = some callee.lowered.function ∧
        CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
          dispatcherIds P primitives functions callee counted [] callee.code := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.exists_countedCallee
end Input
end Closing
end LeanCodegen.EndToEnd

-- `CalleeEntryReady.groundCallRefines` (frozen; LeanCodegen/EndToEnd/Closing/Ground.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem CalleeEntryReady.groundCallRefines_original (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {pointers : List (Name × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun _ => none) (ready.callee body input.program (dispatcher input.program)) false
        pointers input.code)
    (address : Name → SourceAddress) :
    GroundCallRefines input.program ⟨pointers, address⟩ input.function input.declaration
      input.code := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundCallRefines
end Closing.Input
end LeanCodegen.EndToEnd

-- `CalleeEntryReady.groundConstructorInitialRefines` (frozen; LeanCodegen/EndToEnd/Closing/GroundConstructor.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem CalleeEntryReady.groundConstructorInitialRefines_original (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {pointers : List (Name × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun _ => none) (ready.callee body input.program (dispatcher input.program)) false
        pointers input.code)
    {names : List (Name × String)}
    (table :
      pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true)
    (constructorRead :
      ToClight.flatConstructorStatics input.programCertificate.surfaceUnit.items names = true) :
    GroundConstructorInitialRefines input.program pointers input.function input.declaration
      input.code := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundConstructorInitialRefines
end Closing.Input
end LeanCodegen.EndToEnd

-- `CalleeEntryReady.groundConstructorInitialRuns` (frozen; LeanCodegen/EndToEnd/Closing/GroundLiteral.lean)
namespace LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
end LeanCodegen.CompCert.V318.Concrete.Runtime
namespace LeanCodegen.EmitC.Program
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Global
open LeanCodegen.EmitC
end LeanCodegen.EmitC.Program
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.Source.Claim (Immediate)
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
end Closing.Input
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem CalleeEntryReady.groundConstructorInitialRuns_original (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {pointers : List (Name × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun _ => none) (ready.callee body input.program (dispatcher input.program)) false
        pointers input.code)
    {names : List (Name × String)}
    (table :
      pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true)
    (constructorRead :
      ToClight.flatConstructorStatics input.programCertificate.surfaceUnit.items names = true)
    (literals : input.constructorLiteralCheck names = true) :
    GroundConstructorInitialRuns input.program input.recording.internalized.declarations.toList
      pointers input.function input.declaration input.code := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundConstructorInitialRuns
end Closing.Input
end LeanCodegen.EndToEnd

-- `CalleeEntryReady.groundConstructorObjects` (frozen; LeanCodegen/EndToEnd/Closing/GroundConstructor.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem CalleeEntryReady.groundConstructorObjects_original (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {pointers : List (Name × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun _ => none) (ready.callee body input.program (dispatcher input.program)) false
        pointers input.code)
    {names : List (Name × String)}
    (table :
      pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true)
    (constructorRead :
      ToClight.flatConstructorStatics input.programCertificate.surfaceUnit.items names = true) :
    ∃ memory, Global.initialMemory input.program.input = some memory ∧
      ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
        (objects : SourceAddress → LeanCodegen.Runtime.HeapObject),
        (GroundStatics.mk pointers address).Placed input.program.input
            ((GroundStatics.mk pointers address).PointerBlock input.program.input) allocation
            memory ∧
          (∀ block, (GroundStatics.mk pointers address).PointerBlock input.program.input block →
            memory.validBlock block) ∧
          allocation.embedding.Avoids
            ((GroundStatics.mk pointers address).PointerBlock input.program.input) ∧
          allocation.targetNext = memory.nextBlock ∧
          AllocationStateRelation dispatcherIds
            ((GroundStatics.mk pointers address).PointerBlock input.program.input) allocation
            (GroundStatics.initialSourceOf allocation.sourceNext objects) memory ∧
          (∀ entry ∈ names, ∃ target,
            ToClight.pointerTarget? input.programCertificate.surfaceUnit.items entry.2 =
              some target ∧
            ToClight.flatConstructor? input.programCertificate.surfaceUnit.items target =
              some (objects (address entry.1))) ∧
          GroundCallRefinesFrom input.program ⟨pointers, address⟩
            ((GroundStatics.mk pointers address).PointerBlock input.program.input) allocation
            memory input.function input.declaration input.code := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundConstructorObjects
end Closing.Input
end LeanCodegen.EndToEnd

-- `CalleeEntryReady.groundInitialRefines` (frozen; LeanCodegen/EndToEnd/Closing/Ground.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
end Closing.Input
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem CalleeEntryReady.groundInitialRefines_original (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {pointers : List (Name × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun _ => none) (ready.callee body input.program (dispatcher input.program)) false
        pointers input.code)
    {names : List (Name × String)}
    (table : pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true) :
    GroundInitialRefines input.program pointers input.function input.declaration input.code := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundInitialRefines
end Closing.Input
end LeanCodegen.EndToEnd

-- `CalleeEntryReady.groundLinkedCallRefines` (frozen; LeanCodegen/EndToEnd/Closing/Ground.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem CalleeEntryReady.groundLinkedCallRefines_original (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {pointers : List (Name × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true)
    (apart : (pointers.all fun entry => (links.lookup entry.1).isNone) = true)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name) (ready.callee body input.program (dispatcher input.program))
        false pointers input.code)
    (address : Name → SourceAddress) :
    GroundCallRefines input.program ⟨pointers, address⟩ input.function input.declaration
      input.code := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundLinkedCallRefines
end Closing.Input
end LeanCodegen.EndToEnd

-- `CalleeEntryReady.groundStringInitialRefines` (frozen; LeanCodegen/EndToEnd/Closing/GroundString.lean)
namespace LeanCodegen.EmitC.ToClight
end LeanCodegen.EmitC.ToClight
namespace LeanCodegen.CompCert.V318.Concrete.Runtime
end LeanCodegen.CompCert.V318.Concrete.Runtime
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem CalleeEntryReady.groundStringInitialRefines_original (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {pointers : List (Name × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun _ => none) (ready.callee body input.program (dispatcher input.program)) false
        pointers input.code)
    {names : List (Name × String)}
    (table : pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true) {strings : List (Name × String)}
    (stringRead : input.groundStringCheck names strings = true) :
    GroundStringInitialRefines input.program input.recording.internalized.declarations.toList
      pointers strings input.function input.declaration input.code := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundStringInitialRefines
end Closing.Input
end LeanCodegen.EndToEnd

-- `CalleeEntryReady.groundStringInitialRuns` (frozen; LeanCodegen/EndToEnd/Closing/GroundString.lean)
namespace LeanCodegen.EmitC.ToClight
end LeanCodegen.EmitC.ToClight
namespace LeanCodegen.CompCert.V318.Concrete.Runtime
end LeanCodegen.CompCert.V318.Concrete.Runtime
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem CalleeEntryReady.groundStringInitialRuns_original (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {pointers : List (Name × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun _ => none) (ready.callee body input.program (dispatcher input.program)) false
        pointers input.code)
    {names : List (Name × String)}
    (table : pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true) {strings : List (Name × String)}
    (stringRead : input.groundStringCheck names strings = true) {name : Name}
    (returns : readReturn? input.code = some name)
    (listed : pointers.any (fun entry => decide (entry.1 = name)) = true) :
    GroundStringInitialRuns input.program input.recording.internalized.declarations.toList
      pointers strings input.function input.declaration input.code := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundStringInitialRuns
end Closing.Input
end LeanCodegen.EndToEnd

-- `CalleeEntryReady.onceCellsCallRefines` (frozen; LeanCodegen/EndToEnd/Closing/Once.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem CalleeEntryReady.onceCellsCallRefines_original (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (notOwn : ∀ entry ∈ cells, entry.1 ≠ input.declaration.name)
    (externs :
      ∀ entry ∈ cells, ∀ info cName,
        Direct.requireFunction input.directContext entry.1 = .ok info →
          info.callMode ≠ .standardExtern cName)
    (bodyReady :
      CalleeBodyReadyWith input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun _ => none) (ready.callee body input.program (dispatcher input.program)) false []
        cells input.code)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) :
    OnceCallRefines input.program ⟨cells.map fun entry => (entry.1, entry.2.2), value⟩
      input.function input.declaration input.code := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.onceCellsCallRefines
end Closing.Input
end LeanCodegen.EndToEnd

-- `CalleeEntryReady.onceCellsLinkedCallRefines` (frozen; LeanCodegen/EndToEnd/Closing/Once.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem CalleeEntryReady.onceCellsLinkedCallRefines_original (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (notOwn : ∀ entry ∈ cells, entry.1 ≠ input.declaration.name)
    (externs :
      ∀ entry ∈ cells, ∀ info cName,
        Direct.requireFunction input.directContext entry.1 = .ok info →
          info.callMode ≠ .standardExtern cName)
    (apart : (cells.all fun entry => (links.lookup entry.1).isNone) = true)
    (bodyReady :
      CalleeBodyReadyWith input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name) (ready.callee body input.program (dispatcher input.program))
        false [] cells input.code)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) :
    OnceCallRefines input.program ⟨cells.map fun entry => (entry.1, entry.2.2), value⟩
      input.function input.declaration input.code := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.onceCellsLinkedCallRefines
end Closing.Input
end LeanCodegen.EndToEnd

-- `CalleeEntryReady.onceColdCallRefines` (frozen; LeanCodegen/EndToEnd/Closing/OnceCold.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
namespace ScalarColdRead
end ScalarColdRead
theorem CalleeEntryReady.onceColdCallRefines_original (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {declaration : LetDecl .impure} {next : Code .impure}
    {name : Name} {kind : OnceHeaderClight.ScalarOnceKind} {valueType : Clight.CType}
    {slot cell init : Clight.Ident}
    (shape : input.code = .let declaration next)
    (checked :
      input.onceReadCheck declaration name kind.onceName kind.onceColdName slot cell init = true)
    (surfaceEmission : Direct.ofImpureType declaration.type = .ok kind.surfaceType)
    (slotLowering : ToClight.ofType LP64ClightContext.context kind.surfaceType = .ok valueType)
    (onceDefined :
      input.evaluation.lowered.definitions.lookup
          (lp64OnceIds kind.onceName kind.onceColdName).once =
        some (.function (.internal
          (OnceHeaderClight.clight1TypedFunction (lp64OnceIds kind.onceName kind.onceColdName)
            valueType))))
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program (onceColdDispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun _ => none) (ready.callee body input.program (onceColdDispatcher input.program)) next)
    (value : SourceValue) (valueTyped : GeneratedValueType value declaration.type)
    (initFunction : Clight.Function)
    (initDefined :
      input.evaluation.lowered.definitions.lookup init = some (.function (.internal initFunction)))
    (initRefines : OnceInitRefines input.program initFunction value) :
    OnceColdCallRefines input.program (OnceStatics.mk [(name, slot, cell)] fun _ => value)
      input.function input.declaration input.code := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.onceColdCallRefines
end Closing.Input
end LeanCodegen.EndToEnd

-- `CalleeEntryReady.onceColdReadsCallRefines` (frozen; LeanCodegen/EndToEnd/Closing/OnceCold.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing.Input
variable {input : LeanCodegenTest.FrozenInput.Input}
namespace ScalarColdRead
end ScalarColdRead
theorem CalleeEntryReady.onceColdReadsCallRefines_original (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {reads : List (ScalarColdRead input)} {next : Code .impure}
    (shape : input.code = ScalarColdRead.chain reads next)
    (apart : reads.Pairwise ScalarColdRead.Apart)
    (unlinked : (reads.all fun read => (links.lookup read.name).isNone) = true)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program (onceColdDispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name)
        (ready.callee body input.program (onceColdDispatcher input.program)) next)
    (value : Name → SourceValue)
    (valueTyped : ∀ read ∈ reads, GeneratedValueType (value read.name) read.declaration.type)
    (initRefines :
      ∀ read ∈ reads, OnceInitRefines input.program read.initFunction (value read.name)) :
    OnceColdCallRefines input.program ⟨reads.map ScalarColdRead.entry, value⟩ input.function
      input.declaration input.code := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.onceColdReadsCallRefines
end Closing.Input
end LeanCodegen.EndToEnd

-- `CalleeEntryReady.totalCorrect_of_images` (frozen; LeanCodegen/Source/Claim/ImageCall.lean)
namespace LeanCodegen.CompCert.V318.Concrete.Runtime
open Lean Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
end LeanCodegen.CompCert.V318.Concrete.Runtime
namespace LeanCodegen.Source.Claim
open Lean Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd (scalarValue valueRelation_scalarValue)
end LeanCodegen.Source.Claim
namespace LeanCodegen.EndToEnd.Closing.Input
open Lean Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.Source LeanCodegen.Source.Claim
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem CalleeEntryReady.totalCorrect_of_images_original {A B : Type} (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program runtime projectionIds
        [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.linkedFunctions links) (ready.callee body input.program runtime) input.code)
    {S : Clight.Function → Prop} {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel input.program runtime)
      (Clight1FunctionEntry input.program runtime) S (fun _ => False) callee)
    (hfunction : S input.function)
    (bodyScoped : Guard.scopedOk [] input.code = true)
    {image : A → HeapImage} (wellFormed : ∀ a, (image a).WellFormed)
    {args : A → List ImageArgument}
    (argumentsWellFormed : ∀ a, ∀ argument ∈ args a, argument.WellFormed (image a).length)
    {res : B → LeanCodegen.Runtime.Scalar}
    (inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b') {f : A → B}
    (typed : ∀ a,
      ParametersTyped input.declaration.params.toList ((args a).map ImageArgument.source))
    (casted : ∀ a memory initialMemory, ArgumentsCasted input.program runtime memory
      (input.function.parameters.map Prod.snd)
      ((args a).map (ImageArgument.clight ((image a).target initialMemory).2)))
    (readback : ∀ a, ∃ n,
      (Readback.declDenote
          (Readback.closedSummaries [input.declaration] (closeCallsSummaries [input.declaration])
            Source.Model.enter Source.Model.leave n)
          Source.Model.enter Source.Model.leave input.declaration
          ((args a).map ImageArgument.source) (image a).source).map Prod.snd =
        some (.scalar (res (f a)))) :
    TotalCorrect (clightSystem input.program runtime input.function)
      ((imageInputs input.program runtime image args).atCalls fun _ _ h => h)
      (clightOutputs input.program runtime (fun b => scalarValue (res b)) inj) f := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_images
end LeanCodegen.EndToEnd.Closing.Input

-- `CalleeEntryReady.totalCorrect_of_silentImmediates` (frozen; LeanCodegen/Source/Claim/ImmediateCall.lean)
namespace LeanCodegen.Source.Claim
open Lean Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd
end LeanCodegen.Source.Claim
namespace LeanCodegen.EndToEnd.Closing.Input
open Lean Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.Source LeanCodegen.Source.Claim
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem CalleeEntryReady.totalCorrect_of_silentImmediates_original {A B : Type}
    (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program runtime.silent projectionIds
        [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.linkedFunctions links) (ready.callee body input.program runtime.silent) input.code)
    (bodyScoped : Guard.scopedOk [] input.code = true)
    {enc : A → List Immediate} (fits : ∀ a, ∀ argument ∈ enc a, argument.Fits)
    {res : B → LeanCodegen.Runtime.Scalar}
    (inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b') {f : A → B}
    (typed : ∀ a, ParametersTyped input.declaration.params.toList ((enc a).map Immediate.source))
    (casted : ∀ a memory, ArgumentsCasted input.program runtime.silent memory
      (input.function.parameters.map Prod.snd) ((enc a).map Immediate.clight))
    (readback : ∀ a, ∃ n,
      (Readback.declDenote
          (Readback.closedSummaries [input.declaration] (closeCallsSummaries [input.declaration])
            Source.Model.enter Source.Model.leave n)
          Source.Model.enter Source.Model.leave input.declaration ((enc a).map Immediate.source)
          LeanCodegen.Runtime.State.empty).map Prod.snd =
        some (.scalar (res (f a)))) :
    TotalCorrect (clightSystem input.program runtime input.function)
      (clightCallInputs input.program runtime fun a => (enc a).map Immediate.clight)
      (clightOutputs input.program runtime (fun b => scalarValue (res b)) inj) f := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_silentImmediates
end LeanCodegen.EndToEnd.Closing.Input

-- `CalleeEntryReady.totalCorrect_of_silentNatImmediates` (frozen; LeanCodegen/Source/Claim/ImmediateCall.lean)
namespace LeanCodegen.Source.Claim
open Lean Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd
end LeanCodegen.Source.Claim
namespace LeanCodegen.EndToEnd.Closing.Input
open Lean Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC
open LeanCodegen.Source LeanCodegen.Source.Claim
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem CalleeEntryReady.totalCorrect_of_silentNatImmediates_original {A : Type}
    (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program runtime.silent projectionIds
        [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.linkedFunctions links) (ready.callee body input.program runtime.silent) input.code)
    (bodyScoped : Guard.scopedOk [] input.code = true)
    {enc : A → List Immediate} (fits : ∀ a, ∀ argument ∈ enc a, argument.Fits) {f : A → Nat}
    (typed : ∀ a, ParametersTyped input.declaration.params.toList ((enc a).map Immediate.source))
    (casted : ∀ a memory, ArgumentsCasted input.program runtime.silent memory
      (input.function.parameters.map Prod.snd) ((enc a).map Immediate.clight))
    (readback : ∀ a, ∃ n,
      (Readback.declDenote
          (Readback.closedSummaries [input.declaration] (closeCallsSummaries [input.declaration])
            Source.Model.enter Source.Model.leave n)
          Source.Model.enter Source.Model.leave input.declaration ((enc a).map Immediate.source)
          LeanCodegen.Runtime.State.empty).map Prod.snd =
        some (.tagged (f a))) :
    TotalCorrect (clightSystem input.program runtime input.function)
      (clightCallInputs input.program runtime fun a => (enc a).map Immediate.clight)
      (clightValueOutputs input.program runtime (MemRep.nat.holds Memory.empty)
        (MemRep.nat.functional Memory.empty)) f := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_silentNatImmediates
end LeanCodegen.EndToEnd.Closing.Input

-- `CalleeReady.bodiesRefine` (frozen; LeanCodegen/EndToEnd/Closing/Callee.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing
namespace Input
variable (input : LeanCodegenTest.FrozenInput.Input)
variable {input}
theorem CalleeReady.bodiesRefine_original (ready : input.CalleeReady)
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : LeanCodegen.Runtime.Primitives}
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program runtime projectionIds [input.declaration]
        primitives input.functions (ready.callee input.program runtime) input.code) :
    BodiesRefine input.program runtime projectionIds [input.declaration] primitives
      input.functions := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.CalleeReady.bodiesRefine
end Input
end Closing
end LeanCodegen.EndToEnd

-- `CalleeReady.entryCountedRefines` (frozen; LeanCodegen/EndToEnd/Closing/Counted.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing
namespace Input
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem CalleeReady.entryCountedRefines_original (ready : input.CalleeReady) {globals : GlobalInfo}
    {counted : Bool}
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply globals)
        input.functions (ready.callee input.program (dispatcher input.program)) counted []
        input.code) :
    EntryCountedRefines input.program input.function input.declaration input.code 0 globals := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.CalleeReady.entryCountedRefines
end Input
end Closing
end LeanCodegen.EndToEnd

-- `LineCalleeReady.entryCountedRefines` (frozen; LeanCodegen/EndToEnd/Closing/Counted.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing
namespace Input
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem LineCalleeReady.entryCountedRefines_original (ready : input.LineCalleeReady) {globals : GlobalInfo}
    {counted : Bool}
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply globals)
        input.functions (ready.callee input.program (dispatcher input.program)) counted []
        input.code) :
    EntryCountedRefines input.program input.function input.declaration input.code 0 globals := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.entryCountedRefines
end Input
end Closing
end LeanCodegen.EndToEnd

-- `LineCalleeReady.entryCountedRefines_linked` (frozen; LeanCodegen/EndToEnd/Closing/Counted.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
namespace Closing
namespace Input
variable {input : LeanCodegenTest.FrozenInput.Input}
theorem LineCalleeReady.entryCountedRefines_linked_original (ready : input.LineCalleeReady)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {globals : GlobalInfo}
    {counted : Bool}
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply globals)
        (input.linkedFunctions links) (ready.callee input.program (dispatcher input.program))
        counted [] input.code) :
    EntryCountedRefines input.program input.function input.declaration input.code 0 globals := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.entryCountedRefines_linked
end Input
end Closing
end LeanCodegen.EndToEnd

/-! The mutation test: `LeanCodegen.EndToEnd.Closing.Input.shapedCallRefines_of_validateShaped` weakened by the premise `_mutation`. -/
-- `shapedCallRefines_of_validateShaped` (frozen; LeanCodegen/EndToEnd/Closing/Shaped.lean)
namespace LeanCodegen.EndToEnd
open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation
open LeanCodegen.Simulation.Concrete.Heap (ShapeContext)
namespace Closing
namespace Input
theorem shapedCallRefines_of_validateShaped_mutated (input : LeanCodegenTest.FrozenInput.Input) (_mutation : input.inlineClosure = true) (inline : input.inlineClosure = true)
    {shapes : ShapeContext}
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (declaration_eq : callee.declaration = input.declaration)
    (code_eq : callee.code = input.code)
    (lowered_eq : callee.lowered = input.lowered) {witness : ShapedWitness}
    (checked :
      BodyModule.validateShaped
          (BodyProfile.header input.programCertificate [] (inlineHeader_eq inline)
            (GlobalInfo.ofDecls [input.declaration]))
          ({} : BodyModule (input.headerProgram inline) (fun _ => none))
          (some (ObjectTagLayer.header input.programCertificate [] (inlineHeader_eq inline)
            (DataRuntimeIncludes.dataRuntime _ _ _).isScalar))
          shapes [input.declaration] none callee witness input.code = true) :
    ShapedCallRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims shapes
      input.function input.declaration input.code := by
  frozen_by LeanCodegen.EndToEnd.Closing.Input.shapedCallRefines_of_validateShaped
end Input
end Closing
end LeanCodegen.EndToEnd

/-- info: checked 51 frozen statements: each is the frozen statement of its declaration, proved within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#frozen_check
  LeanCodegen.EndToEnd.CallChain.topReady_original "eb17ae3daca3d010"
  LeanCodegenTest.FrozenInput.Input "afb9f9edc31f54be"
  LeanCodegen.EndToEnd.Closing.bodyCertificate_original "eea74f902d93b2a7"
  LeanCodegen.EndToEnd.Closing.moduleCallRefines_original "b0072d4029e376d7"
  LeanCodegen.EndToEnd.Closing.moduleCallRefines_linked_original "a107e35f5c35a24b"
  LeanCodegen.EndToEnd.Closing.moduleCallRefines_linked_at_original "a12e2a5bc808d149"
  LeanCodegen.EndToEnd.Closing.moduleEntryCountedRefines_original "57878d8707b29c76"
  LeanCodegen.EndToEnd.Closing.moduleEntryCountedRefinesAt_linked_original "4a38ec64e99dbbbc"
  LeanCodegen.EndToEnd.Closing.moduleEntryCountedRefines_linked_original "2951bc5df0a04f93"
  LeanCodegenTest.FrozenInput.Input.BodyReady "82466f186782ba17"
  LeanCodegenTest.FrozenInput.Input.checks "b4ee51eba3e91eec"
  LeanCodegen.EndToEnd.Closing.Input.findSymbol_pointerTarget_original "e13360c70ccb89c7"
  LeanCodegen.EndToEnd.Closing.Input.header_mem_original "e746dbbb432951cd"
  LeanCodegenTest.FrozenInput.Input.mk "61ff7dd26c145aba"
  LeanCodegen.EndToEnd.Closing.Input.of_constructorLiteralCheck_original "3f93456ec938d829"
  LeanCodegen.EndToEnd.Closing.Input.of_groundReadCheck_original "095e23d0a0caefc9"
  LeanCodegen.EndToEnd.Closing.Input.of_groundStringCheck_original "d90363dd1bd6074c"
  LeanCodegenTest.FrozenInput.Input.programCertificate "fee36ff040140a80"
  LeanCodegen.EndToEnd.Closing.Input.shapedCallRefines_of_validateShaped_original "e11d8946913f8560"
  LeanCodegen.EndToEnd.Closing.Input.shapedCallRefines_of_validateShaped_linked_original "b285e84278210c42"
  LeanCodegen.EndToEnd.Closing.Input.shapedModuleCallRefines_of_validateShaped_original "c2cc0234c2111694"
  LeanCodegen.EndToEnd.Closing.Input.wrapperCallRefines_original "8b0e689864e5a298"
  LeanCodegenTest.FrozenInput.LeanCodegen.EndToEnd.Evaluation.Valid.definedCertificate "286920b314862fca"
  LeanCodegen.EndToEnd.Evaluation.Valid.definedProgram_original "a96ba13ce34a91b1"
  LeanCodegen.EndToEnd.Evaluation.Valid.mem_definedProgram_original "73acac30ebabd653"
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.bodiesRefine_original "8b8f59fce2810a40"
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.entryCountedRefines_original "7fb006607534c2fe"
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.entryCountedRefines_linked_original "5e972e6278c2f4ee"
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.exists_countedCallee_original "f254faf56230ed0f"
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundCallRefines_original "2ddad7e5186aeca6"
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundConstructorInitialRefines_original "c58ea78aaa85775d"
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundConstructorInitialRuns_original "8754a6b77010fec8"
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundConstructorObjects_original "c10d0986b60139bd"
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundInitialRefines_original "2120c15061bb48a3"
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundLinkedCallRefines_original "25b81ea182066db4"
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundStringInitialRefines_original "dac7b50140874aff"
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.groundStringInitialRuns_original "c6d3df393d188adc"
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.onceCellsCallRefines_original "075a53b2d5c1ca2e"
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.onceCellsLinkedCallRefines_original "8dea421578729602"
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.onceColdCallRefines_original "456f11d8bc371d22"
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.onceColdReadsCallRefines_original "37345028bda91bc9"
  LeanCodegenTest.FrozenInput.LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.readyCallee "ef235548e62bdb23"
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_images_original "204388b646506ecf"
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_silentImmediates_original "38b996fc53069a47"
  LeanCodegen.EndToEnd.Closing.Input.CalleeEntryReady.totalCorrect_of_silentNatImmediates_original "30ebd99dea0e4797"
  LeanCodegen.EndToEnd.Closing.Input.CalleeReady.bodiesRefine_original "ac043d99c3c4d356"
  LeanCodegen.EndToEnd.Closing.Input.CalleeReady.entryCountedRefines_original "8dc2b911348c710c"
  LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.entryCountedRefines_original "152264c6387da1f5"
  LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.entryCountedRefines_linked_original "6286359af89df850"
  LeanCodegenTest.FrozenInput.LeanCodegen.EndToEnd.Closing.Input.LineCalleeReady.readyCallee "d8ffa997c8a0e914"
  LeanCodegenTest.FrozenInput.LeanCodegen.CompCert.V318.Concrete.Runtime.BodyProfile.headerContract "34f65cd3024a20e4"

/-- info: rejected 1 mutated statement(s) -/
#guard_msgs in
#frozen_rejected
  LeanCodegen.EndToEnd.Closing.Input.shapedCallRefines_of_validateShaped_mutated "e11d8946913f8560"

/-! The closure without a commutation reaches the changed declaration
`ToClight.headerDefinitions`. -/

/-- error: changed declarations reached: [LeanCodegen.EmitC.ToClight.headerDefinitions] -/
#guard_msgs in
#frozen_closure with : LeanCodegen.EmitC.ToClight.headerDefinitions
