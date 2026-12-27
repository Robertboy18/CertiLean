/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Simulation.Concrete.Body.Validate
public meta import CertiLean.Source.Claim.RuntimeTable

public import CertiLean.Simulation.Concrete.Body.Validate
public import CertiLean.Source.Claim.RuntimeTable

/-!
# `body_ready`: certified bodies by one kernel evaluation

`body_ready profile` closes a goal
`CalleeBodyReady complete program runtime projectionIds P primitives functions callee code`
with the body validator (`BodyModule.validate_sound`) under the profile `profile`
(`BodyProfile program runtime projectionIds runtimeHeader primitives`); `body_ready profile using
module` also takes the call table `module` (`BodyModule program functions`).

The tactic has two parts:

* The witness search, which is not trusted: it reads the impure body `code` (the recorded
  output of the compiler, `certilean_record`, after kernel reduction to weak-head normal form) and
  writes a `BodyWitness`: `leaf` for a `return` or an `unreach`, `value` for a `let` of a value
  the validator covers, `setters` for a `let` of a constructor followed by `sset` or `uset`, `call
  i` for a `let` of a full application of the name of the target `i` of `module`, `once i` for a
  `let` of the name of the once target `i` of `module` (`onceNames`), `read` for a
  `let` of another name that `BodyModule.checkGroundRead` takes from the ground statics of `module`
  (without a call table, a name of `staticNames`), `arrayCall` for a `let` of a call of an
  operation of the `Array` table or an `ExternTable` that passes `BodyProfile.checkArrayCall`
  (with node checks only),
  `rc` for an `inc` or a `dec`, `cases` with one
  witness per alternative, and `hole` for every other node. Names and positions are read from the
  reduced terms, not searched as strings.
* The check: one kernel evaluation of `module.validate profile P callee witness code = true`,
  added as an auxiliary theorem, and one application of `BodyModule.validate_sound`.

When the body has nodes the witness cannot cover (a construct without a constructor, or a node
whose check fails under `profile`), the search marks them as holes, checking each node by kernel
reduction; the tactic then proves `module.check ... = true` and the list of holes by kernel
evaluation, applies `BodyModule.check_sound_of_holes`, and leaves one goal
`CalleeBodyReady ... hole` per hole. A missing witness is an open goal, never an error.

`body_ready? profile` does the same and reports the witness, the number of its nodes and holes,
and, under `set_option profiler true`, the kernel time of the check.
-/

@[expose] public section

namespace CertiLean.Tactic.Body

open Lean Meta Elab Tactic
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime

meta section

/-- Tables that the body validator can check independently of the array profile. -/
inductive ExternTable where
  | nat
  | exacts
  | runtime (kind : Source.Model.RuntimeTable)
  deriving DecidableEq

/-- Index the operation lists once for body search. Read-only byte calls occur
in two tables, so prefer the narrower contract unless a write is also present.
Only the search uses this index. The validator checks each name and ABI. -/
private def ExternTable.byName : NameMap ExternTable := Id.run do
  let mut index : NameMap ExternTable := {}
  for op in Source.Model.NatCallOp.all do index := index.insert op.name .nat
  for op in Source.Model.ExactOp.all do index := index.insert op.name .exacts
  for kind in Source.Model.RuntimeTable.kinds do
    for op in kind.all do
      let name := kind.table.name op
      unless index.contains name do index := index.insert name (.runtime kind)
  return index

/-- The first validator profile offering a declaration. -/
@[no_expose] def ExternTable.ofName? (name : Name) : Option ExternTable :=
  byName.find? name

/-- The write table contains every byte read. All other operations must
belong to the same table, whether selected for one body or for a module. -/
def ExternTable.cover? (calls : List ExternTable) : Option ExternTable := do
  let first :: rest := calls | none
  let mut table := first
  for next in rest do
    match table, next with
    | .runtime .bytes, .runtime .writes | .runtime .writes, .runtime .bytes =>
        table := .runtime .writes
    | _, _ => guard (table == next)
  return table

/-- Find one profile covering the outstanding calls. A byte write also covers reads.
The body validator checks all continuations under these holes. -/
def ExternTable.ofHoles? (holes : List (Code .impure)) : Option ExternTable := do
  let lookup : Code .impure → Option ExternTable
    | .let declaration _ => match declaration.value with
      | .fap name _ => ofName? name
      | _ => none
    | _ => none
  cover? (← holes.mapM lookup)

end

/-- Every body satisfies a predicate at every member of the empty list. -/
theorem forall_mem_nil_of {α : Type} (p : α → Prop) : ∀ x ∈ ([] : List α), p x :=
  fun _ member => nomatch member

/-- A predicate that holds at `a` and at every member of `l` holds at every member of
`a :: l`. -/
theorem forall_mem_cons_of {α : Type} {p : α → Prop} {a : α} {l : List α} (head : p a)
    (tail : ∀ x ∈ l, p x) : ∀ x ∈ a :: l, p x := by
  intro x member
  cases member with
  | head => exact head
  | tail _ member => exact tail x member

meta section

/-- The kernel's weak-head normal form of `e` in the local context of the goal. -/
def kernelWhnf (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok e => pure e
  | .error _ => throwError "body_ready: the kernel cannot reduce{indentExpr e}"

/-- `e` reduces to `true` in the kernel. -/
def kernelTrue (e : Expr) : MetaM Bool := do
  return (← kernelWhnf e).isConstOf ``Bool.true

/-- The name that `e` reduces to, when the kernel reduces it to constructors and literals. -/
partial def decodeName (e : Expr) : MetaM (Option Name) := do
  let e ← kernelWhnf e
  match e.getAppFnArgs with
  | (``Name.anonymous, #[]) => return some .anonymous
  | (``Name.str, #[prefix_, string]) =>
      let some prefix_ ← decodeName prefix_ | return none
      match ← kernelWhnf string with
      | .lit (.strVal string) => return some (.str prefix_ string)
      | _ => return none
  | (``Name.num, #[prefix_, number]) =>
      let some prefix_ ← decodeName prefix_ | return none
      match ← kernelWhnf number with
      | .lit (.natVal number) => return some (.num prefix_ number)
      | _ => return none
  | _ => return none

/-- The elements of the list that `e` reduces to. -/
partial def listElements (e : Expr) (elements : Array Expr := #[]) : MetaM (Array Expr) := do
  let e ← kernelWhnf e
  match e.getAppFnArgs with
  | (``List.nil, _) => return elements
  | (``List.cons, #[_, head, tail]) => listElements tail (elements.push head)
  | _ => throwError "body_ready: not a list{indentExpr e}"

/-- The term of a witness. -/
partial def witnessExpr : BodyWitness → MetaM Expr
  | .hole => return mkConst ``BodyWitness.hole
  | .leaf => return mkConst ``BodyWitness.leaf
  | .value next => return mkApp (mkConst ``BodyWitness.value) (← witnessExpr next)
  | .setters next => return mkApp (mkConst ``BodyWitness.setters) (← witnessExpr next)
  | .call index next =>
      return mkApp2 (mkConst ``BodyWitness.call) (mkRawNatLit index) (← witnessExpr next)
  | .rc next => return mkApp (mkConst ``BodyWitness.rc) (← witnessExpr next)
  | .pap next => return mkApp (mkConst ``BodyWitness.pap) (← witnessExpr next)
  | .read next => return mkApp (mkConst ``BodyWitness.read) (← witnessExpr next)
  | .once index next =>
      return mkApp2 (mkConst ``BodyWitness.once) (mkRawNatLit index) (← witnessExpr next)
  | .cases arms => do
      return mkApp (mkConst ``BodyWitness.cases)
        (← mkListLit (mkConst ``BodyWitness) (← arms.mapM witnessExpr))
  | .arrayCall next => return mkApp (mkConst ``BodyWitness.arrayCall) (← witnessExpr next)
  | .rowCall index next =>
      return mkApp2 (mkConst ``BodyWitness.rowCall) (mkRawNatLit index) (← witnessExpr next)
  | .isShared next => return mkApp (mkConst ``BodyWitness.isShared) (← witnessExpr next)
  | .objectSet next => return mkApp (mkConst ``BodyWitness.objectSet) (← witnessExpr next)
  | .setTag next => return mkApp (mkConst ``BodyWitness.setTag) (← witnessExpr next)
  | .apply next => return mkApp (mkConst ``BodyWitness.apply) (← witnessExpr next)

/-- The short form of a witness. -/
partial def witnessFormat : BodyWitness → Format
  | .hole => "hole"
  | .leaf => "leaf"
  | .value next => "value (" ++ witnessFormat next ++ ")"
  | .setters next => "setters (" ++ witnessFormat next ++ ")"
  | .call index next => s!"call {index} (" ++ witnessFormat next ++ ")"
  | .rc next => "rc (" ++ witnessFormat next ++ ")"
  | .pap next => "pap (" ++ witnessFormat next ++ ")"
  | .read next => "read (" ++ witnessFormat next ++ ")"
  | .once index next => s!"once {index} (" ++ witnessFormat next ++ ")"
  | .cases arms => "cases [" ++ Format.joinSep (arms.map witnessFormat) ", " ++ "]"
  | .arrayCall next => "arrayCall (" ++ witnessFormat next ++ ")"
  | .rowCall index next => s!"rowCall {index} (" ++ witnessFormat next ++ ")"
  | .isShared next => "isShared (" ++ witnessFormat next ++ ")"
  | .objectSet next => "objectSet (" ++ witnessFormat next ++ ")"
  | .setTag next => "setTag (" ++ witnessFormat next ++ ")"
  | .apply next => "apply (" ++ witnessFormat next ++ ")"

/-- The number of nodes of a witness. -/
partial def witnessSize : BodyWitness → Nat
  | .hole => 1
  | .leaf => 1
  | .value next => witnessSize next + 1
  | .setters next => witnessSize next + 1
  | .call _ next => witnessSize next + 1
  | .rc next => witnessSize next + 1
  | .pap next => witnessSize next + 1
  | .read next => witnessSize next + 1
  | .once _ next => witnessSize next + 1
  | .cases arms => arms.foldl (fun total arm => total + witnessSize arm) 1
  | .arrayCall next => witnessSize next + 1
  | .rowCall _ next => witnessSize next + 1
  | .isShared next => witnessSize next + 1
  | .objectSet next => witnessSize next + 1
  | .setTag next => witnessSize next + 1
  | .apply next => witnessSize next + 1

/-- The `let` values whose checks are `BodyProfile.checkValueNode`. -/
def valueConstructors : List Name :=
  [``LetValue.erased, ``LetValue.lit, ``LetValue.box, ``LetValue.ctor, ``LetValue.oproj,
    ``LetValue.unbox]

/-- The data of a witness search: the terms of the validator's arguments, the names of the call
targets, and whether each node is checked by kernel reduction. -/
structure SearchContext where
  /-- The profile. -/
  profile : Expr
  /-- The call table. -/
  module : Expr
  /-- The module's declarations. -/
  P : Expr
  /-- The generated callee. -/
  callee : Expr
  /-- The names of the call targets, by position. -/
  targetNames : Array (Option Name)
  /-- Whether each node is checked by kernel reduction, so that a failing node is a hole. -/
  checkNodes : Bool
  /-- The value of `counted` of the node checks (`BodyModule.checkAt`): whether an `rc` node takes
  a nonpersistent `inc`. -/
  counted : Bool := false
  /-- The value of `drops` of the node checks (`BodyModule.checkAtWith`): whether an `rc` node,
  with `counted`, takes a nonpersistent `dec` of count `1`. -/
  drops : Bool := false
  /-- The value of `applies` of the node checks (`BodyModule.checkBody`): whether a `let` of a
  closure application is an `apply` node. -/
  applies : Bool := false
  /-- Predict operations only for profiles that supply the Nat table and retry
  validation with per-node checks. Other profiles keep their original holes. -/
  predictNat : Bool := false
  /-- The ground statics of the body's unit by name, which the search without a call table (the G
  check of `Tactic.Certify.uncheckedHoleRejection?`, whose `module` is no `BodyModule`) reads as
  `read` nodes. -/
  staticNames : Array Name := #[]
  /-- The names of the once targets of the call table (`BodyModule.onces`), by position: a `let`
  of a full application of one of them is a `once i` node (`BodyModule.checkOnceRead`). -/
  onceNames : Array Name := #[]
  /-- Whether the profile has the result types of a callee table (`BodyProfile.rowResults`). -/
  rows : Bool := false
  /-- The names of the module's declarations: with `rows`, a call of a target of another name is
  a `rowCall` node (`BodyModule.checkRowCall`). -/
  moduleNames : Array Name := #[]

/-- The callee of a node check (`BodyModule.checkAtWith`) and of `CalleeBodyReadyWith`, for a term
`callee : GeneratedCallee program runtime`: `callee.toJoinedCallee`. -/
def joinedCallee (callee : Expr) : MetaM Expr :=
  mkAppM ``GeneratedCallee.toJoinedCallee #[callee]

/-- The witness of the body `code`, with the bodies under its holes. -/
partial def search (context : SearchContext) (code : Expr) :
    StateRefT (Array Expr) MetaM BodyWitness := do
  let hole : StateRefT (Array Expr) MetaM BodyWitness := do
    modify (·.push code)
    return .hole
  let head ← kernelWhnf code
  match head.getAppFnArgs with
  | (``Code.return, _) => return .leaf
  | (``Code.unreach, _) =>
      if context.checkNodes then
        let checked ← mkAppM ``BodyModule.checkAt
          #[context.profile, context.module, context.P, context.callee, toExpr context.counted,
            mkConst ``BodyWitness.leaf, code]
        unless ← kernelTrue checked do return ← hole
      return .leaf
  | (``Code.let, #[_, declaration, next]) =>
      let value ← kernelWhnf (← mkAppM ``LetDecl.value #[declaration])
      match value.getAppFn.constName? with
      | some ``LetValue.fap =>
          let some name ← decodeName value.getAppArgs[1]! | hole
          let groundRead : StateRefT (Array Expr) MetaM BodyWitness := do
            unless (← inferType context.module).isAppOf ``BodyModule do
              unless context.staticNames.contains name do return ← hole
              return .read (← search context next)
            let statics ← kernelWhnf (← mkAppM ``BodyModule.statics #[context.module])
            if statics.isAppOf ``List.nil then return ← hole
            let checked ← mkAppM ``BodyModule.checkStaticRead
              #[context.module, ← joinedCallee context.callee, declaration]
            unless ← kernelTrue checked do return ← hole
            return .read (← search context next)
          if let some index := context.onceNames.findIdx? (· == name) then
            if context.checkNodes then
              let checked ← mkAppM ``BodyModule.checkOnceRead
                #[context.module, ← joinedCallee context.callee, mkRawNatLit index, declaration]
              unless ← kernelTrue checked do return ← hole
            return .once index (← search context next)
          let arrayOrGround : StateRefT (Array Expr) MetaM BodyWitness := do
            -- A complete witness still passes validation in the kernel. At counted
            -- drops, predict a Nat external by name to avoid reducing every
            -- preceding operation and call target during witness construction.
            if context.predictNat && !context.checkNodes &&
                ExternTable.ofName? name == some .nat then
              return .arrayCall (← search context next)
            unless context.checkNodes &&
                ((Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name).contains name ||
                  name == ``getObjTagNat || (ExternTable.ofName? name).isSome) do
              return ← groundRead
            let checked ← mkAppM ``BodyProfile.checkArrayCallWithPresented
              #[context.profile, toExpr context.counted, toExpr context.drops,
                ← joinedCallee context.callee, context.P, declaration, next]
            unless ← kernelTrue checked do return ← groundRead
            return .arrayCall (← search context next)
          let some index := context.targetNames.findIdx? (· == some name) | arrayOrGround
          if context.rows && !context.moduleNames.contains name then
            if context.checkNodes then
              let checked ← mkAppM ``BodyModule.checkRowCall
                #[context.profile, context.module, context.P, ← joinedCallee context.callee,
                  mkRawNatLit index, declaration, next]
              unless ← kernelTrue checked do return ← hole
            return .rowCall index (← search context next)
          if context.checkNodes then
            let checked ← mkAppM ``BodyModule.checkCall
              #[context.profile, context.module, context.P, ← joinedCallee context.callee,
                mkRawNatLit index, declaration, next]
            unless ← kernelTrue checked do
              let member ← mkAppM ``BodyModule.checkMemberCall
                #[context.module, context.P, ← joinedCallee context.callee, mkRawNatLit index,
                  declaration, next]
              unless ← kernelTrue member do return ← hole
          return .call index (← search context next)
      | some ``LetValue.pap =>
          unless context.counted do return ← hole
          if context.checkNodes then
            let checked ← mkAppM ``BodyProfile.checkPap
              #[context.profile, ← joinedCallee context.callee, declaration]
            unless ← kernelTrue checked do return ← hole
          return .pap (← search context next)
      | some ``LetValue.isShared =>
          unless context.counted do return ← hole
          if context.checkNodes then
            let checked ← mkAppM ``BodyProfile.checkIsShared #[context.profile, declaration]
            unless ← kernelTrue checked do return ← hole
          return .isShared (← search context next)
      | some ``LetValue.fvar =>
          unless context.applies do return ← hole
          if context.checkNodes then
            let checked ← mkAppM ``BodyModule.checkBody
              #[context.profile, context.module, context.P, context.callee, toExpr context.counted,
                toExpr context.drops, toExpr true,
                mkApp (mkConst ``BodyWitness.apply) (mkConst ``BodyWitness.hole), code]
            unless ← kernelTrue checked do return ← hole
          return .apply (← search context next)
      | some constructor =>
          unless valueConstructors.contains constructor do return ← hole
          if constructor == ``LetValue.ctor then
            if let some setter := (← kernelWhnf next).getAppFn.constName? then
              if setter == ``Code.sset || setter == ``Code.uset then
                let accepted ←
                  if context.checkNodes then
                    kernelTrue
                      (← mkAppM ``BodyProfile.checkSetters #[context.profile, declaration])
                  else pure true
                if accepted then
                  let target ← mkAppM ``LetDecl.fvarId #[declaration]
                  return .setters
                    (← search context (← mkAppM ``ScalarSetChain.strip #[target, next]))
          if context.checkNodes then
            let checked ← mkAppM ``BodyProfile.checkValueNode #[context.profile, declaration]
            unless ← kernelTrue checked do return ← hole
          return .value (← search context next)
      | none => hole
  | (``Code.inc, #[_, _, _, _, _, next, _]) | (``Code.dec, #[_, _, _, _, _, _, next, _]) =>
      if context.checkNodes then
        let checked ← mkAppM ``BodyModule.checkAtWith
          #[context.profile, context.module, context.P, ← joinedCallee context.callee,
            toExpr context.counted, toExpr context.drops,
            mkApp (mkConst ``BodyWitness.rc) (mkConst ``BodyWitness.hole), code]
        unless ← kernelTrue checked do return ← hole
      return .rc (← search context next)
  | (``Code.oset, #[_, _, _, _, next, _]) =>
      unless context.counted do return ← hole
      if context.checkNodes then
        let checked ← mkAppM ``BodyProfile.checkObjectSet #[context.profile]
        unless ← kernelTrue checked do return ← hole
      return .objectSet (← search context next)
  | (``Code.setTag, #[_, _, _, next, _]) =>
      unless context.counted do return ← hole
      if context.checkNodes then
        let checked ← mkAppM ``BodyProfile.checkSetTag #[context.profile]
        unless ← kernelTrue checked do return ← hole
      return .setTag (← search context next)
  | (``Code.cases, #[_, cases]) =>
      let cases ← kernelWhnf cases
      let #[_, _, _, discriminant, alternatives] := cases.getAppArgs | hole
      let alternatives ← mkAppM ``Array.toList #[alternatives]
      if context.checkNodes then
        let checked ← mkAppM ``checkCases
          #[← joinedCallee context.callee, discriminant, alternatives]
        unless ← kernelTrue checked do return ← hole
      let arms ← (← listElements alternatives).mapM fun alternative => do
        search context (← mkAppM ``Alt.getCode #[alternative])
      return .cases arms.toList
  | _ => hole

/-- `e = true`, proved by the kernel as an auxiliary theorem, with the time of the check in
milliseconds. -/
def kernelProveTrue (e : Expr) : MetaM (Expr × Nat) := do
  let type ← mkEq e (toExpr true)
  let start ← IO.monoNanosNow
  let (proof, _) ← EndToEnd.withOwnHeartbeats <| withOptions (Elab.async.set · false) do
    mkAuxTheorem type (← mkEqRefl (toExpr true))
  let stop ← IO.monoNanosNow
  return (proof, (stop - start) / 1000000)

/-- `lhs = rhs`, proved by the kernel as an auxiliary theorem. -/
def kernelProveEq (lhs rhs : Expr) : MetaM Expr := do
  Prod.fst <$> EndToEnd.withOwnHeartbeats (withOptions (Elab.async.set · false) do
    mkAuxTheorem (← mkEq lhs rhs) (← mkEqRefl lhs))

/-- Close `goal` with the theorem `name` whose last arguments are `proofs`: the types of the last
arguments are unified with those of `proofs`, then its conclusion with the goal (the conclusion
may project the arguments, as `module.statics` does, which reduces once they are known). -/
def applyWith (goal : MVarId) (name : Name) (proofs : Array Expr) : MetaM Unit := do
  let theorem_ ← mkConstWithFreshMVarLevels name
  let (arguments, _, conclusion) ← forallMetaTelescopeReducing (← inferType theorem_)
  let offset := arguments.size - proofs.size
  for i in [0:proofs.size] do
    let argument := arguments[offset + i]!
    unless ← isDefEq (← inferType argument) (← inferType proofs[i]!) do
      throwError "body_ready: argument {i} of {name} does not match{indentExpr proofs[i]!}"
    argument.mvarId!.assign proofs[i]!
  unless ← isDefEq conclusion (← goal.getType) do
    throwError "body_ready: {name} does not conclude the goal"
  for argument in arguments do
    unless ← argument.mvarId!.isAssigned do
      throwError "body_ready: unassigned arguments of {name}"
  goal.assign (← instantiateMVars (mkAppN theorem_ arguments))

/-- The outcome of `body_ready`: the witness, its hole goals and the kernel time of the check. -/
structure Outcome where
  /-- The witness. -/
  witness : BodyWitness
  /-- The goals of the holes. -/
  goals : List MVarId
  /-- The kernel time of the check, in milliseconds. -/
  kernelMs : Nat

/-- Prove the goal from a witness and the bodies under its holes, or fail when the kernel
rejects the check. -/
def proveWith (goal : MVarId) (readyOf : Expr) (context : SearchContext) (code : Expr)
    (witness : BodyWitness) (holes : Array Expr) : MetaM Outcome := do
  let witnessTerm ← witnessExpr witness
  if holes.isEmpty then
    let valid ← mkAppM ``BodyModule.validate
      #[context.profile, context.module, context.P, context.callee, witnessTerm, code]
    let (proof, kernelMs) ← kernelProveTrue valid
    applyWith goal ``BodyModule.validate_sound #[proof]
    return { witness, goals := [], kernelMs }
  let checked ← mkAppM ``BodyModule.check
    #[context.profile, context.module, context.P, context.callee, witnessTerm, code]
  let (checkedProof, kernelMs) ← kernelProveTrue checked
  let codeType := mkApp (mkConst ``Code) (mkConst ``Purity.impure)
  let holeList ← mkListLit codeType holes.toList
  let holesEq ← kernelProveEq (← mkAppM ``BodyWitness.holes #[witnessTerm, code]) holeList
  let mut goals : Array MVarId := #[]
  for hole in holes do
    let tag := (← goal.getTag) ++ Name.mkSimple s!"hole{goals.size + 1}"
    goals := goals.push
      (← mkFreshExprSyntheticOpaqueMVar (mkApp readyOf hole) (tag := tag)).mvarId!
  let mut holesReady := mkApp2 (mkConst ``forall_mem_nil_of) codeType readyOf
  for i in (List.range holes.size).reverse do
    let tail ← mkListLit codeType (holes.toList.drop (i + 1))
    holesReady := mkAppN (mkConst ``forall_mem_cons_of)
      #[codeType, readyOf, holes[i]!, tail, mkMVar goals[i]!, holesReady]
  applyWith goal ``BodyModule.check_sound_of_holes #[holesEq, checkedProof, holesReady]
  return { witness, goals := goals.toList, kernelMs }

/-- `body_ready` on `goal` with the profile `profile` and the call table `module?`. -/
def bodyReady (goal : MVarId) (profile : Syntax) (module? : Option Syntax) :
    TacticM Outcome := goal.withContext do
  let type ← instantiateMVars (← whnfR (← goal.getType))
  unless type.isAppOfArity ``CalleeBodyReady 16 do
    throwError "body_ready: the goal is not `CalleeBodyReady ...`{indentExpr type}"
  let arguments := type.getAppArgs
  let runtimeHeader := arguments[5]!
  let program := arguments[8]!
  let runtime := arguments[9]!
  let projectionIds := arguments[10]!
  let P := arguments[11]!
  let primitives := arguments[12]!
  let functions := arguments[13]!
  let callee := arguments[14]!
  let code := arguments[15]!
  let profileType :=
    mkAppN (mkConst ``BodyProfile) #[program, runtime, projectionIds, runtimeHeader, primitives]
  let profile ← elabTermEnsuringType profile profileType
  let moduleType := mkAppN (mkConst ``BodyModule) #[program, functions]
  let module ← match module? with
    | some module => elabTermEnsuringType module moduleType
    | none =>
        pure <| mkApp3 (mkConst ``BodyModule.ofTargets) program functions
          (mkApp (mkConst ``List.nil [.zero]) (mkApp2 (mkConst ``CallTarget) program functions))
  Term.synthesizeSyntheticMVarsNoPostponing
  let profile ← instantiateMVars profile
  let module ← instantiateMVars module
  if profile.hasExprMVar || module.hasExprMVar then
    throwError "body_ready: the profile and the call table must be elaborated completely"
  let targets ← listElements (← mkAppM ``BodyModule.targets #[module])
  let targetNames ← targets.mapM fun target => do
    decodeName (← mkAppM ``CallTarget.name #[target])
  let readyOf := type.appFn!
  let rows ← try
      pure ((← kernelWhnf (← mkAppM ``BodyProfile.rowResults #[profile])).isAppOf ``Option.some)
    -- No record: certify does not run this tactic.
    catch _ => pure false
  let moduleNames ← if rows then
      (← listElements P).mapM fun d => do
        decodeName (← mkAppM ``Signature.name #[← mkAppM ``Decl.toSignature #[d]])
    else pure #[]
  let context : SearchContext :=
    { profile, module, P, callee, targetNames, checkNodes := false, rows,
      moduleNames := moduleNames.filterMap id }
  let (witness, holes) ← (search context code).run #[]
  try
    proveWith goal readyOf context code witness holes
  catch _ =>
    -- No record: certify does not run this tactic, and the second search gives the error.
    let context := { context with checkNodes := true }
    let (witness, holes) ← (search context code).run #[]
    proveWith goal readyOf context code witness holes

/-- `body_ready profile` (or `body_ready profile using module`) proves `CalleeBodyReady ...` by
the body validator: an untrusted search writes the witness, and one kernel evaluation of
`BodyModule.validate` checks it (`BodyModule.validate_sound`). The nodes the witness cannot cover
are left as goals `CalleeBodyReady ... hole`. -/
syntax (name := bodyReadyTactic) "body_ready " term (" using " term)? : tactic

/-- `body_ready? profile` is `body_ready profile` that also reports the witness, the number of
its nodes and the number of holes, and, under `set_option profiler true`, the kernel time of the
check. -/
syntax (name := bodyReadyReport) "body_ready? " term (" using " term)? : tactic

elab_rules : tactic
  | `(tactic| body_ready $profile $[using $module]?) => do
      let outcome ← bodyReady (← getMainGoal) profile module
      replaceMainGoal outcome.goals
  | `(tactic| body_ready? $profile $[using $module]?) => do
      let outcome ← bodyReady (← getMainGoal) profile module
      let time :=
        if (← getOptions).getBool `profiler then s!", kernel check {outcome.kernelMs} ms" else ""
      logInfo m!"body_ready: {witnessSize outcome.witness} nodes, {outcome.goals.length} holes\
        {time}\n{witnessFormat outcome.witness}"
      replaceMainGoal outcome.goals

/-- `validate_rfl` closes a goal `lhs = rhs`, which may mention the local hypotheses, by one
kernel check of `Eq.refl lhs`: the proof is an auxiliary theorem abstracted over the free
variables of the goal. The tests apply it to `BodyModule.validate ... = b`. -/
elab "validate_rfl" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let type ← instantiateMVars (← goal.getType)
    if type.hasExprMVar then
      throwError "validate_rfl: the goal has metavariables{indentExpr type}"
    let some (_, lhs, rhs) := type.eq?
      | throwError "validate_rfl: the goal is not an equation{indentExpr type}"
    goal.assign (← kernelProveEq lhs rhs)
  replaceMainGoal []

end

end CertiLean.Tactic.Body
