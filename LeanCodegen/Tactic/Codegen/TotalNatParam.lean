/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Calls
import LeanCodegen.Source.Claim.ImmediateCall

/-!
# `f.codegen.total` at `Nat` parameters or a `Nat` result, in every runtime interface

The callee route of `certify_codegen` (`Tactic.Codegen.Verdict`) states `f.codegen.total` for a
function `f` whose parameters are `Bool`s, unsigned integers, enumerations or natural numbers and
whose result is such a scalar or a natural number, at least one of them a `Nat`
(`calleeNatTotalTheorem?`): level 3 at Clight in every runtime interface `runtime`, on the
immediate arguments of `f` (`Source.Claim.Immediate`), a `Nat` below `2 ^ 63` as the tagged word
`lean_box(n)`, with the Clight value of a scalar result, or the tagged word `lean_box(n)` of a
`Nat` result `n < 2 ^ 63` (`Source.Claim.MemRep.nat`).

The proof is `Closing.Input.CalleeEntryReady.totalCorrect_of_silentImmediates` (a scalar result)
or `Closing.Input.CalleeEntryReady.totalCorrect_of_silentNatImmediates` (a `Nat` result), over the
links of the refinement of the callee or line route: the run of the call in the silent runtime
interface `runtime.silent` (`Concrete.Runtime.Interface.silent`, no external call) is the one
execution in `runtime`, so the Clight function may call header functions such as
`lean_unsigned_to_nat`, whose large branch (`lean_usize_to_nat` calling the external
`lean_big_usize_to_nat`) these runs do not reach, with no closure of the function under its
calls. Its body validation is that of `f.codegen.body_ready` with the profile
`Concrete.Runtime.BodyProfile.everyRuntime` at `runtime.silent` in place of
`BodyProfile.dispatcher` at `EndToEnd.dispatcher program` (`bodyReadyAt`): the same module and
witness, which the kernel checks again by `Eq.refl` with `runtime` free. The generated types of
the arguments, the casts of their Clight values (`Calls.castedLemma` for a scalar, `rfl` for a
tagged word), their bound and the readback equation (`Eq.refl` at each `Bool` or enumeration
case, `casesProve`) are elaborated per function; the lemmas are stated once, for every program.
-/

namespace LeanCodegen.Tactic.Codegen

open Lean Meta
open Lean.Compiler.LCNF
open LeanCodegen.EndToEnd

/-- The body validation `bodyReady` (a proof of `Concrete.Runtime.CalleeBodyReady` at the runtime
interface `EndToEnd.dispatcher program` and the projection identifiers `EndToEnd.dispatcherIds`,
by `BodyModule.validate_sound` with the profile `BodyProfile.dispatcher program globals`) at the
runtime interface `runtime`: each profile `BodyProfile.dispatcher program globals` becomes
`BodyProfile.everyRuntime program runtime EndToEnd.dispatcherIds globals` and each runtime
interface `EndToEnd.dispatcher program` becomes `runtime`. The kernel checks the validation again
at `runtime`. -/
def bodyReadyAt (bodyReady runtime : Expr) : Expr :=
  bodyReady.replace fun e =>
    if e.isAppOfArity ``CompCert.V318.Concrete.Runtime.BodyProfile.dispatcher 2 then
      some (mkApp4 (mkConst ``CompCert.V318.Concrete.Runtime.BodyProfile.everyRuntime)
        e.appFn!.appArg! runtime (mkConst ``EndToEnd.dispatcherIds) e.appArg!)
    else if e.isAppOfArity ``EndToEnd.dispatcher 1 then some runtime
    else none

/-- The parameters of a function `f` without level parameters, with at least one parameter, whose
parameters are `LeanScalar`s or `Nat`s and whose result is a `LeanScalar` or a `Nat` that does not
depend on them, at least one of them a `Nat`, with the impure parameters `parameters`: for each
parameter its `LeanScalar` (`none` for a `Nat`, whose impure parameter is not a scalar row), the
`LeanScalar` of the result (`none` for a `Nat`) and the result type; or `none` when `f` is not
such a function. -/
def natParameters? (f : Name) (parameters : List (Param .impure)) :
    MetaM (Option (Array (Option LeanScalar) × Option LeanScalar × Expr)) := do
  let some info := (← getEnv).find? f | return none
  unless info.levelParams.isEmpty do return none
  forallTelescope info.type fun xs result => do
    if result.hasFVar || xs.isEmpty || xs.size != parameters.length then return none
    let resultScalar ← if result.isConstOf ``Nat then pure none else
      match ← LeanScalar.ofType? result with
      | some scalar => pure (some scalar)
      | none => return none
    let mut kinds := #[]
    for (x, parameter) in xs.zip parameters.toArray do
      let type ← inferType x
      let row := ScalarRow.ofImpureType? parameter.type
      if type.isConstOf ``Nat then
        if row.isSome then return none
        kinds := kinds.push none
      else
        let some scalar ← LeanScalar.ofType? type | return none
        unless row == some scalar.impureRow do return none
        kinds := kinds.push (some scalar)
    unless resultScalar.isNone || kinds.any Option.isNone do return none
    return some (kinds, resultScalar, result)

/-- The proof that a body validation `bodyReady` over the function map `input.functions` holds over
`input.linkedFunctions []`, the function map of its binder type `domain`
(`Closing.Input.linkedFunctions_nil`). -/
def linkedNil (inputE bodyReady domain : Expr) : MetaM Expr := do
  let linkedE := mkApp2 (mkConst ``Closing.Input.linkedFunctions) inputE
    (mkApp (mkConst ``List.nil [0]) Calls.linkType)
  let motive := Expr.lam `functions (← inferType linkedE) (← kabstract domain linkedE) .default
  mkEqNDRec motive bodyReady
    (← mkEqSymm (mkApp (mkConst ``Closing.Input.linkedFunctions_nil) inputE))

/-- The rewrites of `comparedLeaf`: `readbackLemmas` without the order identities `¬ x < x`,
`¬ x < 0` and `x ≤ x`, whose comparisons of a variable the Clight side keeps (`UInt16.decLt x0 x0`
is not folded by the compiler and not decided by the kernel), and with the comparisons of `USize`
values as those of their `toNat` (`Bool.beq_eq_decide_eq`, `USize.toNat_inj`,
`USize.lt_iff_toNat_lt`, `USize.le_iff_toNat_le`), which the simproc `USize.reduceToNat` decides
on literals below `2 ^ 32` (`System.Platform.numBits` does not reduce in the kernel). -/
def comparisonLemmas : MetaM SimpTheorems := do
  let mut theorems ← readbackLemmas
  for type in [`UInt8, `UInt16, `UInt32, `UInt64, `USize] do
    for identity in [`lt_irrefl, `not_lt_zero, `le_refl] do
      theorems := theorems.eraseCore (.decl (type ++ identity))
  theorems ← theorems.addConst ``Bool.beq_eq_decide_eq
  theorems ← theorems.addConst ``USize.toNat_inj (inv := true)
  for name in [``USize.lt_iff_toNat_lt, ``USize.le_iff_toNat_le] do
    theorems ← theorems.addConst name
  return theorems

/-- A proof of the leaf equation `goal` of the readback of `f` with its right side rewritten:
`normalizedLeaf`, unless the kernel does not check its left side against the rewritten right side
(`Kernel.isDefEq`) and does check it against the right side, with the definitions of the module of
`f` unfolded (`unfoldsInReadback`), rewritten by `simp` with `comparisonLemmas` instead
(`RandomSeed14.sample92`: `readbackLemmas` decide `x0 < x0` as `False`, the Clight side keeps
`UInt16.decLt x0 x0`; `RandomSeed14.sample30`: `(200 : USize) == 7`). -/
def comparedLeaf (f : Name) (goal : Expr) : MetaM Expr := do
  let proof ← normalizedLeaf f goal
  let some (type, left, right) := goal.eq? | throwError "not an equation: {goal}"
  let .const _ [level] := goal.getAppFn | throwError "not an equation: {goal}"
  -- `normalizedLeaf` is `Eq.trans (Eq.refl r) _` after a rewrite to `r`, or `Eq.refl right`
  let rewritten := if proof.isAppOfArity ``Eq.trans 6 then proof.getArg! 2 else right
  let env ← getEnv
  let lctx ← getLCtx
  if (Kernel.isDefEq env lctx left rewritten).toOption != some false then return proof
  let expanded ← deltaExpand right (unfoldsInReadback env (env.getModuleIdxFor? f))
  let config : Meta.Simp.Config := { zeta := true, beta := true, iota := true, decide := false }
  let context ← Meta.Simp.mkContext config (simpTheorems := #[← comparisonLemmas])
    (congrTheorems := ← getSimpCongrTheorems)
  let (result, _) ← simp expanded context (simprocs := #[← Meta.Simp.getSimprocs])
  let some equation := result.proof? | return proof
  unless (Kernel.isDefEq env lctx left result.expr).toOption == some true do return proof
  return mkApp6 (mkConst ``Eq.trans [level]) type left result.expr right
    (mkApp2 (mkConst ``Eq.refl [level]) type result.expr)
    (mkApp4 (mkConst ``Eq.symm [level]) type right result.expr equation)

/--
The statement, proof and scope (every runtime interface, scalar and tagged `Nat` arguments, a
scalar or tagged `Nat` result) of `f.codegen.total` through the callee route for a function `f`
with `Nat` parameters or a `Nat` result (`natParameters?`) and the impure parameters `parameters`,
from the refinement `refinesE` of the callee or line route
(`Closing.Input.CalleeReady.callRefines input ready bodyReady`,
`Closing.Input.LineCalleeReady.callRefines`, or their forms `callRefines_linked` with the links
`f.codegen.links`) of the Clight function `functionE` of the program `programE`; `none` when `f`
is not such a function, or else why there is none (among them a refinement not of those forms).
The statement is, for a scalar result,

`∀ runtime, TotalCorrect (clightSystem program runtime function)
  (clightCallInputs program runtime fun a => (enc a).map Immediate.clight)
  (clightOutputs program runtime (fun b => scalarValue (res b)) inj) (fun a => f ...)`

and for a `Nat` result the outputs are
`clightValueOutputs program runtime (MemRep.nat.holds Memory.empty) (MemRep.nat.functional _)`,
over the right-nested tuples `a` of the parameters, a `Nat` parameter as `Fin (2 ^ 63)` (the
argument `Immediate.tagged x.val`, and `x.val` in `f`). The proof is
`Closing.Input.CalleeEntryReady.totalCorrect_of_silentImmediates` or
`Closing.Input.CalleeEntryReady.totalCorrect_of_silentNatImmediates` at `runtime`, from the body
validation of `bodyReady` at `runtime.silent` (`bodyReadyAt`, over `input.linkedFunctions []` by
`linkedNil` without a link). The readback equation at each `Bool` or enumeration case is proved
by `Eq.refl` at fuel `1` (`reflLeaf`), or with `normalize` by `comparedLeaf`, which first
rewrites its right side with `readbackLemmas` or `comparisonLemmas`.
-/
def calleeNatTotalTheorem? (f : Name) (parameters : List (Param .impure))
    (programE functionE refinesE : Expr) (normalize : Bool := false) :
    Elab.TermElabM (Except String (Option TotalStatement)) := do
  let some (kinds, result?, resultType) ← natParameters? f parameters | return .ok none
  let unlinked : Except String (Option TotalStatement) := .error "a Nat parameter or \
    result: the refinement is not of the callee or line route (the route at every runtime interface takes \
    `Closing.Input.CalleeReady.callRefines` or `Closing.Input.LineCalleeReady.callRefines` of a \
    body validation, or their forms `callRefines_linked`)"
  let .const refinesName _ := refinesE | return unlinked
  let some refinesValue := (← getConstInfo refinesName).value? (allowOpaque := true)
    | return unlinked
  let args := refinesValue.getAppArgs
  let forms := [(``Closing.Input.CalleeReady.callRefines, false, false),
    (``Closing.Input.CalleeReady.callRefines_linked, false, true),
    (``Closing.Input.LineCalleeReady.callRefines, true, false),
    (``Closing.Input.LineCalleeReady.callRefines_linked, true, true)]
  let some (line, linked) := forms.findSome? fun (name, line, linked) =>
      if refinesValue.isAppOfArity name (if linked then 5 else 3) then some (line, linked)
      else none
    | return unlinked
  let (inputE, readyE, bodyReadyE) := (args[0]!, args[1]!, args[args.size - 1]!)
  let (linksE, linkedE) := if linked then (args[2]!, args[3]!) else
    (mkApp (mkConst ``List.nil [0]) Calls.linkType, Calls.externLinksNil)
  let entryE := mkApp2 (mkConst (if line then ``Closing.Input.LineCalleeReady.toCalleeEntryReady
    else ``Closing.Input.CalleeReady.toCalleeEntryReady)) inputE readyE
  let calleeBodyE := mkApp2 (mkConst (if line then ``Closing.Input.LineCalleeReady.calleeBody
    else ``Closing.Input.CalleeReady.calleeBody)) inputE readyE
  let .const bodyReadyName _ := bodyReadyE | return unlinked
  let some bodyReady := (← getConstInfo bodyReadyName).value? (allowOpaque := true)
    | return unlinked
  let splits := kinds.toList.filterMap fun kind => kind.bind LeanScalar.cases?
  let leaves := splits.foldl (fun n (_, constructors) => n * constructors.length) 1
  unless leaves ≤ 64 do
    return .error s!"the readback equation has {leaves} cases (more than 64)"
  let natType ← Elab.Term.elabType (← `(Fin (2 ^ 63)))
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let natType ← instantiateMVars natType
  let types := kinds.toList.map fun kind => kind.elim natType LeanScalar.leanType
  let inputType ← types.dropLast.foldrM (fun t rest => mkAppM ``Prod #[t, rest]) types.getLast!
  let count := kinds.size
  let immediateType := mkConst ``Source.Claim.Immediate
  let (encE, fnE) ← withLocalDeclD `a inputType fun a => do
    let parts ← Tactic.Header.tupleComponents a count
    let arguments ← (parts.toList.zip kinds.toList).mapM fun (x, kind) => match kind with
      | none => return mkApp (mkConst ``Source.Claim.Immediate.tagged) (← mkAppM ``Fin.val #[x])
      | some scalar => return mkApp (mkConst ``Source.Claim.Immediate.scalar) (scalar.encode x)
    let values ← (parts.toList.zip kinds.toList).mapM fun (x, kind) => match kind with
      | none => mkAppM ``Fin.val #[x]
      | some _ => pure x
    return (← mkLambdaFVars #[a] (← mkListLit immediateType arguments),
      ← mkLambdaFVars #[a] (mkAppN (mkConst f) values.toArray))
  -- a scalar result: its encoding and the injectivity of its Clight value
  let resultE? ← result?.mapM fun result => do
    return (← withLocalDeclD `b resultType fun b => mkLambdaFVars #[b] (result.encode b),
      ← result.injective)
  let theoremE := mkConst (if result?.isSome
    then ``Closing.Input.CalleeEntryReady.totalCorrect_of_silentImmediates
    else ``Closing.Input.CalleeEntryReady.totalCorrect_of_silentNatImmediates)
  let trueEq := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let inputProgramE := mkApp (mkConst ``Closing.Input.program) inputE
  let inputFunctionE := mkApp (mkConst ``Closing.Input.function) inputE
  withLocalDeclD `runtime (mkConst ``CompCert.V318.Concrete.Runtime.Interface) fun runtime => do
    -- the body validation, the casts and the run are in the silent runtime interface
    let silentE := mkApp (mkConst ``CompCert.V318.Concrete.Runtime.Interface.silent) runtime
    let readyHead := #[inputE, inputType] ++ (resultE?.map fun _ => resultType).toArray ++
      #[entryE, calleeBodyE, linksE, linkedE, runtime, mkConst ``EndToEnd.dispatcherIds]
    let bodyReadyStep ← Meta.instantiateForall (← inferType theoremE) readyHead
    -- bodyReady: the validation at `runtime.silent`, over `input.linkedFunctions []` without a
    -- link
    let .forallE _ bodyReadyDomain _ _ := bodyReadyStep | return .error "unexpected statement"
    let bodyReadyE ← if linked then pure (bodyReadyAt bodyReady silentE)
      else linkedNil inputE (bodyReadyAt bodyReady silentE) bodyReadyDomain
    let head := readyHead ++ #[bodyReadyE, trueEq, encE]
    let fitsStep ← Meta.instantiateForall (← instantiateNext bodyReadyStep bodyReadyE)
      #[trueEq, encE]
    -- fits: a scalar fits, a tagged `x.val` is below `2 ^ 63` (`Fin.isLt`)
    let .forallE _ fitsDomain _ _ ← whnfR fitsStep | return .error "unexpected statement"
    let mut fitsTerm ← `(List.forall_mem_nil _)
    for kind in kinds.reverse do
      let head ← if kind.isNone then `(Fin.isLt _) else `(trivial)
      fitsTerm ← `(List.forall_mem_cons.2 ⟨$head, $fitsTerm⟩)
    let fitsE ← moduleTotalTheorem?.elabProof (← `(fun _ => $fitsTerm))
      (← Core.betaReduce fitsDomain)
    let resultArgs := match resultE? with
      | some (resE, injE) => #[resE, injE, fnE]
      | none => #[fnE]
    let typedStep ← Meta.instantiateForall (← instantiateNext fitsStep fitsE) resultArgs
    -- typed: a tagged argument has an object type, a scalar its row
    let .forallE _ typedDomain _ _ ← whnfR typedStep | return .error "unexpected statement"
    let mut typedTerm ← `(.nil)
    for kind in kinds.reverse do
      let head ← if kind.isNone then `(.tagged _ _ rfl) else `(.scalar _)
      typedTerm ← `(.cons $head $typedTerm)
    let typedE ← moduleTotalTheorem?.elabProof (← `(fun _ => $typedTerm))
      (← Core.betaReduce typedDomain)
    let castedStep ← instantiateNext typedStep typedE
    -- casted: the cast of a scalar fixes it (`Calls.castedLemma`), that of a tagged word too
    let .forallE _ castedDomain _ _ ← whnfR castedStep | return .error "unexpected statement"
    let castedFns ← kinds.mapIdxM fun i kind => withLocalDeclD `a inputType fun a => do
      let parts ← Tactic.Header.tupleComponents a count
      match kind with
      | none => pure none
      | some scalar =>
        some <$> mkLambdaFVars #[a] (Calls.castedLemma inputProgramE silentE scalar parts[i]!)
    let (aId, memoryId) := (mkIdent `a, mkIdent `memory)
    let mut castedTerm ← `(.nil)
    for castedFn in castedFns.reverse do
      let head ← match castedFn with
        | none => `(rfl)
        | some castedFn => do
          let castedS ← Elab.Term.exprToSyntax castedFn
          `($castedS $aId $memoryId)
      castedTerm ← `(.cons $head $castedTerm)
    let castedE ← moduleTotalTheorem?.elabProof (← `(fun $aId $memoryId => $castedTerm))
      (← Core.betaReduce castedDomain)
    let readbackStep ← instantiateNext castedStep castedE
    -- readback: at fuel 1 at each `Bool` or enumeration case, by `Eq.refl`, or with `normalize`
    -- after rewriting the right side
    let .forallE _ readbackDomain _ _ ← whnfR readbackStep | return .error "unexpected statement"
    let .forallE _ _ readbackBody _ := readbackDomain | return .error "unexpected statement"
    let fuel := mkNatLit 1
    let leaf (goal : Expr) : MetaM Expr := do
      let .app (.app (.const ``Exists [level]) fuelType) body ← whnfR goal
        | throwError "not an existential: {goal}"
      let equation := (mkApp body fuel).headBeta
      return mkApp4 (mkConst ``Exists.intro [level]) fuelType body fuel
        (← if normalize then comparedLeaf f equation else reflLeaf equation)
    let binders := (List.range count).zip types |>.map
      fun (i, type) => (Name.mkSimple s!"x{i}", fun _ => pure type)
    let readbackE ← withLocalDeclsD binders.toArray fun ys => do
      let goal ← Core.betaReduce (readbackBody.instantiate1 (← tupleOf ys.toList))
      let caseSplits := (ys.toList.zip kinds.toList).filterMap fun (y, kind) =>
        (kind.bind LeanScalar.cases?).map fun (casesOn, constructors) => (y, casesOn, constructors)
      let curried ← mkLambdaFVars ys (← casesProve leaf goal caseSplits)
      withLocalDeclD `a inputType fun a => do
        mkLambdaFVars #[a] (mkAppN curried (← Tactic.Header.tupleComponents a count))
    let type ← Core.betaReduce (← instantiateNext readbackStep readbackE)
    -- the statement names the program and the function of the certificate
    let type := type.replace fun e =>
      if e == inputProgramE then some programE
      else if e == inputFunctionE then some functionE
      else none
    let value := mkAppN theoremE (head ++ #[fitsE] ++ resultArgs ++ #[typedE, castedE, readbackE])
    let inputs := kinds.toList.map fun kind =>
      if kind.isNone then TotalRepresentation.taggedNat else .scalar
    let statement ← mkForallFVars #[runtime] type
    let proof ← mkLambdaFVars #[runtime] value
    let scope : TotalScope :=
      { runtime := .every, inputs := inputs, output := if result?.isSome then .scalar else .taggedNat }
    return .ok (some ⟨statement, proof, scope⟩)

/-- The docstring of a statement `f.codegen.total` of the callee route at `Nat` parameters or a
`Nat` result (`calleeNatTotalTheorem?`) of the scope `scope`, in the namespace `ns` of the
certificate of `f`, from the refinement `refinesName`, with the readback equation rewritten when
`normalize`. -/
def calleeNatTotalDoc (f ns refinesName : Name) (scope : TotalScope) (normalize : Bool := false) :
    String :=
  let rewritten := if normalize then ", after rewriting its right side with \
    `Tactic.Codegen.readbackLemmas` or `Tactic.Codegen.comparisonLemmas`" else ""
  let (outcome, theoremName) := match scope.output with
    | .taggedNat => (s!"the tagged word `lean_box(n)` (`Source.Claim.MemRep.nat`) of the value \
        `n` of `{f}` on `a`, with `n < 2 ^ 63`",
        "Closing.Input.CalleeEntryReady.totalCorrect_of_silentNatImmediates")
    | _ => (s!"the Clight value of the scalar of `{f}` on `a`",
        "Closing.Input.CalleeEntryReady.totalCorrect_of_silentImmediates")
  s!"**Level 3 at Clight** (`Source.Claim.TotalCorrect` over `Source.Claim.clightSystem`) in \
    every runtime interface `runtime`: every execution of `clightSystem {ns ++ `program} runtime \
    {ns ++ `function}` from a call on the Clight values of the arguments `a` of `{f}` \
    (`Source.Claim.Immediate.clight`: the scalar of a `Bool`, an unsigned integer or an \
    enumeration, and the tagged word `lean_box(n)` of a natural number `n < 2 ^ 63`) with a \
    call continuation, from every memory, ends, and every outcome at which it ends is \
    {outcome}. From the body validation of `{ns ++ `body_ready}` in the silent runtime \
    interface `runtime.silent` (`Concrete.Runtime.BodyProfile.everyRuntime`, no external call), \
    the refinement of the callee route there \
    (`Closing.Input.CalleeEntryReady.callRefines_linked_at`, which is `{refinesName}` at \
    `EndToEnd.dispatcher {ns ++ `program}`) and the readback equation of the declaration \
    (checked by the kernel on each constructor of the `Bool` and enumeration \
    parameters{rewritten}): the run of the call in `runtime.silent`, which calls no external \
    function, is the one execution in `runtime` (`{theoremName}`)."

end LeanCodegen.Tactic.Codegen
